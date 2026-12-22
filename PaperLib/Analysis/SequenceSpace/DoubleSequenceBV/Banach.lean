/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.Analysis.SequenceSpace.DoubleSequenceBV.Basic

/-!
# The Banach Space `bv₁₁` of Absolutely Summable Bounded Variation Double Sequences

This file defines the space `DoubleSequenceBV.BV11` of real double sequences `x : ℕ × ℕ → ℝ`
satisfying `∑' p : ℕ × ℕ, |delta11 x p| < ∞`, equips it with the norm
`‖x‖ = ∑' p : ℕ × ℕ, |delta11 x p|` and induced metric `dist x y = ‖x - y‖`, and constructs the
surjective linear isometry `BV11.toLp1Equiv : BV11 ≃ₗᵢ[ℝ] lp (fun _ : ℕ × ℕ ↦ ℝ) 1` induced by
`delta11` with inverse `rectPrefixSum`, under standard Lean axioms.

Transporting completeness from `lp (fun _ : ℕ × ℕ ↦ ℝ) 1` establishes `CompleteSpace BV11`. We
also prove the uniform coordinate bound `|x p| ≤ ‖x‖`, `1`-Lipschitz continuity of coordinate
evaluation, and concrete membership/non-membership witnesses (the constant-`1` sequence of norm `1`
and the alternating checkerboard sequence `(-1) ^ (m + n)`).

## Main definitions

* `DoubleSequenceBV.HasAbsSummableBV`: predicate `Summable (fun p : ℕ × ℕ ↦ |delta11 x p|)`.
* `DoubleSequenceBV.BV11`: the Banach space `bv₁₁` of real double sequences of absolutely summable
  bounded variation, with `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`, and
  `CompleteSpace` instances.
* `DoubleSequenceBV.BV11.toLp1`, `DoubleSequenceBV.BV11.ofLp1`, `DoubleSequenceBV.BV11.toLp1Equiv`:
  linear isometry equivalence `BV11 ≃ₗᵢ[ℝ] lp (fun _ : ℕ × ℕ ↦ ℝ) 1`.
* `DoubleSequenceBV.BV11.constOne`: the constant-`1` double sequence in `BV11`.

## Main results

* `DoubleSequenceBV.BV11.norm_eq_tsum`, `DoubleSequenceBV.BV11.dist_eq_tsum`: explicit series
  formulas for the norm and distance on `BV11`.
* `DoubleSequenceBV.BV11.abs_apply_le_norm`, `DoubleSequenceBV.BV11.lipschitzWith_eval`: uniform
  coordinate bound and `1`-Lipschitz continuity of evaluation functionals.
* `DoubleSequenceBV.BV11.norm_constOne`: the constant-`1` witness has norm `1`.
* `DoubleSequenceBV.not_hasAbsSummableBV_checkerboard`: negative witness showing that the
  alternating checkerboard sequence does not lie in `BV11`.

## References

* Companion exposition
  (`def:double-seq-bv-banach-space`, `thm:double-seq-bv-banach-structure`).
* Q. M. Danish Lohani, Ashutosh Tiwari, Mohd Shoaib Khan, *Spatial Metric Space for Pattern
  Recognition Problems*, arXiv:2312.12020 (2023) (source licensed under CC0 1.0).
-/

public section

namespace DoubleSequenceBV

/-- A real double sequence `x : ℕ × ℕ → ℝ` has absolutely summable bounded variation if its
bivariate difference `delta11 x` is absolutely summable over `ℕ × ℕ`. -/
@[expose]
def HasAbsSummableBV (x : ℕ × ℕ → ℝ) : Prop :=
  Summable (fun p : ℕ × ℕ ↦ |delta11 x p|)

@[simp, grind =]
theorem hasAbsSummableBV_iff (x : ℕ × ℕ → ℝ) :
    HasAbsSummableBV x ↔ Summable (fun p : ℕ × ℕ ↦ |delta11 x p|) := Iff.rfl

/-- Characterization of `HasAbsSummableBV` in terms of membership of `delta11 x` in `ℓ¹(ℕ × ℕ)`. -/
theorem hasAbsSummableBV_iff_memℓp (x : ℕ × ℕ → ℝ) :
    HasAbsSummableBV x ↔ Memℓp (delta11 x) 1 := by
  rw [hasAbsSummableBV_iff, memℓp_gen_iff (by simp)]
  simp [Real.norm_eq_abs]

/-- The zero double sequence has absolutely summable bounded variation. -/
theorem hasAbsSummableBV_zero : HasAbsSummableBV (0 : ℕ × ℕ → ℝ) := by
  rw [hasAbsSummableBV_iff_memℓp, delta11_zero]
  exact zero_memℓp

/-- `HasAbsSummableBV` is closed under pointwise addition. -/
theorem HasAbsSummableBV.add {x y : ℕ × ℕ → ℝ} (hx : HasAbsSummableBV x)
    (hy : HasAbsSummableBV y) : HasAbsSummableBV (x + y) := by
  rw [hasAbsSummableBV_iff_memℓp, delta11_add]
  exact ((hasAbsSummableBV_iff_memℓp x).1 hx).add ((hasAbsSummableBV_iff_memℓp y).1 hy)

/-- `HasAbsSummableBV` is closed under pointwise negation. -/
theorem HasAbsSummableBV.neg {x : ℕ × ℕ → ℝ} (hx : HasAbsSummableBV x) :
    HasAbsSummableBV (-x) := by
  rw [hasAbsSummableBV_iff_memℓp, delta11_neg]
  exact ((hasAbsSummableBV_iff_memℓp x).1 hx).neg

/-- `HasAbsSummableBV` is closed under pointwise subtraction. -/
theorem HasAbsSummableBV.sub {x y : ℕ × ℕ → ℝ} (hx : HasAbsSummableBV x)
    (hy : HasAbsSummableBV y) : HasAbsSummableBV (x - y) := by
  rw [hasAbsSummableBV_iff_memℓp, delta11_sub]
  exact ((hasAbsSummableBV_iff_memℓp x).1 hx).sub ((hasAbsSummableBV_iff_memℓp y).1 hy)

/-- `HasAbsSummableBV` is closed under scalar multiplication by reals. -/
theorem HasAbsSummableBV.smul (c : ℝ) {x : ℕ × ℕ → ℝ} (hx : HasAbsSummableBV x) :
    HasAbsSummableBV (c • x) := by
  rw [hasAbsSummableBV_iff_memℓp, delta11_smul]
  exact ((hasAbsSummableBV_iff_memℓp x).1 hx).const_smul c

/-- The Banach space `bv₁₁` of real double sequences `x : ℕ × ℕ → ℝ` of absolutely summable
bounded variation, equipped with the norm `‖x‖ = ∑' p : ℕ × ℕ, |delta11 x p|`. -/
@[ext]
structure BV11 where
  /-- The underlying real double sequence. -/
  toFun : ℕ × ℕ → ℝ
  /-- Absolute summability of `delta11` applied to `toFun`. -/
  summable_abs_delta11 : HasAbsSummableBV toFun

namespace BV11

/-- Coercion from `BV11` to its underlying double sequence `ℕ × ℕ → ℝ`. -/
instance : CoeFun BV11 (fun _ ↦ ℕ × ℕ → ℝ) := ⟨BV11.toFun⟩

/-- Injectivity of the coercion `BV11 → (ℕ × ℕ → ℝ)`. -/
theorem toFun_injective : Function.Injective (fun x : BV11 ↦ (x : ℕ × ℕ → ℝ)) :=
  fun _ _ h ↦ BV11.ext h

/-- Pointwise extensionality for elements of `BV11`. -/
theorem ext_apply {x y : BV11} (h : ∀ p : ℕ × ℕ, x p = y p) : x = y :=
  BV11.ext (funext h)

@[simp]
theorem mk_apply (x : ℕ × ℕ → ℝ) (hx : HasAbsSummableBV x) (p : ℕ × ℕ) :
    (BV11.mk x hx) p = x p := rfl

/-- Zero element of `BV11`. -/
instance : Zero BV11 := ⟨⟨0, hasAbsSummableBV_zero⟩⟩

/-- Pointwise addition on `BV11`. -/
instance : Add BV11 := ⟨fun x y ↦ ⟨x + y, x.summable_abs_delta11.add y.summable_abs_delta11⟩⟩

/-- Pointwise negation on `BV11`. -/
instance : Neg BV11 := ⟨fun x ↦ ⟨-x, x.summable_abs_delta11.neg⟩⟩

/-- Pointwise subtraction on `BV11`. -/
instance : Sub BV11 := ⟨fun x y ↦ ⟨x - y, x.summable_abs_delta11.sub y.summable_abs_delta11⟩⟩

/-- Pointwise natural scalar multiplication on `BV11`. -/
instance : SMul ℕ BV11 := ⟨fun n x ↦ ⟨n • (x : ℕ × ℕ → ℝ), by
  have h : (n • (x : ℕ × ℕ → ℝ)) = (n : ℝ) • (x : ℕ × ℕ → ℝ) := by
    ext p
    simp
  rw [h]
  exact x.summable_abs_delta11.smul (n : ℝ)⟩⟩

/-- Pointwise integer scalar multiplication on `BV11`. -/
instance : SMul ℤ BV11 := ⟨fun z x ↦ ⟨z • (x : ℕ × ℕ → ℝ), by
  have h : (z • (x : ℕ × ℕ → ℝ)) = (z : ℝ) • (x : ℕ × ℕ → ℝ) := by
    ext p
    simp
  rw [h]
  exact x.summable_abs_delta11.smul (z : ℝ)⟩⟩

/-- Pointwise real scalar multiplication on `BV11`. -/
instance : SMul ℝ BV11 := ⟨fun c x ↦ ⟨c • x, x.summable_abs_delta11.smul c⟩⟩

/-- Additive commutative group structure on `BV11`. -/
instance : AddCommGroup BV11 :=
  toFun_injective.addCommGroup (fun x : BV11 ↦ (x : ℕ × ℕ → ℝ))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion of `0 : BV11` to `ℕ × ℕ → ℝ`. -/
theorem coe_zero : ((0 : BV11) : ℕ × ℕ → ℝ) = 0 := rfl

/-- Coercion of `x + y : BV11` to `ℕ × ℕ → ℝ`. -/
theorem coe_add (x y : BV11) : ((x + y : BV11) : ℕ × ℕ → ℝ) = x + y := rfl

/-- Coercion of `-x : BV11` to `ℕ × ℕ → ℝ`. -/
theorem coe_neg (x : BV11) : ((-x : BV11) : ℕ × ℕ → ℝ) = -x := rfl

/-- Coercion of `x - y : BV11` to `ℕ × ℕ → ℝ`. -/
theorem coe_sub (x y : BV11) : ((x - y : BV11) : ℕ × ℕ → ℝ) = x - y := rfl

/-- Coercion of `c • x : BV11` to `ℕ × ℕ → ℝ`. -/
theorem coe_smul (c : ℝ) (x : BV11) : ((c • x : BV11) : ℕ × ℕ → ℝ) = c • x := rfl

@[simp, grind =]
theorem zero_apply (p : ℕ × ℕ) : (0 : BV11) p = 0 := rfl

@[simp, grind =]
theorem add_apply (x y : BV11) (p : ℕ × ℕ) : (x + y) p = x p + y p := rfl

@[simp, grind =]
theorem neg_apply (x : BV11) (p : ℕ × ℕ) : (-x) p = -x p := rfl

@[simp, grind =]
theorem sub_apply (x y : BV11) (p : ℕ × ℕ) : (x - y) p = x p - y p := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (x : BV11) (p : ℕ × ℕ) : (c • x) p = c * x p := rfl

/-- Real vector space structure on `BV11`. -/
instance : Module ℝ BV11 :=
  toFun_injective.module ℝ
    { toFun := fun x : BV11 ↦ (x : ℕ × ℕ → ℝ)
      map_zero' := coe_zero
      map_add' := coe_add }
    coe_smul

/-- Map a `BV11` sequence to `lp (fun _ : ℕ × ℕ ↦ ℝ) 1` via `delta11`. -/
@[expose]
def toLp1 (x : BV11) : lp (fun _ : ℕ × ℕ ↦ ℝ) 1 :=
  ⟨delta11 x, (hasAbsSummableBV_iff_memℓp x).1 x.summable_abs_delta11⟩

/-- Recover a `BV11` sequence from `lp (fun _ : ℕ × ℕ ↦ ℝ) 1` via `rectPrefixSum`. -/
@[expose]
def ofLp1 (w : lp (fun _ : ℕ × ℕ ↦ ℝ) 1) : BV11 :=
  ⟨rectPrefixSum w, by
    rw [hasAbsSummableBV_iff_memℓp, delta11_rectPrefixSum]
    exact w.memℓp⟩

@[simp, grind =]
theorem toLp1_apply (x : BV11) (p : ℕ × ℕ) : toLp1 x p = delta11 x p := rfl

@[simp, grind =]
theorem ofLp1_apply (w : lp (fun _ : ℕ × ℕ ↦ ℝ) 1) (p : ℕ × ℕ) :
    ofLp1 w p = rectPrefixSum w p := rfl

/-- The `ℓ¹` norm of `toLp1 x` equals the `tsum` of `|delta11 x p|`. -/
theorem norm_toLp1 (x : BV11) :
    ‖toLp1 x‖ = ∑' p : ℕ × ℕ, |delta11 x p| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [toLp1_apply, Real.norm_eq_abs]

@[simp]
theorem toLp1_zero : toLp1 0 = 0 := by
  ext p
  simp [toLp1_apply, coe_zero]

@[simp]
theorem toLp1_add (x y : BV11) : toLp1 (x + y) = toLp1 x + toLp1 y := by
  ext p
  simp [toLp1_apply, coe_add, Pi.add_apply]

@[simp]
theorem toLp1_neg (x : BV11) : toLp1 (-x) = -toLp1 x := by
  ext p
  simp [toLp1_apply, coe_neg, Pi.neg_apply]

@[simp]
theorem toLp1_smul (c : ℝ) (x : BV11) : toLp1 (c • x) = c • toLp1 x := by
  ext p
  simp [toLp1_apply, coe_smul, Pi.smul_apply]

/-- Injectivity of `toLp1`. -/
theorem toLp1_injective : Function.Injective toLp1 := by
  intro x y h
  apply BV11.ext
  apply delta11_injective
  ext p
  exact congr_arg (fun w : lp (fun _ : ℕ × ℕ ↦ ℝ) 1 ↦ w p) h

/-- Normed additive commutative group structure on `BV11` with norm
`‖x‖ = ∑' p : ℕ × ℕ, |delta11 x p|` and induced metric `dist x y = ‖x - y‖`. -/
noncomputable instance : NormedAddCommGroup BV11 :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ∑' p : ℕ × ℕ, |delta11 x p|
      map_zero' := by
        rw [← norm_toLp1, toLp1_zero, norm_zero]
      add_le' := fun x y ↦ by
        rw [← norm_toLp1, ← norm_toLp1, ← norm_toLp1, toLp1_add]
        exact norm_add_le (toLp1 x) (toLp1 y)
      neg' := fun x ↦ by
        rw [← norm_toLp1, ← norm_toLp1, toLp1_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [← norm_toLp1, norm_eq_zero] at hx
        exact toLp1_injective (hx.trans toLp1_zero.symm) }

/-- Explicit series formula for the norm on `BV11`. -/
theorem norm_eq_tsum (x : BV11) :
    ‖x‖ = ∑' p : ℕ × ℕ, |delta11 x p| := rfl

/-- Explicit series formula for the metric on `BV11`. -/
theorem dist_eq_tsum (x y : BV11) :
    dist x y = ∑' p : ℕ × ℕ, |delta11 (fun q ↦ x q - y q) p| := by
  rw [dist_eq_norm, norm_eq_tsum]
  rfl

/-- Real normed vector space structure on `BV11`. -/
noncomputable instance : NormedSpace ℝ BV11 where
  norm_smul_le c x := by
    rw [norm_eq_tsum, norm_eq_tsum, ← norm_toLp1, ← norm_toLp1, toLp1_smul]
    exact norm_smul_le c (toLp1 x)

/-- Surjective linear isometry `BV11 ≃ₗᵢ[ℝ] lp (fun _ : ℕ × ℕ ↦ ℝ) 1` given by `delta11`, with
inverse `rectPrefixSum`. -/
@[expose]
noncomputable def toLp1Equiv : BV11 ≃ₗᵢ[ℝ] lp (fun _ : ℕ × ℕ ↦ ℝ) 1 where
  toFun := toLp1
  map_add' := toLp1_add
  map_smul' := toLp1_smul
  invFun := ofLp1
  left_inv x := by
    apply BV11.ext
    exact rectPrefixSum_delta11 x
  right_inv w := by
    ext p
    exact congr_fun (delta11_rectPrefixSum w) p
  norm_map' x := (norm_toLp1 x).trans (norm_eq_tsum x).symm

@[simp]
theorem toLp1Equiv_apply (x : BV11) (p : ℕ × ℕ) :
    toLp1Equiv x p = delta11 x p := rfl

@[simp]
theorem toLp1Equiv_symm_apply (w : lp (fun _ : ℕ × ℕ ↦ ℝ) 1) (p : ℕ × ℕ) :
    toLp1Equiv.symm w p = rectPrefixSum w p := rfl

/-- Completeness of `BV11`, transported along the linear isometry `toLp1Equiv` from
`lp (fun _ : ℕ × ℕ ↦ ℝ) 1`. -/
instance instCompleteSpace : CompleteSpace BV11 :=
  toLp1Equiv.toIsometryEquiv.completeSpace

/-- Every element of `BV11` is uniformly bounded by its `BV11` norm: `|x p| ≤ ‖x‖`. -/
theorem abs_apply_le_norm (x : BV11) (p : ℕ × ℕ) : |x p| ≤ ‖x‖ := by
  have hx : x p =
      ∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1), delta11 x q := by
    rw [Finset.sum_product]
    exact (congr_fun (rectPrefixSum_delta11 x) p).symm
  rw [hx, norm_eq_tsum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (x.summable_abs_delta11.sum_le_tsum _ (fun q _ ↦ abs_nonneg _))

/-- Coordinate evaluation `x ↦ x p` on `BV11` is `1`-Lipschitz. -/
theorem lipschitzWith_eval (p : ℕ × ℕ) : LipschitzWith 1 (fun x : BV11 ↦ x p) := by
  refine LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  exact abs_apply_le_norm (x - y) p

private lemma delta11_constOne (p : ℕ × ℕ) :
    delta11 (fun _ : ℕ × ℕ ↦ (1 : ℝ)) p = if p = (0, 0) then 1 else 0 := by
  rcases p with ⟨_ | m, _ | n⟩ <;> simp

/-- The constant-`1` double sequence as an element of `BV11`. -/
@[expose]
def constOne : BV11 where
  toFun := fun _ ↦ 1
  summable_abs_delta11 := by
    rw [hasAbsSummableBV_iff]
    refine summable_of_ne_finset_zero (s := {(0, 0)}) (fun p hp ↦ ?_)
    have hne : p ≠ (0, 0) := by simpa using hp
    simp [delta11_constOne, hne]

@[simp, grind =]
theorem constOne_apply (p : ℕ × ℕ) : constOne p = 1 := rfl

/-- The constant-`1` double sequence has `BV11` norm equal to `1`. -/
theorem norm_constOne : ‖constOne‖ = 1 := by
  rw [norm_eq_tsum]
  rw [tsum_eq_single (0, 0)]
  · change |delta11 (fun _ : ℕ × ℕ ↦ (1 : ℝ)) (0, 0)| = 1
    simp
  · intro p hp
    change |delta11 (fun _ : ℕ × ℕ ↦ (1 : ℝ)) p| = 0
    simp [delta11_constOne, hp]

end BV11

/-- The alternating checkerboard double sequence `(m, n) ↦ (-1) ^ (m + n)` does not have
absolutely summable bounded variation. -/
theorem not_hasAbsSummableBV_checkerboard :
    ¬ HasAbsSummableBV (fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ (p.1 + p.2)) := by
  intro h
  rw [hasAbsSummableBV_iff] at h
  have hcomp : Summable (fun n : ℕ ↦
      |delta11 (fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ (p.1 + p.2)) (n + 1, 1)|) :=
    h.comp_injective (i := fun n : ℕ ↦ (n + 1, 1)) (fun _ _ hab ↦ by simpa using hab)
  have hval : ∀ n : ℕ,
      |delta11 (fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ (p.1 + p.2)) (n + 1, 1)| = 4 := by
    intro n
    rw [delta11_succ_succ]
    have h1 : (-1 : ℝ) ^ (n + 1 + 1) - (-1 : ℝ) ^ (n + 1) - (-1 : ℝ) ^ (n + 1 + 0) +
        (-1 : ℝ) ^ (n + 0) = 4 * (-1 : ℝ) ^ n := by
      simp [pow_succ]
      ring
    rw [h1, abs_mul, abs_pow]
    norm_num
  simp_rw [hval] at hcomp
  have hzero : (4 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hcomp.tendsto_atTop_zero
  norm_num at hzero

end DoubleSequenceBV
