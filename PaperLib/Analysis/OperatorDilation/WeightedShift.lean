/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.ConcaveOperator
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Unilateral Operator-Weighted Shifts and Buchała's Polynomial Realization

This module develops unilateral operator-weighted shifts on the Hilbert sequence space
`lp (fun _ : ℕ ↦ H) 2` over an arbitrary `RCLike 𝕜` and Hilbert space `H`, together with
Buchała's polynomial realization theorem for $m$-isometric weighted shifts:

1. **Strict positivity of square roots**: `IsStrictlyPositive.posSqrt` shows that the
   positive square root `A.posSqrt` of a strictly positive Hilbert-space operator `A` is again
   strictly positive.
2. **Unilateral operator-weighted shifts**: `weightedShift` associates to any uniformly bounded
   weight sequence `w : ℕ → H →L[𝕜] H` the bounded shift
   `f ↦ (0, w 0 (f 0), w 1 (f 1), ...)`, with operator norm `⨆ n : ℕ, ‖w n‖`, explicit adjoint
   action, block products `shiftBlock`, partial weight products `partialWeightProd`, and power
   formulas.
3. **Block-diagonal formula and polynomial criterion**: `betaOp_weightedShift_apply` identifies
   `((weightedShift w hw).betaOp m f) j` with the block operator `shiftDiagBlock w m j (f j)`,
   `conj_partialWeightProd_shiftDiagBlock` relates `shiftDiagBlock w m j` to
   `Δ_[1]^[m] (k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) j`, and
   `isMIsometric_weightedShift_iff_denseRange` / `isMIsometric_weightedShift_iff_finiteDimensional`
   characterize $m$-isometric shifts under dense-range or finite-dimensional assumptions, with
   `exists_fwdDiff_eq_zero_not_isMIsometric_weightedShift` witnessing sharpness of dense range.
4. **Buchała's polynomial realization**: `exists_weightedShift_of_polynomial` constructs a
   strictly positive weight sequence realizing any operator polynomial `p : ℕ → H →L[𝕜] H`
   satisfying `Δ_[1]^[m] p = 0`, `p 0 = 1`, strict positivity, and quadratic step bounds, and
   `exists_strictMIsometric_polynomial_shift` constructs the canonical strictly $m$-isometric
   polynomial shift witness.

## Main declarations

* `IsStrictlyPositive.posSqrt`.
* `OperatorDilation.weightedShift`, `OperatorDilation.weightedShift_def`,
  `OperatorDilation.weightedShift_apply_zero`, `OperatorDilation.weightedShift_apply_succ`,
  `OperatorDilation.weightedShift_single`, `OperatorDilation.weightedShift_apply`,
  `OperatorDilation.opNorm_weightedShift_eq`, `OperatorDilation.adjoint_weightedShift_apply`.
* `OperatorDilation.shiftBlock`, `OperatorDilation.shiftBlock_def`,
  `OperatorDilation.shiftBlock_zero`, `OperatorDilation.shiftBlock_succ`,
  `OperatorDilation.shiftBlock_one`, `OperatorDilation.shiftBlock_add`,
  `OperatorDilation.shiftBlock_succ_right`, `OperatorDilation.partialWeightProd`,
  `OperatorDilation.partialWeightProd_def`, `OperatorDilation.partialWeightProd_zero`,
  `OperatorDilation.partialWeightProd_succ`, `OperatorDilation.shiftBlock_comp_partialWeightProd`.
* `OperatorDilation.pow_weightedShift_apply_add`,
  `OperatorDilation.pow_weightedShift_apply_of_lt`,
  `OperatorDilation.pow_adjoint_weightedShift_apply`,
  `OperatorDilation.pow_adjoint_comp_pow_weightedShift_apply`.
* `OperatorDilation.shiftDiagBlock`, `OperatorDilation.shiftDiagBlock_def`,
  `OperatorDilation.betaOp_weightedShift_apply`,
  `OperatorDilation.conj_partialWeightProd_shiftDiagBlock`,
  `OperatorDilation.isUnit_partialWeightProd_of_forall_isUnit`,
  `OperatorDilation.shiftDiagBlock_eq_of_isUnit`,
  `OperatorDilation.fwdDiff_partialWeightProd_eq_zero_of_isMIsometric`,
  `OperatorDilation.isMIsometric_weightedShift_iff_denseRange`,
  `OperatorDilation.isMIsometric_weightedShift_iff_finiteDimensional`.
* `OperatorDilation.unweightedShift`, `OperatorDilation.unweightedShift_def`,
  `OperatorDilation.unweightedShift_apply_zero`, `OperatorDilation.unweightedShift_apply_succ`,
  `OperatorDilation.unweightedShift_single`, `OperatorDilation.adjoint_comp_unweightedShift`,
  `OperatorDilation.exists_fwdDiff_eq_zero_not_isMIsometric_weightedShift`.
* `OperatorDilation.exists_weightedShift_of_polynomial`,
  `OperatorDilation.exists_strictMIsometric_polynomial_shift`.

## References

* Michał Buchała, *Every expansive $ m $-concave operator has $ m $-isometric dilation*,
  arXiv:2507.07252 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace InnerProduct fwdDiff

namespace IsStrictlyPositive

/-- The positive square root of a strictly positive Hilbert-space operator is strictly positive. -/
theorem posSqrt
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A : H →L[𝕜] H} (hA : IsStrictlyPositive A) : IsStrictlyPositive A.posSqrt := by
  obtain ⟨u, hu⟩ := hA.isUnit
  have hsq : A.posSqrt * A.posSqrt = A := posSqrt_comp_posSqrt hA.nonneg
  have hcomm : A.posSqrt * A = A * A.posSqrt := by
    calc A.posSqrt * A
        = A.posSqrt * (A.posSqrt * A.posSqrt) := by nth_rw 2 [← hsq]
      _ = (A.posSqrt * A.posSqrt) * A.posSqrt := by rw [mul_assoc]
      _ = A * A.posSqrt := by rw [hsq]
  have hcomm_u : A.posSqrt * (u : H →L[𝕜] H) = (u : H →L[𝕜] H) * A.posSqrt := by
    simpa [hu] using hcomm
  have hcomm_inv : (↑u⁻¹ : H →L[𝕜] H) * A.posSqrt = A.posSqrt * (↑u⁻¹ : H →L[𝕜] H) := by
    calc (↑u⁻¹ : H →L[𝕜] H) * A.posSqrt
        = (↑u⁻¹ : H →L[𝕜] H) * (A.posSqrt * (u : H →L[𝕜] H)) * (↑u⁻¹ : H →L[𝕜] H) := by
          rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = (↑u⁻¹ : H →L[𝕜] H) * ((u : H →L[𝕜] H) * A.posSqrt) * (↑u⁻¹ : H →L[𝕜] H) := by
          rw [hcomm_u]
      _ = A.posSqrt * (↑u⁻¹ : H →L[𝕜] H) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let Y : H →L[𝕜] H := (↑u⁻¹ : H →L[𝕜] H) * A.posSqrt
  have hleft : Y ∘L A.posSqrt = 1 := by
    change (↑u⁻¹ : H →L[𝕜] H) * A.posSqrt * A.posSqrt = 1
    rw [mul_assoc, hsq, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hright : A.posSqrt ∘L Y = 1 := by
    change A.posSqrt * ((↑u⁻¹ : H →L[𝕜] H) * A.posSqrt) = 1
    rw [← mul_assoc, ← hcomm_inv, mul_assoc, hsq, ← hu, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  exact IsStrictlyPositive.iff_of_unital.mpr
    ⟨posSqrt_nonneg A, ⟨⟨A.posSqrt, Y, hright, hleft⟩, rfl⟩⟩

end IsStrictlyPositive

namespace OperatorDilation

section Helpers

private lemma fwdDiff_iter_addMonoidHom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) (f : ℕ → G₁) (k n : ℕ) :
    Δ_[1]^[k] (fun i ↦ φ (f i)) n = φ (Δ_[1]^[k] f n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n, ← map_sub,
      Function.iterate_succ_apply', fwdDiff]

private lemma fwdDiff_iter_const_eq_zero {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (c : G) : Δ_[1]^[m] (fun _ : ℕ ↦ c) = 0 := by
  rcases m with _ | m
  · omega
  · rw [Function.iterate_succ_apply, fwdDiff_const]
    clear hm
    induction m with
    | zero => rfl
    | succ k ih =>
      ext n
      rw [Function.iterate_succ_apply', fwdDiff, ih]
      simp

private lemma choose_succ_le_mul {m n : ℕ} (hm : 1 ≤ m) (hn : m - 1 ≤ n) :
    (n + 1).choose (m - 1) ≤ m * n.choose (m - 1) := by
  set k := m - 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  have hm_eq : m = k + 1 := (Nat.sub_add_cancel hm).symm
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + d)
  have hfac' := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + d + 1)
  rw [show k + d - k = d by omega] at hfac
  rw [show k + d + 1 - k = d + 1 by omega, Nat.factorial_succ] at hfac'
  have hident : (d + 1) * (k + d + 1).choose k = (k + d + 1) * (k + d).choose k := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos d)) ?_
    calc (d + 1) * (k + d + 1).choose k * (Nat.factorial k * Nat.factorial d)
        = (k + d + 1).choose k * Nat.factorial k * ((d + 1) * Nat.factorial d) := by ring
      _ = Nat.factorial (k + d + 1) := hfac'
      _ = (k + d + 1) * Nat.factorial (k + d) := Nat.factorial_succ (k + d)
      _ = (k + d + 1) * ((k + d).choose k * Nat.factorial k * Nat.factorial d) := by rw [hfac]
      _ = (k + d + 1) * (k + d).choose k * (Nat.factorial k * Nat.factorial d) := by ring
  have hbound : k + d + 1 ≤ (k + 1) * (d + 1) := by nlinarith
  have hle : (d + 1) * (k + d + 1).choose k ≤ (d + 1) * ((k + 1) * (k + d).choose k) := by
    calc (d + 1) * (k + d + 1).choose k
        = (k + d + 1) * (k + d).choose k := hident
      _ ≤ (k + 1) * (d + 1) * (k + d).choose k := Nat.mul_le_mul_right _ hbound
      _ = (d + 1) * ((k + 1) * (k + d).choose k) := by ring
  simpa [hd, hm_eq] using Nat.le_of_mul_le_mul_left hle (Nat.succ_pos d)

end Helpers

section WeightedShift

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma shiftTerm_norm_sq_le (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (f : lp (fun _ : ℕ ↦ H) 2) (k : ℕ) :
    ‖w k (f k)‖ ^ (2 : ℝ≥0∞).toReal ≤ (⨆ n : ℕ, ‖w n‖) ^ 2 * ‖f k‖ ^ (2 : ℝ≥0∞).toReal := by
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ‖w k (f k)‖ ^ 2 ≤ (‖w k‖ * ‖f k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((w k).le_opNorm (f k)) 2
    _ ≤ ((⨆ n : ℕ, ‖w n‖) * ‖f k‖) ^ 2 := by gcongr; exact le_ciSup hw k
    _ = (⨆ n : ℕ, ‖w n‖) ^ 2 * ‖f k‖ ^ 2 := mul_pow _ _ 2

private lemma memℓp_weightedShift (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (f : lp (fun _ : ℕ ↦ H) 2) :
    Memℓp (fun n : ℕ ↦ Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k))) 2 := by
  let g : ℕ → H := fun n ↦ Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k))
  refine memℓp_gen ((summable_nat_add_iff (f := fun k ↦ ‖g k‖ ^ (2 : ℝ≥0∞).toReal) 1).mp ?_)
  have hf := (lp.memℓp f).summable (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (shiftTerm_norm_sq_le w hw f)
    (hf.mul_left ((⨆ n : ℕ, ‖w n‖) ^ 2))

/-- The unilateral operator-weighted shift `S(f_0, f_1, ...) = (0, w 0 (f 0), w 1 (f 1), ...)`
on `lp (fun _ : ℕ ↦ H) 2` associated with a uniformly bounded sequence of weights
`w : ℕ → H →L[𝕜] H`. -/
noncomputable def weightedShift (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k)),
          memℓp_weightedShift w hw f⟩
      map_add' := fun f g ↦ by
        ext n
        change Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k ((f + g) k)) =
          Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k)) +
            Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (g k))
        rcases n with _ | n <;> simp [map_add]
      map_smul' := fun c f ↦ by
        ext n
        change Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k ((c • f) k)) =
          c • Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k))
        rcases n with _ | n <;> simp [map_smul] }
    (⨆ n : ℕ, ‖w n‖)
    fun f ↦ by
      set M : ℝ := ⨆ n : ℕ, ‖w n‖
      have hM0 : 0 ≤ M := (norm_nonneg (w 0)).trans (le_ciSup hw 0)
      refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hM0 (norm_nonneg f)) ?_
      let g : lp (fun _ : ℕ ↦ H) 2 := ⟨_, memℓp_weightedShift w hw f⟩
      have hg := (lp.memℓp g).summable (by norm_num)
      have hf := (lp.memℓp f).summable (by norm_num)
      calc ∑' n : ℕ, ‖g n‖ ^ (2 : ℝ≥0∞).toReal
          = ‖g 0‖ ^ (2 : ℝ≥0∞).toReal + ∑' k : ℕ, ‖g (k + 1)‖ ^ (2 : ℝ≥0∞).toReal :=
            hg.tsum_eq_zero_add
        _ = ∑' k : ℕ, ‖g (k + 1)‖ ^ (2 : ℝ≥0∞).toReal := by simp [g]
        _ ≤ ∑' k : ℕ, M ^ 2 * ‖f k‖ ^ (2 : ℝ≥0∞).toReal :=
            ((summable_nat_add_iff 1).mpr hg).tsum_le_tsum (shiftTerm_norm_sq_le w hw f)
              (hf.mul_left (M ^ 2))
        _ = M ^ 2 * ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
            rw [tsum_mul_left, lp.norm_rpow_eq_tsum (by norm_num) f]
        _ = (M * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]

/-- Definitional coordinate representation of `OperatorDilation.weightedShift`. -/
theorem weightedShift_def (w : ℕ → H →L[𝕜] H) (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖))
    (f : lp (fun _ : ℕ ↦ H) 2) :
    ⇑(weightedShift w hw f) =
      fun n ↦ Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k)) := by rfl

/-- Coordinate formula for `OperatorDilation.weightedShift`. -/
theorem weightedShift_apply (w : ℕ → H →L[𝕜] H) (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖))
    (f : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    weightedShift w hw f n =
      Nat.casesOn (motive := fun _ ↦ H) n 0 (fun k ↦ w k (f k)) := by rfl

/-- The `0`-th coordinate of a unilateral weighted shift is `0`. -/
@[simp, grind =]
theorem weightedShift_apply_zero (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (f : lp (fun _ : ℕ ↦ H) 2) :
    weightedShift w hw f 0 = 0 := by rfl

/-- The `(n + 1)`-st coordinate of a unilateral weighted shift is `w n (f n)`. -/
@[simp, grind =]
theorem weightedShift_apply_succ (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (f : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    weightedShift w hw f (n + 1) = w n (f n) := by rfl

/-- Action of `OperatorDilation.weightedShift` on an elementary vector `lp.single 2 n x`. -/
@[simp, grind =]
theorem weightedShift_single (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (n : ℕ) (x : H) :
    weightedShift w hw (lp.single 2 n x) = lp.single 2 (n + 1) (w n x) := by
  ext k
  rcases k with _ | k
  · simp [lp.single_apply]
  · simp only [weightedShift_apply_succ, lp.single_apply, Pi.single_apply, Nat.succ.injEq]
    split_ifs with h
    · subst h; rfl
    · simp

/-- The operator norm of `weightedShift w hw` equals `⨆ n : ℕ, ‖w n‖`. -/
theorem opNorm_weightedShift_eq (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    ‖weightedShift w hw‖ = ⨆ n : ℕ, ‖w n‖ := by
  have hM0 : 0 ≤ ⨆ n : ℕ, ‖w n‖ := (norm_nonneg (w 0)).trans (le_ciSup hw 0)
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ hM0 _) (ciSup_le fun n ↦ ?_)
  refine (w n).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  calc ‖w n x‖
      = ‖lp.single (E := fun _ : ℕ ↦ H) 2 (n + 1) (w n x)‖ :=
        (lp.norm_single (E := fun _ : ℕ ↦ H) (p := 2) (by norm_num) (n + 1) (w n x)).symm
    _ = ‖weightedShift w hw (lp.single 2 n x)‖ := by rw [weightedShift_single]
    _ ≤ ‖weightedShift w hw‖ * ‖lp.single (E := fun _ : ℕ ↦ H) 2 n x‖ :=
        (weightedShift w hw).le_opNorm _
    _ = ‖weightedShift w hw‖ * ‖x‖ := by
        rw [lp.norm_single (E := fun _ : ℕ ↦ H) (p := 2) (by norm_num) n x]

/-- Coordinate formula for the adjoint of `OperatorDilation.weightedShift`. -/
@[simp, grind =]
theorem adjoint_weightedShift_apply [CompleteSpace H] (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (g : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    (((weightedShift w hw)†) g) n = ((w n)†) (g (n + 1)) := by
  refine ext_inner_left 𝕜 fun x ↦ ?_
  calc ⟪x, (((weightedShift w hw)†) g) n⟫_𝕜
      = ⟪lp.single (E := fun _ : ℕ ↦ H) 2 n x, ((weightedShift w hw)†) g⟫_𝕜 :=
        (lp.inner_single_left (𝕜 := 𝕜) n x (((weightedShift w hw)†) g)).symm
    _ = ⟪weightedShift w hw (lp.single 2 n x), g⟫_𝕜 := adjoint_inner_right _ _ _
    _ = ⟪lp.single (E := fun _ : ℕ ↦ H) 2 (n + 1) (w n x), g⟫_𝕜 := by
        rw [weightedShift_single]
    _ = ⟪w n x, g (n + 1)⟫_𝕜 := lp.inner_single_left (𝕜 := 𝕜) (n + 1) (w n x) g
    _ = ⟪x, ((w n)†) (g (n + 1))⟫_𝕜 := (adjoint_inner_right (w n) x (g (n + 1))).symm

/-! ### Block products, partial weight products, and powers -/

/-- The subtraction-free ordered block product `shiftBlock w j r = w (j + r - 1) ∘L ⋯ ∘L w j`,
with `shiftBlock w j 0 = 1`. -/
noncomputable def shiftBlock (w : ℕ → H →L[𝕜] H) (j : ℕ) : ℕ → H →L[𝕜] H
  | 0 => 1
  | r + 1 => w (j + r) ∘L shiftBlock w j r

/-- Definitional recursion formula for `OperatorDilation.shiftBlock`. -/
theorem shiftBlock_def (w : ℕ → H →L[𝕜] H) (j : ℕ) :
    shiftBlock w j = Nat.rec 1 (fun r A ↦ w (j + r) ∘L A) := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => change w (j + r) ∘L shiftBlock w j r = w (j + r) ∘L _; rw [ih]

/-- Base case `shiftBlock w j 0 = 1`. -/
@[simp, grind =]
theorem shiftBlock_zero (w : ℕ → H →L[𝕜] H) (j : ℕ) : shiftBlock w j 0 = 1 := by rfl

/-- Recursive step `shiftBlock w j (r + 1) = w (j + r) ∘L shiftBlock w j r`. -/
theorem shiftBlock_succ (w : ℕ → H →L[𝕜] H) (j r : ℕ) :
    shiftBlock w j (r + 1) = w (j + r) ∘L shiftBlock w j r := by rfl

/-- Length-one block product `shiftBlock w j 1 = w j`. -/
@[simp, grind =]
theorem shiftBlock_one (w : ℕ → H →L[𝕜] H) (j : ℕ) : shiftBlock w j 1 = w j := by
  rw [shiftBlock_succ, shiftBlock_zero, add_zero, ← mul_def, mul_one]

/-- Block composition law `shiftBlock w (j + r) s ∘L shiftBlock w j r = shiftBlock w j (r + s)`. -/
theorem shiftBlock_add (w : ℕ → H →L[𝕜] H) (j r s : ℕ) :
    shiftBlock w (j + r) s ∘L shiftBlock w j r = shiftBlock w j (r + s) := by
  induction s with
  | zero => simp [← mul_def]
  | succ s ih =>
    rw [shiftBlock_succ, comp_assoc, ih, Nat.add_assoc, ← Nat.add_assoc r s 1, ← shiftBlock_succ]

/-- Shifting the left factor out of `shiftBlock`. -/
theorem shiftBlock_succ_right (w : ℕ → H →L[𝕜] H) (j r : ℕ) :
    shiftBlock w (j + 1) r ∘L w j = shiftBlock w j (r + 1) := by
  simpa [Nat.add_comm 1 r] using shiftBlock_add w j 1 r

/-- The partial weight product `partialWeightProd w k = w (k - 1) ∘L ⋯ ∘L w 0`, with
`partialWeightProd w 0 = 1`. -/
noncomputable def partialWeightProd (w : ℕ → H →L[𝕜] H) (k : ℕ) : H →L[𝕜] H :=
  shiftBlock w 0 k

/-- Definitional formula for `OperatorDilation.partialWeightProd`. -/
theorem partialWeightProd_def (w : ℕ → H →L[𝕜] H) (k : ℕ) :
    partialWeightProd w k = shiftBlock w 0 k := by rfl

/-- Base case `partialWeightProd w 0 = 1`. -/
@[simp, grind =]
theorem partialWeightProd_zero (w : ℕ → H →L[𝕜] H) : partialWeightProd w 0 = 1 := by rfl

/-- Recursive step `partialWeightProd w (k + 1) = w k ∘L partialWeightProd w k`. -/
theorem partialWeightProd_succ (w : ℕ → H →L[𝕜] H) (k : ℕ) :
    partialWeightProd w (k + 1) = w k ∘L partialWeightProd w k := by
  rw [partialWeightProd_def, shiftBlock_succ, zero_add, partialWeightProd_def]

/-- Factorization `shiftBlock w j r ∘L partialWeightProd w j = partialWeightProd w (j + r)`. -/
theorem shiftBlock_comp_partialWeightProd (w : ℕ → H →L[𝕜] H) (j r : ℕ) :
    shiftBlock w j r ∘L partialWeightProd w j = partialWeightProd w (j + r) := by
  simpa [partialWeightProd_def] using shiftBlock_add w 0 j r

/-- If every weight `w k` for `k < j` is invertible, then `partialWeightProd w j` is invertible. -/
theorem isUnit_partialWeightProd_of_forall_isUnit {w : ℕ → H →L[𝕜] H} {j : ℕ}
    (hw : ∀ k < j, IsUnit (w k)) : IsUnit (partialWeightProd w j) := by
  induction j with
  | zero => rw [partialWeightProd_zero]; exact isUnit_one
  | succ j ih =>
    rw [partialWeightProd_succ, ← mul_def]
    exact (hw j (Nat.lt_succ_self j)).mul (ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk))

/-- Shifted coordinate formula for powers of `OperatorDilation.weightedShift`. -/
@[simp, grind =]
theorem pow_weightedShift_apply_add (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (r : ℕ)
    (f : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    ((weightedShift w hw ^ r) f) (n + r) = shiftBlock w n r (f n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ← Nat.add_assoc,
      weightedShift_apply_succ, ih, shiftBlock_succ, comp_apply]

/-- Coordinates strictly below `r` vanish under `weightedShift w hw ^ r`. -/
theorem pow_weightedShift_apply_of_lt (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) {r n : ℕ} (hn : n < r)
    (f : lp (fun _ : ℕ ↦ H) 2) :
    ((weightedShift w hw ^ r) f) n = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    rcases n with _ | k
    · exact weightedShift_apply_zero w hw _
    · rw [weightedShift_apply_succ, ih (by omega), map_zero]

/-- Coordinate formula for powers of `(weightedShift w hw)†`. -/
@[simp, grind =]
theorem pow_adjoint_weightedShift_apply [CompleteSpace H] (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (r : ℕ)
    (g : lp (fun _ : ℕ ↦ H) 2) (j : ℕ) :
    (((weightedShift w hw)† ^ r) g) j = ((shiftBlock w j r)†) (g (j + r)) := by
  induction r generalizing j with
  | zero => simp [adjoint_one]
  | succ r ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, adjoint_weightedShift_apply, ih,
      ← comp_apply ((w j)†), ← adjoint_comp, shiftBlock_succ_right, Nat.add_right_comm j 1 r,
      Nat.add_assoc]

/-- Coordinate formula for `((weightedShift w hw)† ^ r) ∘L (weightedShift w hw ^ r)`. -/
@[grind =]
theorem pow_adjoint_comp_pow_weightedShift_apply [CompleteSpace H] (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (r : ℕ)
    (f : lp (fun _ : ℕ ↦ H) 2) (j : ℕ) :
    ((((weightedShift w hw)† ^ r) ∘L (weightedShift w hw ^ r)) f) j =
      ((shiftBlock w j r)† ∘L shiftBlock w j r) (f j) := by
  rw [comp_apply, pow_adjoint_weightedShift_apply, pow_weightedShift_apply_add, comp_apply]

end WeightedShift

/-! ### Block-diagonal formula for `betaOp` and polynomial criterion -/

section BetaCriterion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The `j`-th diagonal block `B_{m, j}` appearing in the coordinate expansion of
`(weightedShift w hw).betaOp m`. -/
noncomputable def shiftDiagBlock (w : ℕ → H →L[𝕜] H) (m j : ℕ) : H →L[𝕜] H :=
  ∑ r ∈ Finset.range (m + 1),
    (((-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) : ℤ) : 𝕜) •
      ((shiftBlock w j r)† ∘L shiftBlock w j r)

/-- Definitional formula for `OperatorDilation.shiftDiagBlock`. -/
theorem shiftDiagBlock_def (w : ℕ → H →L[𝕜] H) (m j : ℕ) :
    shiftDiagBlock w m j =
      ∑ r ∈ Finset.range (m + 1),
        (((-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) : ℤ) : 𝕜) •
          ((shiftBlock w j r)† ∘L shiftBlock w j r) := by rfl

/-- Block-diagonal action of `(weightedShift w hw).betaOp m` on `lp (fun _ : ℕ ↦ H) 2`. -/
theorem betaOp_weightedShift_apply (w : ℕ → H →L[𝕜] H)
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (m : ℕ)
    (f : lp (fun _ : ℕ ↦ H) 2) (j : ℕ) :
    ((weightedShift w hw).betaOp m f) j = shiftDiagBlock w m j (f j) := by
  rw [betaOp_eq_sum, sum_apply, FunLike.coe_sum, Finset.sum_apply, shiftDiagBlock_def, sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, FunLike.coe_smul, Pi.smul_apply, pow_adjoint_comp_pow_weightedShift_apply,
    smul_apply]

/-- Conjugation of `shiftDiagBlock w m j` by `partialWeightProd w j` equals the `m`-th forward
difference of `k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k` at `j`. -/
theorem conj_partialWeightProd_shiftDiagBlock (w : ℕ → H →L[𝕜] H) (m j : ℕ) :
    (partialWeightProd w j)† ∘L shiftDiagBlock w m j ∘L partialWeightProd w j =
      Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) j := by
  rw [shiftDiagBlock_def, fwdDiff_iter_eq_sum_shift]
  simp only [← ContinuousLinearMap.mul_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul 𝕜, smul_eq_mul, mul_one]
  congr 1
  change (partialWeightProd w j)† ∘L (((shiftBlock w j r)† ∘L shiftBlock w j r) ∘L
    partialWeightProd w j) = (partialWeightProd w (j + r))† ∘L partialWeightProd w (j + r)
  rw [comp_assoc ((shiftBlock w j r)†), shiftBlock_comp_partialWeightProd, ← comp_assoc,
    ← adjoint_comp, shiftBlock_comp_partialWeightProd]

/-- Whenever `partialWeightProd w j` is invertible, `shiftDiagBlock w m j` is obtained by
conjugating `Δ_[1]^[m] (k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) j` by
`(Ring.inverse (partialWeightProd w j))`. -/
theorem shiftDiagBlock_eq_of_isUnit {w : ℕ → H →L[𝕜] H} {m j : ℕ}
    (hP : IsUnit (partialWeightProd w j)) :
    shiftDiagBlock w m j =
      (Ring.inverse (partialWeightProd w j))† ∘L
        Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) j ∘L
          Ring.inverse (partialWeightProd w j) := by
  have hmul : partialWeightProd w j ∘L Ring.inverse (partialWeightProd w j) = 1 :=
    Ring.mul_inverse_cancel (partialWeightProd w j) hP
  rw [← conj_partialWeightProd_shiftDiagBlock]
  calc shiftDiagBlock w m j
      = 1† ∘L shiftDiagBlock w m j ∘L 1 := by rw [adjoint_one, one_def, id_comp, comp_id]
    _ = (partialWeightProd w j ∘L Ring.inverse (partialWeightProd w j))† ∘L
          shiftDiagBlock w m j ∘L
            (partialWeightProd w j ∘L Ring.inverse (partialWeightProd w j)) := by rw [hmul]
    _ = (Ring.inverse (partialWeightProd w j))† ∘L
          ((partialWeightProd w j)† ∘L shiftDiagBlock w m j ∘L partialWeightProd w j) ∘L
            Ring.inverse (partialWeightProd w j) := by
        rw [adjoint_comp]; simp only [comp_assoc]

/-- If `weightedShift w hw` is `m`-isometric, then the `m`-th forward difference of
`k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k` vanishes identically. -/
theorem fwdDiff_partialWeightProd_eq_zero_of_isMIsometric {w : ℕ → H →L[𝕜] H}
    {hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)} {m : ℕ}
    (hS : (weightedShift w hw).IsMIsometric m) :
    Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = 0 := by
  ext j x
  have hdiag : shiftDiagBlock w m j = 0 := by
    ext y
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ H) 2 ↦ f j)
      (congrArg (fun A ↦ A (lp.single 2 j y)) hS.betaOp_eq_zero)
    rw [betaOp_weightedShift_apply, lp.single_apply_self] at h0
    simpa using h0
  change (Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) j) x = 0
  rw [← conj_partialWeightProd_shiftDiagBlock, hdiag, zero_comp, comp_zero, zero_apply]

/-- Polynomial criterion for `m`-isometric weighted shifts when every weight has dense range. -/
theorem isMIsometric_weightedShift_iff_denseRange {w : ℕ → H →L[𝕜] H}
    {hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)} {m : ℕ} (hm : 1 ≤ m)
    (hdense : ∀ j : ℕ, DenseRange (w j)) :
    (weightedShift w hw).IsMIsometric m ↔
      Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = 0 := by
  refine ⟨fwdDiff_partialWeightProd_eq_zero_of_isMIsometric, fun hdiff ↦ ?_⟩
  have hdense_P : ∀ j : ℕ, DenseRange (partialWeightProd w j) := fun j ↦ by
    induction j with
    | zero =>
      rw [partialWeightProd_zero]
      exact Function.surjective_id.denseRange
    | succ j ih =>
      rw [partialWeightProd_succ]
      exact (hdense j).comp ih (w j).continuous
  have hdiag : ∀ j : ℕ, shiftDiagBlock w m j = 0 := fun j ↦ by
    have hconj : (partialWeightProd w j)† ∘L shiftDiagBlock w m j ∘L partialWeightProd w j = 0 := by
      rw [conj_partialWeightProd_shiftDiagBlock, hdiff, Pi.zero_apply]
    have hker : ∀ z : H, ((partialWeightProd w j)†) z = 0 → z = 0 := fun z hz ↦ by
      have horth : ∀ y : H, ⟪z, partialWeightProd w j y⟫_𝕜 = 0 := fun y ↦ by
        rw [← adjoint_inner_left, hz, inner_zero_left]
      have hzero : (fun v : H ↦ ⟪z, v⟫_𝕜) = fun _ ↦ 0 :=
        (hdense_P j).equalizer (continuous_const.inner continuous_id)
          continuous_const (funext horth)
      exact inner_self_eq_zero.mp (congrFun hzero z)
    have hcomp : shiftDiagBlock w m j ∘L partialWeightProd w j = 0 := by
      ext x
      exact hker _ (by simpa [comp_apply] using congrArg (fun A ↦ A x) hconj)
    exact DFunLike.coe_injective <|
      (hdense_P j).equalizer (shiftDiagBlock w m j).continuous
        (0 : H →L[𝕜] H).continuous (funext fun x ↦ by
          simpa [comp_apply] using congrArg (fun A ↦ A x) hcomp)
  refine isMIsometric_iff.mpr ⟨hm, ?_⟩
  ext f j
  rw [betaOp_weightedShift_apply, hdiag, zero_apply, zero_apply, FunLike.coe_zero, Pi.zero_apply]

/-- Polynomial criterion for `m`-isometric weighted shifts on a finite-dimensional Hilbert space. -/
theorem isMIsometric_weightedShift_iff_finiteDimensional [FiniteDimensional 𝕜 H]
    {w : ℕ → H →L[𝕜] H} {hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)} {m : ℕ} (hm : 1 ≤ m) :
    (weightedShift w hw).IsMIsometric m ↔
      Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = 0 := by
  refine ⟨fwdDiff_partialWeightProd_eq_zero_of_isMIsometric, fun hdiff ↦ ?_⟩
  have hinj : ∀ j : ℕ, Function.Injective (partialWeightProd w j) := by
    intro j
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hge : ∀ k : ℕ, j ≤ k → partialWeightProd w k x = 0 := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [← shiftBlock_comp_partialWeightProd, comp_apply, hx, map_zero]
    let a : ℕ → ℝ := fun k ↦ ‖partialWeightProd w k x‖ ^ 2
    let φ : (H →L[𝕜] H) →+ ℝ :=
      { toFun := fun A ↦ RCLike.re ⟪A x, x⟫_𝕜
        map_zero' := by simp
        map_add' := fun A B ↦ by simp [inner_add_left, map_add] }
    have ha_eq : a = fun k ↦ φ ((partialWeightProd w k)† ∘L partialWeightProd w k) := by
      ext k
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, comp_apply, adjoint_inner_left, a]
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) _
    have ha_diff : Δ_[1]^[m] a = 0 := by
      ext n
      rw [ha_eq, fwdDiff_iter_addMonoidHom, hdiff, Pi.zero_apply, map_zero, Pi.zero_apply]
    have ha_vanish : ∀ d k : ℕ, j - d ≤ k → a k = 0 := fun d ↦ by
      induction d with
      | zero => intro k hk; simp [a, hge k (by omega)]
      | succ d ih =>
        intro k hk
        by_cases hk' : j - d ≤ k
        · exact ih k hk'
        · have hsum := congrFun ha_diff k
          rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply, Finset.sum_range_succ'] at hsum
          have htail : ∑ r ∈ Finset.range m,
              ((-1 : ℤ) ^ (m - (r + 1)) * (m.choose (r + 1) : ℤ)) • a (k + (r + 1) • 1) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [smul_eq_mul, mul_one, ih (k + (r + 1)) (by omega), smul_zero]
          rw [htail, zero_add, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            zero_smul, add_zero, zsmul_eq_mul] at hsum
          push_cast at hsum
          exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0))
    simpa [a] using ha_vanish j 0 (by omega)
  have hdense : ∀ j : ℕ, DenseRange (w j) := fun j ↦ by
    have hsurjP : Function.Surjective (partialWeightProd w (j + 1)) :=
      LinearMap.injective_iff_surjective.mp (hinj (j + 1))
    rw [partialWeightProd_succ, coe_comp] at hsurjP
    exact (Function.Surjective.of_comp hsurjP).denseRange
  exact (isMIsometric_weightedShift_iff_denseRange hm hdense).mpr hdiff

end BetaCriterion

/-! ### Unweighted shift and dense-range sharpness witness -/

section DenseRangeCounterexample

/-- The unilateral unweighted shift `S(f_0, f_1, ...) = (0, f_0, f_1, ...)` on
`lp (fun _ : ℕ ↦ H) 2`. -/
noncomputable def unweightedShift (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2 :=
  weightedShift (fun _ : ℕ ↦ (1 : H →L[𝕜] H))
    ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_id_le⟩

section

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Definitional characterization of `OperatorDilation.unweightedShift`. -/
theorem unweightedShift_def :
    unweightedShift 𝕜 H =
      weightedShift (fun _ : ℕ ↦ (1 : H →L[𝕜] H))
        ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_id_le⟩ := by rfl

/-- The `0`-th coordinate of `OperatorDilation.unweightedShift` is `0`. -/
@[simp, grind =]
theorem unweightedShift_apply_zero (f : lp (fun _ : ℕ ↦ H) 2) :
    unweightedShift 𝕜 H f 0 = 0 := by rfl

/-- The `(n + 1)`-st coordinate of `OperatorDilation.unweightedShift` is `f n`. -/
@[simp, grind =]
theorem unweightedShift_apply_succ (f : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    unweightedShift 𝕜 H f (n + 1) = f n := by rfl

/-- Action of `OperatorDilation.unweightedShift` on `lp.single 2 n x`. -/
@[simp, grind =]
theorem unweightedShift_single (n : ℕ) (x : H) :
    unweightedShift 𝕜 H (lp.single 2 n x) = lp.single 2 (n + 1) x := by
  simpa [unweightedShift_def] using
    weightedShift_single (fun _ : ℕ ↦ (1 : H →L[𝕜] H))
      ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_id_le⟩ n x

/-- The unweighted shift is an isometry: `(unweightedShift 𝕜 H)† ∘L unweightedShift 𝕜 H = 1`. -/
@[simp]
theorem adjoint_comp_unweightedShift [CompleteSpace H] :
    (unweightedShift 𝕜 H)† ∘L unweightedShift 𝕜 H = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun j ↦ ?_)
  rw [comp_apply, one_apply_eq_self]
  calc (((unweightedShift 𝕜 H)†) (unweightedShift 𝕜 H f)) j
      = (((weightedShift (fun _ : ℕ ↦ (1 : H →L[𝕜] H))
          ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_id_le⟩)†) (unweightedShift 𝕜 H f)) j := rfl
    _ = ((1 : H →L[𝕜] H)†) (unweightedShift 𝕜 H f (j + 1)) :=
        adjoint_weightedShift_apply _ _ (unweightedShift 𝕜 H f) j
    _ = f j := by rw [adjoint_one, one_apply_eq_self, unweightedShift_apply_succ]

end

/-- Concrete counterexample showing that the dense-range hypothesis is necessary in
`isMIsometric_weightedShift_iff_denseRange`: on `H = lp (fun _ : ℕ ↦ 𝕜) 2`, there exists a
uniformly bounded weight sequence `w` such that
`Δ_[1]^[m] (k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = 0` for all `m ≥ 1`, yet
`weightedShift w hw` is not `m`-isometric for any `m ≥ 1`. -/
theorem exists_fwdDiff_eq_zero_not_isMIsometric_weightedShift (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (w : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
      (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      (∀ m : ℕ, 1 ≤ m →
        Δ_[1]^[m] (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = 0) ∧
      (∀ m : ℕ, 1 ≤ m → ¬ (weightedShift w hw).IsMIsometric m) := by
  let H := lp (fun _ : ℕ ↦ 𝕜) 2
  let e₀ : H := lp.single 2 0 (1 : 𝕜)
  let U : H →L[𝕜] H := unweightedShift 𝕜 𝕜
  let P₁ : H →L[𝕜] H := (innerSL 𝕜 e₀).smulRight e₀
  let w : ℕ → H →L[𝕜] H
    | 0 => U
    | 1 => 1 + P₁
    | _ + 2 => 1
  have hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖) := by
    refine ⟨max ‖w 0‖ (max ‖w 1‖ 1), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n with _ | _ | n
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_of_le_right norm_id_le)
  have hP₁U : P₁ ∘L U = 0 := by
    ext f j
    have hinner : ⟪e₀, U f⟫_𝕜 = 0 := by
      change ⟪lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜), U f⟫_𝕜 = 0
      rw [lp.inner_single_left, unweightedShift_apply_zero, inner_zero_right]
    simp [P₁, smulRight_apply, hinner]
  have hP_eq : ∀ k : ℕ, 1 ≤ k → partialWeightProd w k = U := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [partialWeightProd_succ]
      rcases k with _ | _ | k
      · rw [partialWeightProd_zero, ← mul_def, mul_one]
      · rw [ih (by omega)]; exact show (1 + P₁) ∘L U = U by
          rw [add_comp, ← mul_def, one_mul, hP₁U, add_zero]
      · rw [ih (by omega)]; exact show 1 ∘L U = U by rw [← mul_def, one_mul]
  have hPP : ∀ k : ℕ, (partialWeightProd w k)† ∘L partialWeightProd w k = 1 := fun k ↦ by
    rcases k with _ | k
    · rw [partialWeightProd_zero, adjoint_one, ← mul_def, one_mul]
    · rw [hP_eq (k + 1) (by omega), adjoint_comp_unweightedShift]
  refine ⟨w, hw, fun m hm ↦ ?_, fun m hm hmisom ↦ ?_⟩
  · rw [show (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = fun _ ↦ 1 from
      funext hPP]
    exact fwdDiff_iter_const_eq_zero hm (1 : H →L[𝕜] H)
  · have hdiag : shiftDiagBlock w m 1 = 0 := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ H) 2 ↦ f 1)
        (congrArg (fun A ↦ A (lp.single 2 1 y)) hmisom.betaOp_eq_zero)
      rw [betaOp_weightedShift_apply, lp.single_apply_self] at h0
      simpa using h0
    have he₀_inner : ⟪e₀, e₀⟫_𝕜 = 1 := by
      change ⟪lp.single (E := fun _ : ℕ ↦ 𝕜) 2 0 (1 : 𝕜), lp.single 2 0 (1 : 𝕜)⟫_𝕜 = 1
      rw [lp.inner_single_left, lp.single_apply_self, RCLike.inner_apply, map_one, mul_one]
    have hw₁e₀ : w 1 e₀ = (2 : 𝕜) • e₀ := by
      have hP₁e₀ : P₁ e₀ = e₀ := by rw [smulRight_apply, innerSL_apply_apply, he₀_inner, one_smul]
      change (1 + P₁) e₀ = (2 : 𝕜) • e₀
      rw [add_apply, one_apply_eq_self, hP₁e₀, two_smul]
    have hblock : ∀ r : ℕ, 1 ≤ r → shiftBlock w 1 r = w 1 := fun r hr ↦ by
      induction r with
      | zero => omega
      | succ r ih =>
        rcases r with _ | r
        · simp
        · rw [shiftBlock_succ, ih (by omega), show 1 + (r + 1) = r + 2 from by omega]
          exact show 1 ∘L w 1 = w 1 by rw [← mul_def, one_mul]
    have hre_block : ∀ r : ℕ,
        RCLike.re ⟪((shiftBlock w 1 r)† ∘L shiftBlock w 1 r) e₀, e₀⟫_𝕜 =
          if r = 0 then (1 : ℝ) else 4 := fun r ↦ by
      rcases r with _ | r
      · rw [shiftBlock_zero, adjoint_one, ← mul_def, one_mul, one_apply_eq_self,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), he₀_inner, RCLike.one_re]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), hblock (r + 1) (by omega),
          comp_apply, adjoint_inner_left, hw₁e₀, inner_smul_left, inner_smul_right, he₀_inner]
        norm_num
    have hre0 : RCLike.re ⟪shiftDiagBlock w m 1 e₀, e₀⟫_𝕜 = 0 := by
      rw [hdiag, zero_apply, inner_zero_left, map_zero]
    have hre_sum : RCLike.re ⟪shiftDiagBlock w m 1 e₀, e₀⟫_𝕜 =
        ∑ r ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ (m - r) * (m.choose r : ℝ)) * (if r = 0 then (1 : ℝ) else 4) := by
      rw [shiftDiagBlock_def, sum_apply, sum_inner, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_apply, inner_smul_left, show (((-1 : ℤ) ^ (m - r) * (m.choose r : ℤ) : ℤ) : 𝕜) =
        ((((-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) : ℝ)) : 𝕜) from by push_cast; rfl,
        RCLike.conj_ofReal, RCLike.re_ofReal_mul, hre_block r]
    have hconst4 : ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - r) * (m.choose r : ℝ)) * 4 = 0 := by
      have h4 : Δ_[1]^[m] (fun _ : ℕ ↦ (4 : ℝ)) 0 = 0 := by
        rw [fwdDiff_iter_const_eq_zero hm (4 : ℝ), Pi.zero_apply]
      rw [fwdDiff_iter_eq_sum_shift] at h4
      simpa [zsmul_eq_mul, mul_comm (4 : ℝ)] using h4
    rw [Finset.sum_range_succ'] at hre_sum hconst4
    have htail : ∑ r ∈ Finset.range m,
        ((-1 : ℝ) ^ (m - (r + 1)) * (m.choose (r + 1) : ℝ)) *
          (if r + 1 = 0 then (1 : ℝ) else 4) =
        ∑ r ∈ Finset.range m, ((-1 : ℝ) ^ (m - (r + 1)) * (m.choose (r + 1) : ℝ)) * 4 :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r)]
    rw [htail] at hre_sum
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hconst4
    simp only [↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hre_sum
    exact absurd (by linarith : (-3 : ℝ) * (-1 : ℝ) ^ m = 0)
      (mul_ne_zero (by norm_num) (pow_ne_zero m (by norm_num)))

end DenseRangeCounterexample

/-! ### Buchała's polynomial realization theorem and witness -/

section PolynomialRealization

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private noncomputable def polyPartialProd (p : ℕ → H →L[𝕜] H) : ℕ → H →L[𝕜] H
  | 0 => 1
  | n + 1 =>
    ((Ring.inverse (polyPartialProd p n))† ∘L p (n + 1) ∘L
      Ring.inverse (polyPartialProd p n)).posSqrt ∘L polyPartialProd p n

private noncomputable def polyWeight (p : ℕ → H →L[𝕜] H) (n : ℕ) : H →L[𝕜] H :=
  ((Ring.inverse (polyPartialProd p n))† ∘L p (n + 1) ∘L
    Ring.inverse (polyPartialProd p n)).posSqrt

private lemma polyPartialProd_zero (p : ℕ → H →L[𝕜] H) : polyPartialProd p 0 = 1 := rfl

private lemma polyPartialProd_succ (p : ℕ → H →L[𝕜] H) (n : ℕ) :
    polyPartialProd p (n + 1) = polyWeight p n ∘L polyPartialProd p n := rfl

private lemma partialWeightProd_polyWeight (p : ℕ → H →L[𝕜] H) (n : ℕ) :
    partialWeightProd (polyWeight p) n = polyPartialProd p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialWeightProd_succ, ih, polyPartialProd_succ]

/-- **Buchała's polynomial realization theorem**: any operator polynomial `p : ℕ → H →L[𝕜] H`
annihilated by `Δ_[1]^[m]` (`m ≥ 1`) with `p 0 = 1`, `∀ n, IsStrictlyPositive (p n)`, and
quadratic step bound `re ⟪p (n + 1) h, h⟫ ≤ C * re ⟪p n h, h⟫` (`C ≥ 0`) is realized as
`(partialWeightProd w n)† ∘L partialWeightProd w n = p n` by a strictly positive weight sequence
`w` with `‖w n‖ ≤ √C` whose unilateral weighted shift is `m`-isometric. Moreover, when `m ≥ 2`,
`p k = 1` for `k < m - 1`, and `p (m - 1) = B ∘L B` with `0 ≤ B`, we get `w k = 1` for
`k < m - 2` and `w (m - 2) = B`. -/
theorem exists_weightedShift_of_polynomial {m : ℕ} (hm : 1 ≤ m) {p : ℕ → H →L[𝕜] H}
    (hp_diff : Δ_[1]^[m] p = 0) (hp0 : p 0 = 1) (hp_pos : ∀ n, IsStrictlyPositive (p n))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hp_bdd : ∀ n h, RCLike.re ⟪p (n + 1) h, h⟫_𝕜 ≤ C * RCLike.re ⟪p n h, h⟫_𝕜) :
    ∃ (w : ℕ → H →L[𝕜] H) (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      (∀ n, IsStrictlyPositive (w n)) ∧
      (∀ n, ‖w n‖ ≤ Real.sqrt C) ∧
      (∀ n, (partialWeightProd w n)† ∘L partialWeightProd w n = p n) ∧
      (weightedShift w hw).IsMIsometric m ∧
      (2 ≤ m → (∀ k < m - 1, p k = 1) → ∀ {B : H →L[𝕜] H}, 0 ≤ B → p (m - 1) = B ∘L B →
        (∀ k < m - 2, w k = 1) ∧ w (m - 2) = B) := by
  let P : ℕ → H →L[𝕜] H := polyPartialProd p
  let w : ℕ → H →L[𝕜] H := polyWeight p
  let X : ℕ → H →L[𝕜] H := fun n ↦ (Ring.inverse (P n))† ∘L p (n + 1) ∘L Ring.inverse (P n)
  have hX_nonneg : ∀ n : ℕ, 0 ≤ X n := fun n ↦
    nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp (hp_pos (n + 1)).nonneg).adjoint_conj (Ring.inverse (P n)))
  have hX_strict_of_unit : ∀ n : ℕ, IsUnit (P n) → IsStrictlyPositive (X n) := fun n hPn ↦ by
    have hPinv_unit : IsUnit (Ring.inverse (P n)) :=
      ⟨⟨Ring.inverse (P n), P n, Ring.inverse_mul_cancel _ hPn, Ring.mul_inverse_cancel _ hPn⟩,
        rfl⟩
    have hX_unit : IsUnit (X n) := by
      change IsUnit ((Ring.inverse (P n))† * (p (n + 1) * Ring.inverse (P n)))
      exact hPinv_unit.star.mul ((hp_pos (n + 1)).isUnit.mul hPinv_unit)
    exact IsStrictlyPositive.iff_of_unital.mpr ⟨hX_nonneg n, hX_unit⟩
  have hP_state : ∀ n : ℕ, IsUnit (P n) ∧ (P n)† ∘L P n = p n := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨isUnit_one, ?_⟩
      change (1 : H →L[𝕜] H)† ∘L 1 = p 0
      rw [adjoint_one, ← mul_def, one_mul, hp0]
    | succ n ih =>
      obtain ⟨hPn_unit, _⟩ := ih
      have hPinv_mul : Ring.inverse (P n) ∘L P n = 1 := Ring.inverse_mul_cancel (P n) hPn_unit
      have hw_strict : IsStrictlyPositive (w n) := (hX_strict_of_unit n hPn_unit).posSqrt
      refine ⟨hw_strict.isUnit.mul hPn_unit, ?_⟩
      calc (P (n + 1))† ∘L P (n + 1)
          = (P n)† ∘L ((w n)† ∘L w n) ∘L P n := by
            change (w n ∘L P n)† ∘L (w n ∘L P n) = _
            rw [adjoint_comp]; simp only [comp_assoc]
        _ = (P n)† ∘L X n ∘L P n := by
            rw [show w n = (X n).posSqrt from rfl, adjoint_posSqrt,
              posSqrt_comp_posSqrt (hX_nonneg n)]
        _ = ((P n)† ∘L (Ring.inverse (P n))†) ∘L p (n + 1) ∘L (Ring.inverse (P n) ∘L P n) := by
            simp only [X, comp_assoc]
        _ = (Ring.inverse (P n) ∘L P n)† ∘L p (n + 1) ∘L (Ring.inverse (P n) ∘L P n) := by
            rw [← adjoint_comp]
        _ = p (n + 1) := by rw [hPinv_mul, adjoint_one, one_def, id_comp, comp_id]
  have hw_strict : ∀ n : ℕ, IsStrictlyPositive (w n) := fun n ↦
    (hX_strict_of_unit n (hP_state n).1).posSqrt
  have hw_norm : ∀ n : ℕ, ‖w n‖ ≤ Real.sqrt C := fun n ↦ by
    refine (w n).opNorm_le_bound (Real.sqrt_nonneg C) fun x ↦ ?_
    let h : H := Ring.inverse (P n) x
    have hPh : P n h = x := by
      change (P n ∘L Ring.inverse (P n)) x = x
      rw [← mul_def, Ring.mul_inverse_cancel (P n) (hP_state n).1, one_apply_eq_self]
    have hsq_le : ‖w n x‖ ^ 2 ≤ (Real.sqrt C * ‖x‖) ^ 2 :=
      calc ‖w n x‖ ^ 2 = RCLike.re ⟪X n x, x⟫_𝕜 := norm_posSqrt_apply_sq (hX_nonneg n) x
        _ = RCLike.re ⟪p (n + 1) h, h⟫_𝕜 := by
            simp only [X, comp_apply, h, adjoint_inner_left]
        _ ≤ C * RCLike.re ⟪p n h, h⟫_𝕜 := hp_bdd n h
        _ = C * ‖P n h‖ ^ 2 := by
            rw [← (hP_state n).2, comp_apply, adjoint_inner_left,
              InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
        _ = (Real.sqrt C * ‖x‖) ^ 2 := by rw [hPh, mul_pow, Real.sq_sqrt hC0]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))).mp hsq_le
  have hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖) :=
    ⟨Real.sqrt C, by rintro _ ⟨n, rfl⟩; exact hw_norm n⟩
  have hpart_eq : ∀ n : ℕ, (partialWeightProd w n)† ∘L partialWeightProd w n = p n := fun n ↦ by
    rw [partialWeightProd_polyWeight]
    exact (hP_state n).2
  have hmisom : (weightedShift w hw).IsMIsometric m := by
    have hdense : ∀ j : ℕ, DenseRange (w j) := fun j ↦
      ((ContinuousLinearMap.isUnit_iff_bijective.mp (hw_strict j).isUnit).2).denseRange
    refine (isMIsometric_weightedShift_iff_denseRange hm hdense).mpr ?_
    have hfun : (fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k) = p := funext hpart_eq
    rw [hfun, hp_diff]
  refine ⟨w, hw, hw_strict, hw_norm, hpart_eq, hmisom, fun hm2 hp_lt {B} hB0 hpm ↦ ?_⟩
  have hX_one : ∀ k : ℕ, P k = 1 → p (k + 1) = 1 → w k = 1 := fun k hk hpk1 ↦ by
    have hXk : X k = 1 := by
      simp only [X, hk, hpk1, Ring.inverse_one, adjoint_one, ← mul_def, mul_one]
    change (X k).posSqrt = 1
    rw [hXk, posSqrt_one]
  have hP_lt : ∀ k : ℕ, k ≤ m - 2 → P k = 1 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_prev : P k = 1 := ih (by omega)
      change w k ∘L P k = 1
      rw [hX_one k hk_prev (hp_lt (k + 1) (by omega)), hk_prev, ← mul_def, one_mul]
  have hw_lt : ∀ k < m - 2, w k = 1 := fun k hk ↦
    hX_one k (hP_lt k (by omega)) (hp_lt (k + 1) (by omega))
  have hXm2 : X (m - 2) = B ∘L B := by
    have hm_sub : m - 2 + 1 = m - 1 := by omega
    simp only [X, hP_lt (m - 2) le_rfl, Ring.inverse_one, adjoint_one, ← mul_def, one_mul,
      mul_one, hm_sub, hpm]
  have hw_last : w (m - 2) = B := by
    have hBB_pos : 0 ≤ B ∘L B := hpm ▸ (hp_pos (m - 1)).nonneg
    change (X (m - 2)).posSqrt = B
    rw [hXm2]
    exact ((eq_posSqrt_iff hBB_pos).mpr ⟨hB0, rfl⟩).symm
  exact ⟨hw_lt, hw_last⟩

/-- **Canonical Buchała polynomial shift**: for `m ≥ 2` and `B : H →L[𝕜] H` with `1 ≤ B`, the
operator polynomial `p n = 1 + (n.choose (m - 1)) • (B ∘L B - 1)` is realized by a strictly
positive weight sequence `w` with `‖w n‖ ≤ max ‖B‖ (Real.sqrt m)`, `w k = 1` for `k < m - 2`,
`w (m - 2) = B`, and `m`-isometric shift `weightedShift w hw`; moreover, whenever `B ∘L B ≠ 1`,
`weightedShift w hw` is strictly `m`-isometric. -/
theorem exists_strictMIsometric_polynomial_shift {m : ℕ} (hm : 2 ≤ m) {B : H →L[𝕜] H}
    (hB : 1 ≤ B) :
    ∃ (w : ℕ → H →L[𝕜] H) (hw : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)),
      (∀ n, IsStrictlyPositive (w n)) ∧
      (∀ n, ‖w n‖ ≤ max ‖B‖ (Real.sqrt m)) ∧
      (∀ n, (partialWeightProd w n)† ∘L partialWeightProd w n =
        1 + ((n.choose (m - 1) : ℝ) : 𝕜) • (B ∘L B - 1)) ∧
      (∀ k < m - 2, w k = 1) ∧
      w (m - 2) = B ∧
      (weightedShift w hw).IsMIsometric m ∧
      (B ∘L B ≠ 1 → (weightedShift w hw).IsStrictMIsometric m) := by
  let p : ℕ → H →L[𝕜] H := fun n ↦ 1 + ((n.choose (m - 1) : ℝ) : 𝕜) • (B ∘L B - 1)
  have hB0 : 0 ≤ B := (nonneg_iff_isPositive.mpr isPositive_one).trans hB
  have hB_sub_pos : 0 ≤ B - 1 := sub_nonneg.mpr hB
  have hB_sub_adj : (B - 1)† = B - 1 := (nonneg_iff_isPositive.mp hB_sub_pos).isSelfAdjoint
  have hBB_sub_eq : B ∘L B - 1 = (B - 1)† ∘L (B - 1) + ((B - 1) + (B - 1)) := by
    rw [hB_sub_adj]
    ext x
    simp only [sub_apply, comp_apply, add_apply, one_apply_eq_self, map_sub]
    abel
  have hBB_sub_nonneg : 0 ≤ B ∘L B - 1 := by
    rw [hBB_sub_eq]
    exact add_nonneg (nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self (B - 1)))
      (add_nonneg hB_sub_pos hB_sub_pos)
  have hp0 : p 0 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m - 1 = k + 1 := ⟨m - 2, by omega⟩
    simp [p, hk]
  have hp_pos : ∀ n : ℕ, IsStrictlyPositive (p n) := fun n ↦ by
    refine isStrictlyPositive_of_one_le ?_
    have hterm : 0 ≤ ((n.choose (m - 1) : ℝ) : 𝕜) • (B ∘L B - 1) := by
      rw [RCLike.ofReal_natCast, Nat.cast_smul_eq_nsmul]
      exact nsmul_nonneg hBB_sub_nonneg _
    exact le_add_of_nonneg_right hterm
  let ψ : ℝ →+ (H →L[𝕜] H) :=
    { toFun := fun r ↦ (r : 𝕜) • (B ∘L B - 1)
      map_zero' := by simp
      map_add' := fun r s ↦ by simp [add_smul] }
  have hchoose_diff : Δ_[1]^[m - 1] (fun n : ℕ ↦ (n.choose (m - 1) : ℝ)) = fun _ ↦ 1 := by
    simpa using fwdDiff_iter_choose (R := ℝ) 0 (m - 1)
  have hp_diff : Δ_[1]^[m] p = 0 := by
    have hp_eq : p = (fun _ ↦ (1 : H →L[𝕜] H)) + fun n ↦ ψ (n.choose (m - 1) : ℝ) := rfl
    rw [hp_eq, fwdDiff_iter_add, fwdDiff_iter_const_eq_zero (by omega : 1 ≤ m) (1 : H →L[𝕜] H),
      zero_add]
    ext n x
    have hm_split : m = 1 + (m - 1) := by omega
    rw [fwdDiff_iter_addMonoidHom ψ (fun n : ℕ ↦ (n.choose (m - 1) : ℝ)) m n]
    nth_rw 1 [hm_split]
    rw [Function.iterate_add_apply, Function.iterate_one, fwdDiff, hchoose_diff]
    simp
  let C : ℝ := max (‖B‖ ^ 2) (m : ℝ)
  have hC0 : 0 ≤ C := le_max_of_le_left (sq_nonneg ‖B‖)
  have hC_sqrt : Real.sqrt C = max ‖B‖ (Real.sqrt m) := by
    rw [Monotone.map_max (f := Real.sqrt) (fun _ _ h ↦ Real.sqrt_le_sqrt h),
      Real.sqrt_sq (norm_nonneg B)]
  have hp_bdd : ∀ n h, RCLike.re ⟪p (n + 1) h, h⟫_𝕜 ≤ C * RCLike.re ⟪p n h, h⟫_𝕜 := fun n h ↦ by
    have hre_sub : 0 ≤ RCLike.re ⟪(B ∘L B - 1) h, h⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hBB_sub_nonneg).re_inner_nonneg_left h
    have hre_p (k : ℕ) : RCLike.re ⟪p k h, h⟫_𝕜 =
        ‖h‖ ^ 2 + (k.choose (m - 1) : ℝ) * RCLike.re ⟪(B ∘L B - 1) h, h⟫_𝕜 := by
      simp only [p, add_apply, one_apply_eq_self, smul_apply, inner_add_left,
        inner_smul_left, map_add, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) h]
    rw [hre_p (n + 1), hre_p n]
    have hm_le_C : (m : ℝ) ≤ C := le_max_right _ _
    have h1_le_m : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    rcases lt_trichotomy n (m - 2) with hlt | heq | hgt
    · simp only [Nat.choose_eq_zero_of_lt (by omega : n < m - 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < m - 1), Nat.cast_zero, zero_mul, add_zero]
      nlinarith [sq_nonneg ‖h‖]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < m - 1),
        show n + 1 = m - 1 from by omega, Nat.choose_self]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
      have hquad : ‖h‖ ^ 2 + RCLike.re ⟪(B ∘L B - 1) h, h⟫_𝕜 = ‖B h‖ ^ 2 := by
        have hid : h + (B ∘L B - 1) h = B (B h) := by
          simp only [sub_apply, comp_apply, one_apply_eq_self]; abel
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), ← map_add, ← inner_add_left, hid]
        nth_rw 1 [← (nonneg_iff_isPositive.mp hB0).isSelfAdjoint.adjoint_eq]
        rw [adjoint_inner_left, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
      rw [hquad]
      calc ‖B h‖ ^ 2 ≤ (‖B‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm h) 2
        _ = ‖B‖ ^ 2 * ‖h‖ ^ 2 := mul_pow ‖B‖ ‖h‖ 2
        _ ≤ C * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖)
    · have hchoose_le : ((n + 1).choose (m - 1) : ℝ) ≤ (m : ℝ) * (n.choose (m - 1) : ℝ) := by
        exact_mod_cast choose_succ_le_mul (by omega : 1 ≤ m) (by omega : m - 1 ≤ n)
      calc ‖h‖ ^ 2 + ((n + 1).choose (m - 1) : ℝ) * RCLike.re ⟪(B ∘L B - 1) h, h⟫_𝕜
          ≤ (m : ℝ) * (‖h‖ ^ 2 + (n.choose (m - 1) : ℝ) * RCLike.re ⟪(B ∘L B - 1) h, h⟫_𝕜) := by
            nlinarith [sq_nonneg ‖h‖]
        _ ≤ C * (‖h‖ ^ 2 + (n.choose (m - 1) : ℝ) * RCLike.re ⟪(B ∘L B - 1) h, h⟫_𝕜) :=
            mul_le_mul_of_nonneg_right hm_le_C
              (add_nonneg (sq_nonneg ‖h‖) (mul_nonneg (Nat.cast_nonneg _) hre_sub))
  obtain ⟨w, hw, hw_pos, hw_norm, hpart, hmisom, hspec⟩ :=
    exists_weightedShift_of_polynomial (by omega : 1 ≤ m) hp_diff hp0 hp_pos hC0 hp_bdd
  have hp_lt : ∀ k < m - 1, p k = 1 := fun k hk ↦ by simp [p, Nat.choose_eq_zero_of_lt hk]
  have hpm : p (m - 1) = B ∘L B := by
    simp only [p, Nat.choose_self, Nat.cast_one, RCLike.ofReal_one, one_smul]; abel
  obtain ⟨hw_lt, hw_last⟩ := hspec hm hp_lt hB0 hpm
  refine ⟨w, hw, hw_pos, fun n ↦ (hw_norm n).trans_eq hC_sqrt, hpart, hw_lt, hw_last, hmisom, ?_⟩
  intro hBBne
  refine isStrictMIsometric_iff.mpr ⟨hmisom, fun hbeta ↦ hBBne ?_⟩
  have hdiag0 : shiftDiagBlock w (m - 1) 0 = 0 := by
    ext x
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ H) 2 ↦ f 0)
      (congrArg (fun A ↦ A (lp.single 2 0 x)) hbeta)
    rw [betaOp_weightedShift_apply, lp.single_apply_self] at h0
    simpa using h0
  have hdiff0 : Δ_[1]^[m - 1] p 0 = 0 := by
    rw [show p = fun k ↦ (partialWeightProd w k)† ∘L partialWeightProd w k from (funext hpart).symm,
      ← conj_partialWeightProd_shiftDiagBlock, hdiag0, zero_comp, comp_zero]
  have hdiff_eval : Δ_[1]^[m - 1] p 0 = B ∘L B - 1 := by
    have hp_eq : p = (fun _ ↦ (1 : H →L[𝕜] H)) + fun n ↦ ψ (n.choose (m - 1) : ℝ) := rfl
    rw [hp_eq, fwdDiff_iter_add, Pi.add_apply,
      fwdDiff_iter_const_eq_zero (by omega : 1 ≤ m - 1) (1 : H →L[𝕜] H), Pi.zero_apply, zero_add,
      fwdDiff_iter_addMonoidHom ψ (fun n : ℕ ↦ (n.choose (m - 1) : ℝ)) (m - 1) 0,
      fwdDiff_iter_choose_zero (m - 1) (m - 1)]
    simp [ψ]
  exact sub_eq_zero.mp (hdiff_eval ▸ hdiff0)

end PolynomialRealization

end OperatorDilation
