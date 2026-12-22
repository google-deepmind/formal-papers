module

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-!
# Gabor Analysis: Bilateral Shift Invertibility and Exponentially Decaying Matrix Lower Bounds

Invertibility of $I - q S$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ for $|q| < 1$, Schur $\ell^2$-bounds
on $\mathbb{Z}$, uniform $\ell^2$-coercivity for exponentially decaying diagonally dominant matrices
(and rectangular row selection), a tridiagonal positive witness, and a bounded $4$-ary tree
sharpness counterexample.

## Main declarations

- Bilateral shift (`Gabor`): `bilateralShiftLp`, `bilateralShiftLp_def`,
  `bilateralShiftLp_apply`, `bilateralShiftLp_symm_apply`, `bilateralShiftOp`,
  `bilateralShiftOp_def`, `bilateralShiftOp_apply`, `norm_bilateralShiftOp_le`,
  `isUnit_bilateralShiftOp`, `exists_bilateralShiftOp_eq`, `exists_shift_sub_eq_of_summable_sq`.
- Matrices & diagonal dominance (`Gabor`): `matrixAction`, `matrixAction_def`,
  `matrixAction_apply`, `summable_matrixAction_sq_of_schur`, `summable_norm_row_of_expDecay`,
  `summable_norm_col_of_expDecay`, `summable_matrixAction_sq_of_expDecay`, `schurMatrixCLM`,
  `schurMatrixCLM_def`, `schurMatrixCLM_apply`, `norm_schurMatrixCLM_apply_le`,
  `norm_schurMatrixCLM_le`, `exists_lower_bound_of_expDecay_diagDominant`,
  `exists_norm_le_of_expDecay_diagDominant`,
  `exists_lower_bound_of_rowSelection_expDecay_diagDominant`.
- Witnesses (`Gabor`): `tridiagMatrix`, `tridiagMatrix_def`, `tridiagMatrix_apply`,
  `exists_lower_bound_tridiagMatrix`, `fourAryTreeMatrix`, `fourAryTreeMatrix_def`,
  `fourAryTreeMatrix_apply`, `not_uniform_lower_bound_without_expDecay`.

## References

* Yurii Belov, Aleksei Kulikov, *Gabor frames for functions supported on a semi-axis*,
  arXiv:2505.14207 (2025) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Gabor

/-! ### Integer series and Cauchy–Schwarz helpers -/

private lemma shiftMemℓp {v : ℤ → ℂ} (hv : Memℓp v 2) (a : ℤ) :
    Memℓp (fun k : ℤ ↦ v (k + a)) 2 := by
  rw [memℓp_gen_iff (by norm_num)] at hv ⊢; exact (Equiv.addRight a).summable_iff.mpr hv

private lemma summable_comp_natAbs {g : ℕ → ℝ} (hg : Summable (fun n : ℕ ↦ g (n + 1))) :
    Summable (fun k : ℤ ↦ g k.natAbs) ∧
      (∑' k : ℤ, g k.natAbs = g 0 + 2 * ∑' n : ℕ, g (n + 1)) := by
  have h1 : ∀ n : ℕ, ((n : ℤ) + 1).natAbs = n + 1 := fun n ↦ by
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  have h2 : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n ↦ by rw [Int.natAbs_neg, h1]
  have hs1 : Summable (fun n : ℕ ↦ g ((n : ℤ) + 1).natAbs) := by simpa only [h1] using hg
  have hs2 : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1)).natAbs) := by simpa only [h2] using hg
  refine ⟨Summable.of_add_one_of_neg_add_one hs1 hs2, ?_⟩
  rw [tsum_of_add_one_of_neg_add_one hs1 hs2]; simp_rw [h1, h2, Int.natAbs_zero]; ring

private lemma summable_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ ↦ r ^ k.natAbs) ∧ (∑' k : ℤ, r ^ k.natAbs = (1 + r) / (1 - r)) := by
  have hgeom : Summable (fun n : ℕ ↦ r ^ (n + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr0 hr1).mul_left r
  obtain ⟨hs, heq⟩ := summable_comp_natAbs hgeom
  refine ⟨hs, heq.trans ?_⟩
  simp_rw [pow_zero, pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [h1r]; ring

private lemma summable_pow_natAbs_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n₀ : ℕ) :
    Summable (fun k : ℤ ↦ if n₀ < k.natAbs then r ^ k.natAbs else 0) ∧
      (∑' k : ℤ, if n₀ < k.natAbs then r ^ k.natAbs else 0) = 2 * r ^ (n₀ + 1) / (1 - r) := by
  let g : ℕ → ℝ := fun k ↦ if n₀ < k then r ^ k else 0
  have hg_sum : Summable (fun n : ℕ ↦ g (n + 1)) := Summable.of_nonneg_of_le
    (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
    (fun n ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact pow_nonneg hr0 _])
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective)
  obtain ⟨hs, heq⟩ := summable_comp_natAbs hg_sum
  refine ⟨hs, heq.trans ?_⟩
  rw [show g 0 = 0 by simp [g], zero_add, ← hg_sum.sum_add_tsum_nat_add n₀,
    Finset.sum_eq_zero (fun n hn ↦ by
      dsimp [g]; rw [Finset.mem_range] at hn; exact ite_eq_right (by omega)), zero_add]
  have hshift : (fun k : ℕ ↦ g (k + n₀ + 1)) = fun k : ℕ ↦ r ^ (n₀ + 1) * r ^ k := funext fun k ↦ by
    dsimp [g]; rw [ite_eq_left (by omega), show k + n₀ + 1 = n₀ + 1 + k by omega, pow_add]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]; ring

private lemma norm_sq_tsum_le_weighted {ι : Type*} (a c : ι → ℂ)
    (hsa : Summable (fun i ↦ ‖a i‖)) (hsc : Summable (fun i ↦ ‖a i‖ * ‖c i‖ ^ 2)) :
    Summable (fun i ↦ a i * c i) ∧
      ‖∑' i, a i * c i‖ ^ 2 ≤ (∑' i, ‖a i‖) * (∑' i, ‖a i‖ * ‖c i‖ ^ 2) := by
  have hsum_norm : Summable (fun i ↦ ‖a i‖ * ‖c i‖) := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i ↦ by
      nlinarith [sq_nonneg (1 - ‖c i‖), norm_nonneg (a i)]) ((hsa.add hsc).mul_left (1 / 2))
  have hsum_ac : Summable (fun i ↦ ‖a i * c i‖) := by simpa only [norm_mul] using hsum_norm
  refine ⟨hsum_ac.of_norm, (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_ac) 2).trans
    (le_of_tendsto (hsum_norm.hasSum.pow 2) (.of_forall fun s ↦ ?_))⟩
  calc (∑ i ∈ s, ‖a i‖ * ‖c i‖) ^ 2
      = (∑ i ∈ s, Real.sqrt ‖a i‖ * (Real.sqrt ‖a i‖ * ‖c i‖)) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    _ ≤ (∑ i ∈ s, Real.sqrt ‖a i‖ ^ 2) * (∑ i ∈ s, (Real.sqrt ‖a i‖ * ‖c i‖) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (∑ i ∈ s, ‖a i‖) * (∑ i ∈ s, ‖a i‖ * ‖c i‖ ^ 2) := by
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by
          simp [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    _ ≤ (∑' i, ‖a i‖) * (∑' i, ‖a i‖ * ‖c i‖ ^ 2) := mul_le_mul
        (hsa.sum_le_tsum s fun _ _ ↦ norm_nonneg _) (hsc.sum_le_tsum s fun _ _ ↦
          mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (tsum_nonneg fun _ ↦ norm_nonneg _)

/-! ### Bilateral shift and invertibility of `I - q S` on `ℓ²(ℤ, ℂ)` -/

/-- The unitary bilateral left shift `S : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)` acting by
`(bilateralShiftLp v : ℤ → ℂ) k = v (k + 1)`. -/
def bilateralShiftLp : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun v := ⟨fun k ↦ v (k + 1), shiftMemℓp (lp.memℓp v) 1⟩
  invFun v := ⟨fun k ↦ v (k - 1), show Memℓp (fun k ↦ v (k - 1)) 2 by
    simpa only [← sub_eq_add_neg] using shiftMemℓp (lp.memℓp v) (-1)⟩
  left_inv v := lp.ext (funext fun k ↦ by simp only [lp.coe_mk, sub_add_cancel])
  right_inv v := lp.ext (funext fun k ↦ by simp only [lp.coe_mk, add_sub_cancel_right])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1; exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k ↦ ‖v k‖ ^ (2 : ℝ≥0∞).toReal)

theorem bilateralShiftLp_def (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    (bilateralShiftLp v : ℤ → ℂ) = fun k ↦ v (k + 1) := by rfl

@[simp, grind =] theorem bilateralShiftLp_apply (v : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    (bilateralShiftLp v : ℤ → ℂ) k = v (k + 1) := by rfl

@[simp, grind =] theorem bilateralShiftLp_symm_apply (v : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    (bilateralShiftLp.symm v : ℤ → ℂ) k = v (k - 1) := by rfl

/-- The perturbed shift operator `I - q • S` on `ℓ²(ℤ, ℂ)`. -/
def bilateralShiftOp (q : ℂ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  ContinuousLinearMap.id ℂ _ - q • bilateralShiftLp.toLinearIsometry.toContinuousLinearMap

theorem bilateralShiftOp_def (q : ℂ) : bilateralShiftOp q =
    ContinuousLinearMap.id ℂ _ - q • bilateralShiftLp.toLinearIsometry.toContinuousLinearMap :=
  by rfl

@[simp, grind =] theorem bilateralShiftOp_apply (q : ℂ) (v : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    (bilateralShiftOp q v : ℤ → ℂ) k = v k - q * v (k + 1) := by
  rw [bilateralShiftOp_def]; change (⇑(v - q • bilateralShiftLp v)) k = v k - q * v (k + 1)
  rw [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    bilateralShiftLp_apply]

/-- Upper operator norm bound `‖(I - q S) v‖ ≤ (1 + ‖q‖) * ‖v‖` on `ℓ²(ℤ, ℂ)`. -/
theorem norm_bilateralShiftOp_le (q : ℂ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖bilateralShiftOp q v‖ ≤ (1 + ‖q‖) * ‖v‖ := by
  rw [bilateralShiftOp_def]; change ‖v - q • bilateralShiftLp v‖ ≤ (1 + ‖q‖) * ‖v‖
  calc ‖v - q • bilateralShiftLp v‖ ≤ ‖v‖ + ‖q • bilateralShiftLp v‖ := norm_sub_le _ _
    _ = (1 + ‖q‖) * ‖v‖ := by rw [norm_smul, bilateralShiftLp.norm_map]; ring

/-- For `‖q‖ < 1`, the perturbed shift operator `bilateralShiftOp q = I - q • S` is invertible
in the Banach algebra of bounded operators on `ℓ²(ℤ, ℂ)`. -/
theorem isUnit_bilateralShiftOp {q : ℂ} (hq : ‖q‖ < 1) : IsUnit (bilateralShiftOp q) := by
  have hS : ‖bilateralShiftLp.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [bilateralShiftLp.norm_map]
  have hnorm : ‖q • bilateralShiftLp.toLinearIsometry.toContinuousLinearMap‖ < 1 := by
    rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) hS).trans_lt hq
  simpa only [bilateralShiftOp_def, ContinuousLinearMap.one_def] using
    isUnit_one_sub_of_norm_lt_one hnorm

/-- Surjectivity and lower norm bound for `bilateralShiftOp q` when `‖q‖ < 1`: every `v ∈ ℓ²`
admits a preimage `w ∈ ℓ²` satisfying `bilateralShiftOp q w = v` and `‖v‖ ≤ (1 + ‖q‖) * ‖w‖`. -/
theorem exists_bilateralShiftOp_eq {q : ℂ} (hq : ‖q‖ < 1) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∃ w : lp (fun _ : ℤ ↦ ℂ) 2, bilateralShiftOp q w = v ∧ ‖v‖ ≤ (1 + ‖q‖) * ‖w‖ := by
  obtain ⟨u, hu⟩ := isUnit_bilateralShiftOp hq
  let uinv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := ↑u⁻¹
  have heq : bilateralShiftOp q (uinv v) = v := by
    have happ := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T v) u.mul_inv
    rwa [hu, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at happ
  exact ⟨uinv v, heq, by simpa only [heq] using norm_bilateralShiftOp_le q (uinv v)⟩

/-- Sequence-level bridge for `bilateralShiftOp q`: if `‖q‖ < 1` and `v ∈ ℓ²(ℤ, ℂ)`, there exists
`w ∈ ℓ²(ℤ, ℂ)` solving `w k - q * w (k + 1) = v k` with
`∑' k, ‖v k‖ ^ 2 ≤ (1 + ‖q‖) ^ 2 * ∑' k, ‖w k‖ ^ 2`. -/
theorem exists_shift_sub_eq_of_summable_sq {q : ℂ} (hq : ‖q‖ < 1) {v : ℤ → ℂ}
    (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) :
    ∃ w : ℤ → ℂ, Summable (fun k : ℤ ↦ ‖w k‖ ^ 2) ∧ (∀ k : ℤ, w k - q * w (k + 1) = v k) ∧
      (∑' k : ℤ, ‖v k‖ ^ 2) ≤ (1 + ‖q‖) ^ 2 * (∑' k : ℤ, ‖w k‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  let vLp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨v, memℓp_gen (by simpa [h2] using hv)⟩
  obtain ⟨wLp, hw_eq, hw_norm⟩ := exists_bilateralShiftOp_eq hq vLp
  have hw_sum : Summable (fun k : ℤ ↦ ‖(wLp : ℤ → ℂ) k‖ ^ 2) := by
    simpa [h2] using (lp.memℓp wLp).summable (by norm_num)
  refine ⟨wLp, hw_sum, fun k ↦ ?_, ?_⟩
  · simpa [vLp] using congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (x : ℤ → ℂ) k) hw_eq
  · rw [← show ‖vLp‖ ^ 2 = ∑' k : ℤ, ‖v k‖ ^ 2 by
        simpa [h2, vLp] using lp.norm_rpow_eq_tsum (by rw [h2]; positivity) vLp,
      ← show ‖wLp‖ ^ 2 = ∑' k : ℤ, ‖(wLp : ℤ → ℂ) k‖ ^ 2 by
        simpa [h2] using lp.norm_rpow_eq_tsum (by rw [h2]; positivity) wLp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw_norm 2

/-! ### Infinite matrix action, Schur test, and exponential-decay diagonal dominance -/

/-- Action of a doubly infinite complex matrix `d : ℤ → ℤ → ℂ` on a sequence `v : ℤ → ℂ`:
`(d v)_n = ∑' m : ℤ, d n m * v m`. -/
def matrixAction (d : ℤ → ℤ → ℂ) (v : ℤ → ℂ) (n : ℤ) : ℂ := ∑' m : ℤ, d n m * v m

theorem matrixAction_def (d : ℤ → ℤ → ℂ) (v : ℤ → ℂ) (n : ℤ) :
    matrixAction d v n = ∑' m : ℤ, d n m * v m := by rfl

@[simp, grind =] theorem matrixAction_apply (d : ℤ → ℤ → ℂ) (v : ℤ → ℂ) (n : ℤ) :
    matrixAction d v n = ∑' m : ℤ, d n m * v m := by rfl

/-- Schur's `ℓ²` boundedness test for doubly infinite matrices on `ℤ` with row `ℓ¹` bound `R₁`
and column `ℓ¹` bound `R₂`. -/
theorem summable_matrixAction_sq_of_schur {d : ℤ → ℤ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
    (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂)
    {v : ℤ → ℂ} (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun m : ℤ ↦ d n m * v m)) ∧
      Summable (fun n : ℤ ↦ ‖matrixAction d v n‖ ^ 2) ∧
      (∑' n : ℤ, ‖matrixAction d v n‖ ^ 2) ≤ R₁ * R₂ * ∑' m : ℤ, ‖v m‖ ^ 2 := by
  have hrow_res : ∀ n : ℤ, Summable (fun m : ℤ ↦ d n m * v m) ∧
      ‖matrixAction d v n‖ ^ 2 ≤ R₁ * ∑' m : ℤ, ‖d n m‖ * ‖v m‖ ^ 2 := fun n ↦ by
    obtain ⟨hs, hcs⟩ := norm_sq_tsum_le_weighted (d n) v (hrow n).1
      (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_right (((hrow n).1.le_tsum m fun _ _ ↦
          norm_nonneg _).trans (hrow n).2) (sq_nonneg _)) (hv.mul_left R₁))
    exact ⟨hs, hcs.trans (mul_le_mul_of_nonneg_right (hrow n).2
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))⟩
  have hcol_bd : ∀ m : ℤ, (∑' n : ℤ, ‖d n m‖ * ‖v m‖ ^ 2) ≤ R₂ * ‖v m‖ ^ 2 := fun m ↦ by
    rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hcol m).2 (sq_nonneg _)
  have hswap : Summable (fun mn : ℤ × ℤ ↦ ‖d mn.2 mn.1‖ * ‖v mn.1‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
      ⟨fun m ↦ (hcol m).1.mul_right (‖v m‖ ^ 2), Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) hcol_bd
        (hv.mul_left R₂)⟩
  have hprod : Summable (fun nm : ℤ × ℤ ↦ ‖d nm.1 nm.2‖ * ‖v nm.2‖ ^ 2) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mp hswap
  have houter_dom := ((summable_prod_of_nonneg (fun _ ↦
    mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hprod).2.mul_left R₁
  have houter := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (hrow_res n).2) houter_dom
  refine ⟨fun n ↦ (hrow_res n).1, houter, ?_⟩
  calc ∑' n : ℤ, ‖matrixAction d v n‖ ^ 2
      ≤ R₁ * ∑' n : ℤ, ∑' m : ℤ, ‖d n m‖ * ‖v m‖ ^ 2 :=
        (houter.tsum_le_tsum (fun n ↦ (hrow_res n).2) houter_dom).trans_eq tsum_mul_left
    _ = R₁ * ∑' m : ℤ, ∑' n : ℤ, ‖d n m‖ * ‖v m‖ ^ 2 := by
        congr 1; rw [← hprod.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq]; exact hswap.tsum_prod
    _ ≤ (R₁ * R₂) * ∑' m : ℤ, ‖v m‖ ^ 2 := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hR₁; rw [← tsum_mul_left]
        exact ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _)
          (sq_nonneg _))).mp hswap).2.tsum_le_tsum hcol_bd (hv.mul_left R₂)

/-- Row `ℓ¹` summability and uniform bound `C * ((1 + lam) / (1 - lam))` for an exponentially
decaying matrix `‖d n m‖ ≤ C * lam ^ (m - n).natAbs`. -/
theorem summable_norm_row_of_expDecay {C lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {d : ℤ → ℤ → ℂ} (hd : ∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs) (n : ℤ) :
    Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ C * ((1 + lam) / (1 - lam)) := by
  obtain ⟨hs, heq⟩ := summable_pow_natAbs hlam0 hlam1
  have hmaj : Summable (fun m : ℤ ↦ C * lam ^ (m - n).natAbs) :=
    ((Equiv.subRight n).summable_iff.mpr hs).mul_left C
  have hrow := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hd n) hmaj
  refine ⟨hrow, (hrow.tsum_le_tsum (hd n) hmaj).trans_eq ?_⟩
  rw [tsum_mul_left, show ∑' m : ℤ, lam ^ (m - n).natAbs = ∑' k : ℤ, lam ^ k.natAbs from
    (Equiv.subRight n).tsum_eq (fun k : ℤ ↦ lam ^ k.natAbs), heq]

/-- Column `ℓ¹` summability and uniform bound `C * ((1 + lam) / (1 - lam))` for an exponentially
decaying matrix `‖d n m‖ ≤ C * lam ^ (m - n).natAbs`. -/
theorem summable_norm_col_of_expDecay {C lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {d : ℤ → ℤ → ℂ} (hd : ∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs) (m : ℤ) :
    Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ C * ((1 + lam) / (1 - lam)) := by
  obtain ⟨hs, heq⟩ := summable_pow_natAbs hlam0 hlam1
  have hmaj : Summable (fun n : ℤ ↦ C * lam ^ (m - n).natAbs) :=
    ((Equiv.subLeft m).summable_iff.mpr hs).mul_left C
  have hcol := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hd n m) hmaj
  refine ⟨hcol, (hcol.tsum_le_tsum (fun n ↦ hd n m) hmaj).trans_eq ?_⟩
  rw [tsum_mul_left, show ∑' n : ℤ, lam ^ (m - n).natAbs = ∑' k : ℤ, lam ^ k.natAbs from
    (Equiv.subLeft m).tsum_eq (fun k : ℤ ↦ lam ^ k.natAbs), heq]

/-- Exponential off-diagonal decay `‖d n m‖ ≤ C * lam ^ (m - n).natAbs` yields boundedness of
`matrixAction d` on `ℓ²(ℤ, ℂ)` with bound `(C * ((1 + lam) / (1 - lam))) ^ 2`. -/
theorem summable_matrixAction_sq_of_expDecay {C lam : ℝ} (hC : 0 ≤ C) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) {d : ℤ → ℤ → ℂ} (hd : ∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs)
    {v : ℤ → ℂ} (hv : Summable (fun m : ℤ ↦ ‖v m‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun m : ℤ ↦ d n m * v m)) ∧
      Summable (fun n : ℤ ↦ ‖matrixAction d v n‖ ^ 2) ∧
      (∑' n : ℤ, ‖matrixAction d v n‖ ^ 2) ≤
        (C * ((1 + lam) / (1 - lam))) ^ 2 * (∑' m : ℤ, ‖v m‖ ^ 2) := by
  have hR : 0 ≤ C * ((1 + lam) / (1 - lam)) :=
    mul_nonneg hC (div_nonneg (by linarith) (sub_nonneg.mpr hlam1.le))
  simpa only [← sq] using summable_matrixAction_sq_of_schur hR
    (summable_norm_row_of_expDecay hlam0 hlam1 hd) (summable_norm_col_of_expDecay hlam0 hlam1 hd) hv

/-- Continuous linear operator on `ℓ²(ℤ, ℂ)` induced by a matrix `d : ℤ → ℤ → ℂ` satisfying
Schur row and column `ℓ¹` bounds `R₁, R₂ ≥ 0`. -/
def schurMatrixCLM (d : ℤ → ℤ → ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
    (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : ∀ v : lp (fun _ : ℤ ↦ ℂ) 2, Summable (fun m : ℤ ↦ ‖v m‖ ^ 2) := fun v ↦ by
    simpa [h2] using (lp.memℓp v).summable h2pos
  let toLp : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2 := fun v ↦ ⟨matrixAction d v,
    memℓp_gen (by simpa [h2] using (summable_matrixAction_sq_of_schur hR₁ hrow hcol (hsum v)).2.1)⟩
  LinearMap.mkContinuous
    { toFun := toLp
      map_add' := fun u v ↦ lp.ext (funext fun n ↦ by
        change matrixAction d (⇑(u + v)) n = matrixAction d (⇑u) n + matrixAction d (⇑v) n
        rw [FunLike.coe_add, matrixAction_apply, matrixAction_apply, matrixAction_apply]
        simp_rw [Pi.add_apply, mul_add]
        exact ((summable_matrixAction_sq_of_schur hR₁ hrow hcol (hsum u)).1 n).tsum_add
          ((summable_matrixAction_sq_of_schur hR₁ hrow hcol (hsum v)).1 n))
      map_smul' := fun c v ↦ lp.ext (funext fun n ↦ by
        change matrixAction d (⇑(c • v)) n = c * matrixAction d (⇑v) n
        rw [FunLike.coe_smul, matrixAction_apply, matrixAction_apply]
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (d n _) c _, ← smul_eq_mul c]
        exact ((summable_matrixAction_sq_of_schur hR₁ hrow hcol (hsum v)).1 n).tsum_const_smul c) }
    (Real.sqrt (R₁ * R₂)) fun v ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      change ‖toLp v‖ ^ 2 ≤ (Real.sqrt (R₁ * R₂) * ‖v‖) ^ 2
      rw [show ‖toLp v‖ ^ 2 = ∑' n : ℤ, ‖matrixAction d v n‖ ^ 2 by
          simpa [h2, toLp] using lp.norm_rpow_eq_tsum h2pos (toLp v), mul_pow,
        Real.sq_sqrt (mul_nonneg hR₁ hR₂), show ‖v‖ ^ 2 = ∑' m : ℤ, ‖v m‖ ^ 2 by
          simpa [h2] using lp.norm_rpow_eq_tsum h2pos v]
      exact (summable_matrixAction_sq_of_schur hR₁ hrow hcol (hsum v)).2.2

theorem schurMatrixCLM_def (d : ℤ → ℤ → ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
    (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    (schurMatrixCLM d hR₁ hR₂ hrow hcol v : ℤ → ℂ) = matrixAction d v := by rfl

@[simp, grind =] theorem schurMatrixCLM_apply (d : ℤ → ℤ → ℂ) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
    (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (schurMatrixCLM d hR₁ hR₂ hrow hcol v : ℤ → ℂ) n = matrixAction d v n := by rfl

/-- Operator norm bound `‖schurMatrixCLM ...‖ ≤ √(R₁ * R₂)`. -/
theorem norm_schurMatrixCLM_le (d : ℤ → ℤ → ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
    (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂) :
    ‖schurMatrixCLM d hR₁ hR₂ hrow hcol‖ ≤ Real.sqrt (R₁ * R₂) := by
  dsimp only [schurMatrixCLM]; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Pointwise norm bound `‖schurMatrixCLM ... v‖ ≤ √(R₁ * R₂) * ‖v‖`. -/
theorem norm_schurMatrixCLM_apply_le (d : ℤ → ℤ → ℂ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
    (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖schurMatrixCLM d hR₁ hR₂ hrow hcol v‖ ≤ Real.sqrt (R₁ * R₂) * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (norm_schurMatrixCLM_le d hR₁ hR₂ hrow hcol) v

/-! ### Exponentially decaying diagonally dominant matrices -/

private lemma exists_nat_and_kappa_expDecay {δ C lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ (n₀ : ℕ) (κ : ℝ), lam < κ ∧ κ < 1 ∧
      lam * (κ ^ n₀)⁻¹ + 2 * (C / δ) * ((lam / κ) ^ (n₀ + 1) / (1 - lam / κ)) < 1 := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have htend_n : Tendsto (fun n : ℕ ↦ lam + 2 * (C / δ) * (lam ^ (n + 1) / (1 - lam)))
      atTop (𝓝 lam) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).comp
      (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hpow.div_const (1 - lam)))
  obtain ⟨n₀, hn₀⟩ := (htend_n.eventually (Iio_mem_nhds hlam1)).exists
  let f : ℝ → ℝ := fun κ ↦
    lam * (κ ^ n₀)⁻¹ + 2 * (C / δ) * ((lam / κ) ^ (n₀ + 1) / (1 - lam / κ))
  have hf_cont : ContinuousAt f 1 := by fun_prop (disch := simp [h1lam.ne'])
  have hmem := Filter.inter_mem (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlam1))
      (hf_cont.continuousWithinAt.tendsto (Iio_mem_nhds (by simpa [f] using hn₀))))
  obtain ⟨κ, hκ1, hκlam, hκf⟩ := Filter.nonempty_of_mem hmem
  exact ⟨n₀, κ, hκlam, hκ1, hκf⟩

private lemma finite_norm_ge {v : ℤ → ℂ} (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2))
    {r : ℝ} (hr : 0 < r) : {k : ℤ | r ≤ ‖v k‖}.Finite :=
  (hv.tendsto_cofinite_zero.eventually (gt_mem_nhds (sq_pos_of_pos hr))).subset fun _ hk ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using pow_le_pow_left₀ hr.le hk 2

private lemma exists_max_decay_index {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {v : ℤ → ℂ}
    (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) (hv_ne : ∃ k₀ : ℤ, v k₀ ≠ 0) (n : ℤ) :
    ∃ m : ℤ, (∀ k : ℤ, κ ^ (k - m).natAbs * ‖v k‖ ≤ ‖v m‖) ∧
      ‖v n‖ ≤ κ ^ (m - n).natAbs * ‖v m‖ := by
  by_cases hvn : v n = 0
  · obtain ⟨k₀, hk₀⟩ := hv_ne
    have hfin := finite_norm_ge hv (norm_pos_iff.mpr hk₀)
    have hk₀S : k₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by dsimp; exact le_rfl)
    obtain ⟨m, _, hmmax⟩ := hfin.toFinset.exists_max_image (fun k ↦ ‖v k‖) ⟨k₀, hk₀S⟩
    refine ⟨m, fun k ↦ (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ hκ0.le hκ1.le)).trans ?_, by rw [hvn, norm_zero]; positivity⟩
    by_cases hkS : k ∈ hfin.toFinset
    · exact hmmax k hkS
    · exact (not_le.mp fun hle ↦ hkS (hfin.mem_toFinset.mpr hle)).le.trans (hmmax k₀ hk₀S)
  · have hfin := finite_norm_ge hv (norm_pos_iff.mpr hvn)
    have hnS : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by dsimp; exact le_rfl)
    let g : ℤ → ℝ := fun k ↦ κ ^ (k - n).natAbs * ‖v k‖
    obtain ⟨m, _, hmmax⟩ := hfin.toFinset.exists_max_image g ⟨n, hnS⟩
    have hm_global : ∀ k : ℤ, g k ≤ g m := fun k ↦ by
      by_cases hkS : k ∈ hfin.toFinset
      · exact hmmax k hkS
      · exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0.le hκ1.le)).trans
          (not_le.mp fun hle ↦ hkS (hfin.mem_toFinset.mpr hle)).le).trans
          (by simpa [g] using hmmax n hnS)
    refine ⟨m, fun k ↦ le_of_mul_le_mul_left ?_ (pow_pos hκ0 (m - n).natAbs),
      by simpa [g] using hm_global n⟩
    have htri : (k - n).natAbs ≤ (k - m).natAbs + (m - n).natAbs := by
      simpa [sub_add_sub_cancel] using Int.natAbs_add_le (k - m) (m - n)
    calc κ ^ (m - n).natAbs * (κ ^ (k - m).natAbs * ‖v k‖)
        = κ ^ ((k - m).natAbs + (m - n).natAbs) * ‖v k‖ := by rw [pow_add]; ring
      _ ≤ g k := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ0.le hκ1.le htri)
          (norm_nonneg _)
      _ ≤ g m := hm_global k

private lemma row_lower_of_mem_J {δ C lam κ : ℝ} (n₀ : ℕ) (hδ : 0 < δ) (hC : 0 < C)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hκlam : lam < κ) (hκ1 : κ < 1)
    {d : ℤ → ℤ → ℂ} (hdiag : ∀ n : ℤ, δ ≤ ‖d n n‖)
    (hd : ∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs)
    (hdom : ∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖d n m‖) ≤ lam * ‖d n n‖)
    {v : ℤ → ℂ} (hsum_row : ∀ n : ℤ, Summable (fun m : ℤ ↦ d n m * v m))
    {n : ℤ} (hnJ : ∀ m : ℤ, κ ^ (m - n).natAbs * ‖v m‖ ≤ ‖v n‖) :
    (1 - (lam * (κ ^ n₀)⁻¹ + 2 * (C / δ) * ((lam / κ) ^ (n₀ + 1) / (1 - lam / κ)))) * δ *
        ‖v n‖ ≤ ‖matrixAction d v n‖ := by
  let q : ℝ := lam * (κ ^ n₀)⁻¹ + 2 * (C / δ) * ((lam / κ) ^ (n₀ + 1) / (1 - lam / κ))
  have hκ0 : 0 < κ := hlam0.trans hκlam
  have hlk0 : 0 ≤ lam / κ := div_nonneg hlam0.le hκ0.le
  have hlk1 : lam / κ < 1 := (div_lt_one hκ0).mpr hκlam
  have hv_le : ∀ m : ℤ, ‖v m‖ ≤ (κ ^ (m - n).natAbs)⁻¹ * ‖v n‖ := fun m ↦
    (le_inv_mul_iff₀ (pow_pos hκ0 _)).mpr (hnJ m)
  have h_off_pt : ∀ m : ℤ, ‖d n m‖ * ‖v m‖ ≤ C * ‖v n‖ * (lam / κ) ^ (m - n).natAbs := fun m ↦
    (mul_le_mul (hd n m) (hv_le m) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_pow, div_eq_mul_inv]; ring)
  have h_off_sum : Summable (fun m : ℤ ↦ if m = n then 0 else ‖d n m‖ * ‖v m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      split_ifs <;>
        [exact mul_nonneg (mul_nonneg hC.le (norm_nonneg _)) (pow_nonneg hlk0 _); exact h_off_pt m])
      (((Equiv.subRight n).summable_iff.mpr (summable_pow_natAbs hlk0 hlk1).1).mul_left (C * ‖v n‖))
  have h_off_c_sum : Summable (fun m : ℤ ↦ if m = n then (0 : ℂ) else d n m * v m) :=
    Summable.of_norm_bounded h_off_sum fun m ↦ by by_cases hm : m = n <;> simp [hm]
  have htri : ‖d n n‖ * ‖v n‖ - ∑' m : ℤ, (if m = n then 0 else ‖d n m‖ * ‖v m‖) ≤
      ‖matrixAction d v n‖ := by
    have hsplit : d n n * v n =
        matrixAction d v n - ∑' m : ℤ, (if m = n then (0 : ℂ) else d n m * v m) := by
      rw [matrixAction_apply, (hsum_row n).tsum_eq_add_tsum_ite n]; ring
    have h1 : ‖d n n‖ * ‖v n‖ ≤ ‖matrixAction d v n‖ +
        ‖∑' m : ℤ, (if m = n then (0 : ℂ) else d n m * v m)‖ := by
      rw [← norm_mul, hsplit]; exact norm_sub_le _ _
    have h2 : ‖∑' m : ℤ, (if m = n then (0 : ℂ) else d n m * v m)‖ ≤
        ∑' m : ℤ, (if m = n then 0 else ‖d n m‖ * ‖v m‖) :=
      (norm_tsum_le_tsum_norm h_off_c_sum.norm).trans_eq
        (tsum_congr fun m ↦ by by_cases hm : m = n <;> simp [hm])
    linarith
  have hs1 : Summable (fun m : ℤ ↦ (if m = n then 0 else ‖d n m‖) * ((κ ^ n₀)⁻¹ * ‖v n‖)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by split_ifs <;> simp [norm_nonneg])
      (summable_norm_row_of_expDecay hlam0.le hlam1 hd n).1).mul_right _
  obtain ⟨htail_sum, htail_eq⟩ := summable_pow_natAbs_tail hlk0 hlk1 n₀
  have hs2 : Summable (fun m : ℤ ↦ (C / δ) * ‖d n n‖ * ‖v n‖ *
      (if n₀ < (m - n).natAbs then (lam / κ) ^ (m - n).natAbs else 0)) :=
    ((Equiv.subRight n).summable_iff.mpr htail_sum).mul_left _
  have hCδ : C ≤ (C / δ) * ‖d n n‖ := (show C = (C / δ) * δ by field_simp [hδ.ne']).trans_le
    (mul_le_mul_of_nonneg_left (hdiag n) (div_nonneg hC.le hδ.le))
  have hpt : ∀ m : ℤ, (if m = n then 0 else ‖d n m‖ * ‖v m‖) ≤
      (if m = n then 0 else ‖d n m‖) * ((κ ^ n₀)⁻¹ * ‖v n‖) + (C / δ) * ‖d n n‖ * ‖v n‖ *
        (if n₀ < (m - n).natAbs then (lam / κ) ^ (m - n).natAbs else 0) := fun m ↦ by
    by_cases hm : m = n
    · simp [hm]
    · rw [ite_eq_right hm]
      by_cases hle : (m - n).natAbs ≤ n₀
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [ite_eq_right hm]; refine mul_le_mul_of_nonneg_left ((hv_le m).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (pow_pos hκ0 _) (pow_le_pow_of_le_one hκ0.le hκ1.le hle)) (norm_nonneg _)
      · refine le_add_of_nonneg_of_le (by positivity) ?_; rw [ite_eq_left (lt_of_not_ge hle)]
        exact ((h_off_pt m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCδ (norm_nonneg _)) (pow_nonneg hlk0 _))).trans_eq (by ring)
  have hoff_le : (∑' m : ℤ, if m = n then 0 else ‖d n m‖ * ‖v m‖) ≤ q * ‖d n n‖ * ‖v n‖ := by
    refine (h_off_sum.tsum_le_tsum hpt (hs1.add hs2)).trans ?_
    rw [hs1.tsum_add hs2, tsum_mul_right, tsum_mul_left,
      show ∑' m : ℤ, (if n₀ < (m - n).natAbs then (lam / κ) ^ (m - n).natAbs else 0) =
        ∑' k : ℤ, if n₀ < k.natAbs then (lam / κ) ^ k.natAbs else 0 from
        (Equiv.subRight n).tsum_eq
          (fun k : ℤ ↦ if n₀ < k.natAbs then (lam / κ) ^ k.natAbs else 0), htail_eq]
    exact (add_le_add (mul_le_mul_of_nonneg_right (hdom n)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ0.le n₀)) (norm_nonneg (v n)))) le_rfl).trans_eq
      (by dsimp [q]; ring)
  have hcomb : (1 - q) * ‖d n n‖ * ‖v n‖ ≤ ‖matrixAction d v n‖ := by dsimp [q]; linarith
  by_cases hq_nonneg : 0 ≤ 1 - q
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiag n) hq_nonneg)
      (norm_nonneg _)).trans (by simpa [q, mul_assoc] using hcomb)
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq_nonneg) hδ.le) (norm_nonneg _)).trans
      (norm_nonneg _)

/-- **Exponentially decaying diagonally dominant infinite-matrix lower bound**: if `0 < δ`, `0 < C`,
and `0 < lam < 1`, there exists `ε > 0` depending only on `(δ, C, lam)` such that every infinite
matrix `d : ℤ → ℤ → ℂ` with `δ ≤ ‖d n n‖`, `‖d n m‖ ≤ C * lam ^ (m - n).natAbs`, and
`∑'_{m ≠ n} ‖d n m‖ ≤ lam * ‖d n n‖` satisfies
`ε ^ 2 * ∑' n, ‖v n‖ ^ 2 ≤ ∑' n, ‖matrixAction d v n‖ ^ 2` for all `v ∈ ℓ²(ℤ, ℂ)`. -/
theorem exists_lower_bound_of_expDecay_diagDominant {δ C lam : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℤ → ℤ → ℂ), (∀ n : ℤ, δ ≤ ‖d n n‖) →
      (∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs) →
      (∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖d n m‖) ≤ lam * ‖d n n‖) →
      ∀ (v : ℤ → ℂ), Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
      (∀ n : ℤ, Summable (fun m : ℤ ↦ d n m * v m)) ∧
      Summable (fun n : ℤ ↦ ‖matrixAction d v n‖ ^ 2) ∧
      ε ^ 2 * (∑' n : ℤ, ‖v n‖ ^ 2) ≤ ∑' n : ℤ, ‖matrixAction d v n‖ ^ 2 := by
  obtain ⟨n₀, κ, hκlam, hκ1, hq⟩ := exists_nat_and_kappa_expDecay (δ := δ) (C := C) hlam0 hlam1
  have hκ0 : 0 < κ := hlam0.trans hκlam
  have hκ2_0 : 0 ≤ κ ^ 2 := sq_nonneg κ; have hκ2_1 : κ ^ 2 < 1 := by nlinarith
  obtain ⟨hsκ2, heqκ2⟩ := summable_pow_natAbs hκ2_0 hκ2_1
  let q : ℝ := lam * (κ ^ n₀)⁻¹ + 2 * (C / δ) * ((lam / κ) ^ (n₀ + 1) / (1 - lam / κ))
  let K : ℝ := (1 + κ ^ 2) / (1 - κ ^ 2)
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr hκ2_1)
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  let ε : ℝ := (1 - q) * δ / Real.sqrt K
  refine ⟨ε, div_pos (mul_pos h1q hδ) (Real.sqrt_pos.mpr hK), fun d hdiag hd hdom v hv ↦ ?_⟩
  obtain ⟨hrow_sum, hact_sum, _⟩ := summable_matrixAction_sq_of_expDecay hC.le hlam0.le hlam1 hd hv
  refine ⟨hrow_sum, hact_sum, ?_⟩
  by_cases hv_zero : ∀ k : ℤ, v k = 0
  · simp_rw [hv_zero, norm_zero, zero_pow two_ne_zero, tsum_zero, mul_zero]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  · classical
    push Not at hv_zero
    let J : Set ℤ := {n : ℤ | ∀ m : ℤ, κ ^ (m - n).natAbs * ‖v m‖ ≤ ‖v n‖}
    let w : ℤ → ℝ := fun m ↦ if m ∈ J then ‖v m‖ ^ 2 else 0
    have hw_nn : ∀ m : ℤ, 0 ≤ w m := fun m ↦ by dsimp [w]; split_ifs <;> positivity
    have hw_sum : Summable w := Summable.of_nonneg_of_le hw_nn
      (fun m ↦ by dsimp [w]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]) hv
    have hpt_n : ∀ n : ℤ, ‖v n‖ ^ 2 ≤ ∑' m : ℤ, (κ ^ 2) ^ (m - n).natAbs * w m := fun n ↦ by
      obtain ⟨m, hmJ, hmn⟩ := exists_max_decay_index hκ0 hκ1 hv hv_zero n
      have hm_mem : m ∈ J := hmJ
      have hsq : ‖v n‖ ^ 2 ≤ (κ ^ 2) ^ (m - n).natAbs * w m := by
        dsimp only [w]; rw [ite_eq_left hm_mem]
        exact (pow_le_pow_left₀ (norm_nonneg _) hmn 2).trans_eq
          (by rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul])
      have hs_m : Summable (fun k : ℤ ↦ (κ ^ 2) ^ (k - n).natAbs * w k) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hκ2_0 _) (hw_nn k))
          (fun k ↦ mul_le_of_le_one_left (hw_nn k) (pow_le_one₀ hκ2_0 hκ2_1.le)) hw_sum
      exact hsq.trans (hs_m.le_tsum m fun k _ ↦ mul_nonneg (pow_nonneg hκ2_0 _) (hw_nn k))
    have h1 : Summable (fun mn : ℤ × ℤ ↦ (κ ^ 2) ^ (mn.1 - mn.2).natAbs * w mn.1) :=
      (summable_prod_of_nonneg (fun p ↦ mul_nonneg (pow_nonneg hκ2_0 _) (hw_nn p.1))).mpr
        ⟨fun m ↦ ((Equiv.subLeft m).summable_iff.mpr hsκ2).mul_right (w m), by
          simp_rw [tsum_mul_right, show ∀ m : ℤ, ∑' n : ℤ, (κ ^ 2) ^ (m - n).natAbs =
            ∑' k : ℤ, (κ ^ 2) ^ k.natAbs from fun m ↦
              (Equiv.subLeft m).tsum_eq (fun k : ℤ ↦ (κ ^ 2) ^ k.natAbs), heqκ2]
          exact hw_sum.mul_left K⟩
    have hswap : Summable (fun nm : ℤ × ℤ ↦ (κ ^ 2) ^ (nm.2 - nm.1).natAbs * w nm.2) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mp h1
    have hv_le_Kw : ∑' n : ℤ, ‖v n‖ ^ 2 ≤ K * ∑' m : ℤ, w m := calc
      ∑' n : ℤ, ‖v n‖ ^ 2 ≤ ∑' n : ℤ, ∑' m : ℤ, (κ ^ 2) ^ (m - n).natAbs * w m :=
        hv.tsum_le_tsum hpt_n ((summable_prod_of_nonneg (fun p ↦
          mul_nonneg (pow_nonneg hκ2_0 _) (hw_nn p.2))).mp hswap).2
      _ = ∑' m : ℤ, ∑' n : ℤ, (κ ^ 2) ^ (m - n).natAbs * w m := by
        rw [← hswap.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq]; exact h1.tsum_prod
      _ = K * ∑' m : ℤ, w m := by
        simp_rw [tsum_mul_right, show ∀ m : ℤ, ∑' n : ℤ, (κ ^ 2) ^ (m - n).natAbs =
          ∑' k : ℤ, (κ ^ 2) ^ k.natAbs from fun m ↦
            (Equiv.subLeft m).tsum_eq (fun k : ℤ ↦ (κ ^ 2) ^ k.natAbs), heqκ2, tsum_mul_left]; rfl
    have hw_le_act : (1 - q) ^ 2 * δ ^ 2 * ∑' m : ℤ, w m ≤ ∑' m : ℤ, ‖matrixAction d v m‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine (hw_sum.mul_left ((1 - q) ^ 2 * δ ^ 2)).tsum_le_tsum (fun m ↦ ?_) hact_sum
      by_cases hm : m ∈ J
      · dsimp only [w]; rw [ite_eq_left hm]
        simpa only [q, mul_pow] using pow_le_pow_left₀
          (mul_nonneg (mul_nonneg h1q.le hδ.le) (norm_nonneg _))
          (row_lower_of_mem_J n₀ hδ hC hlam0 hlam1 hκlam hκ1 hdiag hd hdom hrow_sum hm) 2
      · dsimp only [w]; rw [ite_eq_right hm, mul_zero]; exact sq_nonneg _
    calc ε ^ 2 * ∑' n : ℤ, ‖v n‖ ^ 2
        = ((1 - q) ^ 2 * δ ^ 2 / K) * ∑' n : ℤ, ‖v n‖ ^ 2 := by
          simp only [ε, div_pow, mul_pow, Real.sq_sqrt hK.le]
      _ ≤ ((1 - q) ^ 2 * δ ^ 2 / K) * (K * ∑' m : ℤ, w m) :=
          mul_le_mul_of_nonneg_left hv_le_Kw (by positivity)
      _ = (1 - q) ^ 2 * δ ^ 2 * ∑' m : ℤ, w m := by field_simp [hK.ne']
      _ ≤ ∑' m : ℤ, ‖matrixAction d v m‖ ^ 2 := hw_le_act

/-- Operator norm lower bound on `ℓ²(ℤ, ℂ)` for `schurMatrixCLM` under exponential decay and
diagonal dominance: `ε * ‖v‖ ≤ ‖schurMatrixCLM d hR₁ hR₂ hrow hcol v‖`. -/
theorem exists_norm_le_of_expDecay_diagDominant {δ C lam : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℤ → ℤ → ℂ), (∀ n : ℤ, δ ≤ ‖d n n‖) →
      (∀ n m : ℤ, ‖d n m‖ ≤ C * lam ^ (m - n).natAbs) →
      (∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖d n m‖) ≤ lam * ‖d n n‖) →
      ∀ {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
        (hrow : ∀ n : ℤ, Summable (fun m : ℤ ↦ ‖d n m‖) ∧ (∑' m : ℤ, ‖d n m‖) ≤ R₁)
        (hcol : ∀ m : ℤ, Summable (fun n : ℤ ↦ ‖d n m‖) ∧ (∑' n : ℤ, ‖d n m‖) ≤ R₂)
        (v : lp (fun _ : ℤ ↦ ℂ) 2), ε * ‖v‖ ≤ ‖schurMatrixCLM d hR₁ hR₂ hrow hcol v‖ := by
  obtain ⟨ε, hε, hmain⟩ := exists_lower_bound_of_expDecay_diagDominant hδ hC hlam0 hlam1
  refine ⟨ε, hε, fun d hdiag hd hdom R₁ R₂ hR₁ hR₂ hrow hcol v ↦ ?_⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (sq_le_sq₀ (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, show ‖v‖ ^ 2 = ∑' n : ℤ, ‖v n‖ ^ 2 by simpa [h2] using lp.norm_rpow_eq_tsum h2pos v,
    show ‖schurMatrixCLM d hR₁ hR₂ hrow hcol v‖ ^ 2 = ∑' n : ℤ, ‖matrixAction d v n‖ ^ 2 by
      simpa [h2, schurMatrixCLM_apply] using
        lp.norm_rpow_eq_tsum h2pos (schurMatrixCLM d hR₁ hR₂ hrow hcol v)]
  exact (hmain d hdiag hd hdom v (by simpa [h2] using (lp.memℓp v).summable h2pos)).2.2

/-- Rectangular row-selection corollary of `exists_lower_bound_of_expDecay_diagDominant`: if an
injective embedding `r : ℤ ↪ ι` selects rows of `d : ι → ℤ → ℂ` satisfying diagonal lower bound
`δ`, exponential off-diagonal decay `C * lam ^ (m - n).natAbs`, and `lam`-diagonal dominance,
then `ε ^ 2 * ∑' n, ‖v n‖ ^ 2 ≤ ∑' i : ι, ‖∑' m, d i m * v m‖ ^ 2`. -/
theorem exists_lower_bound_of_rowSelection_expDecay_diagDominant {ι : Type*} {δ C lam : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ι → ℤ → ℂ) (r : ℤ ↪ ι), (∀ n : ℤ, δ ≤ ‖d (r n) n‖) →
      (∀ n m : ℤ, ‖d (r n) m‖ ≤ C * lam ^ (m - n).natAbs) →
      (∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖d (r n) m‖) ≤ lam * ‖d (r n) n‖) →
      ∀ (v : ℤ → ℂ), Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
      Summable (fun i : ι ↦ ‖∑' m : ℤ, d i m * v m‖ ^ 2) →
      ε ^ 2 * (∑' n : ℤ, ‖v n‖ ^ 2) ≤ ∑' i : ι, ‖∑' m : ℤ, d i m * v m‖ ^ 2 := by
  obtain ⟨ε, hε, hmain⟩ := exists_lower_bound_of_expDecay_diagDominant hδ hC hlam0 hlam1
  refine ⟨ε, hε, fun d r hdiag hd hdom v hv hsum_i ↦ ?_⟩
  obtain ⟨_, hact_sum, hlow⟩ := hmain (fun n m ↦ d (r n) m) hdiag hd hdom v hv
  exact hlow.trans (hact_sum.tsum_le_tsum_of_inj r r.injective (fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ le_rfl) hsum_i)

/-! ### Concrete positive witness and 4-ary tree sharpness counterexample -/

/-- Concrete tridiagonal test matrix with `1` on the diagonal and `-1/4` on the first sub- and
super-diagonals. -/
def tridiagMatrix (n m : ℤ) : ℂ :=
  if m = n then 1 else if (m - n).natAbs = 1 then -1 / 4 else 0

theorem tridiagMatrix_def (n m : ℤ) :
    tridiagMatrix n m = if m = n then 1 else if (m - n).natAbs = 1 then -1 / 4 else 0 := by rfl

@[simp, grind =] theorem tridiagMatrix_apply (n m : ℤ) :
    tridiagMatrix n m = if m = n then 1 else if (m - n).natAbs = 1 then -1 / 4 else 0 := by rfl

/-- Positive non-vacuity witness: `tridiagMatrix` satisfies all hypotheses of
`exists_lower_bound_of_expDecay_diagDominant` with `δ = 1`, `C = 1`, `lam = 1 / 2`, and hence
admits a uniform `ℓ²` lower bound. -/
theorem exists_lower_bound_tridiagMatrix :
    (∀ n : ℤ, (1 : ℝ) ≤ ‖tridiagMatrix n n‖) ∧
    (∀ n m : ℤ, ‖tridiagMatrix n m‖ ≤ 1 * (1 / 2 : ℝ) ^ (m - n).natAbs) ∧
    (∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖tridiagMatrix n m‖) ≤
      (1 / 2 : ℝ) * ‖tridiagMatrix n n‖) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : ℤ → ℂ), Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) →
      (∀ n : ℤ, Summable (fun m : ℤ ↦ tridiagMatrix n m * v m)) ∧
      Summable (fun n : ℤ ↦ ‖matrixAction tridiagMatrix v n‖ ^ 2) ∧
      ε ^ 2 * (∑' n : ℤ, ‖v n‖ ^ 2) ≤ ∑' n : ℤ, ‖matrixAction tridiagMatrix v n‖ ^ 2 := by
  have hdiag : ∀ n : ℤ, (1 : ℝ) ≤ ‖tridiagMatrix n n‖ := fun n ↦ by simp
  have hdec : ∀ n m : ℤ, ‖tridiagMatrix n m‖ ≤ 1 * (1 / 2 : ℝ) ^ (m - n).natAbs := fun n m ↦ by
    by_cases hm : m = n
    · simp [hm]
    · by_cases h1 : (m - n).natAbs = 1
      · rw [tridiagMatrix_apply, ite_eq_right hm, ite_eq_left h1, h1, pow_one, one_mul]; norm_num
      · rw [tridiagMatrix_apply, ite_eq_right hm, ite_eq_right h1, norm_zero]; positivity
  have hdom : ∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖tridiagMatrix n m‖) ≤
      (1 / 2 : ℝ) * ‖tridiagMatrix n n‖ := fun n ↦ by
    have hsupp : ∀ m ∉ ({n - 1, n + 1} : Finset ℤ),
        (if m = n then (0 : ℝ) else ‖tridiagMatrix n m‖) = 0 := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      by_cases hmn : m = n <;> simp [hmn, show (m - n).natAbs ≠ 1 by omega]
    rw [tsum_eq_sum (s := ({n - 1, n + 1} : Finset ℤ)) hsupp, Finset.sum_pair (by omega)]
    simp only [show n - 1 ≠ n by omega, show n + 1 ≠ n by omega, ↓reduceIte, tridiagMatrix_apply,
      show ((n - 1) - n).natAbs = 1 by omega, show ((n + 1) - n).natAbs = 1 by omega, norm_one]
    norm_num
  obtain ⟨ε, hε, hmain⟩ := exists_lower_bound_of_expDecay_diagDominant (δ := 1) (C := 1)
    (lam := 1 / 2) one_pos one_pos (by norm_num) (by norm_num)
  exact ⟨hdiag, hdec, hdom, ε, hε, fun v hv ↦ hmain tridiagMatrix hdiag hdec hdom v hv⟩

/-- Bounded 4-ary tree matrix on `ℤ` exhibiting sharpness of the exponential decay hypothesis:
`1` on the diagonal, `-1 / 2` at `(n, (n - 1) / 4)` for `n ≥ 1`, and `0` elsewhere. -/
def fourAryTreeMatrix (n m : ℤ) : ℂ :=
  if m = n then 1 else if 1 ≤ n ∧ m = (n - 1) / 4 then -1 / 2 else 0

theorem fourAryTreeMatrix_def (n m : ℤ) : fourAryTreeMatrix n m =
    if m = n then 1 else if 1 ≤ n ∧ m = (n - 1) / 4 then -1 / 2 else 0 := by rfl

@[simp, grind =] theorem fourAryTreeMatrix_apply (n m : ℤ) : fourAryTreeMatrix n m =
    if m = n then 1 else if 1 ≤ n ∧ m = (n - 1) / 4 then -1 / 2 else 0 := by rfl

private def treeLevelStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * treeLevelStart k + 1

private lemma treeLevelStart_diff (k : ℕ) :
    treeLevelStart (k + 1) - treeLevelStart k = 4 ^ k ∧
      treeLevelStart k < treeLevelStart (k + 1) := by
  have h : ∀ j : ℕ, 3 * treeLevelStart j + 1 = 4 ^ j := fun j ↦ by
    induction j with
    | zero => simp [treeLevelStart]
    | succ j ih => rw [treeLevelStart, pow_succ']; omega
  have hk := h k; rw [treeLevelStart]; omega

private lemma treeLevelStart_mono {a b : ℕ} (hab : a ≤ b) :
    treeLevelStart a ≤ treeLevelStart b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (treeLevelStart_diff _).2.le

private def treeLevelFinset (k : ℕ) : Finset ℤ :=
  Finset.Ico (treeLevelStart k : ℤ) (treeLevelStart (k + 1) : ℤ)

private lemma treeLevelFinset_pairwiseDisjoint :
    Pairwise (fun j k ↦ Disjoint (treeLevelFinset j) (treeLevelFinset k)) := by
  intro j k hjk; rw [Finset.disjoint_left]; intro x hxj hxk
  simp only [treeLevelFinset, Finset.mem_Ico] at hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have hle := treeLevelStart_mono (by omega : j + 1 ≤ k); omega
  · have hle := treeLevelStart_mono (by omega : k + 1 ≤ j); omega

private lemma mem_treeLevelFinset_succ_iff {k : ℕ} {n : ℤ} :
    n ∈ treeLevelFinset (k + 1) ↔ 1 ≤ n ∧ (n - 1) / 4 ∈ treeLevelFinset k := by
  simp only [treeLevelFinset, Finset.mem_Ico, treeLevelStart]; push_cast; omega

private lemma fourAryTree_parent_lt {n : ℤ} (hn : 1 ≤ n) : (n - 1) / 4 < n := by omega

private lemma fourAryTree_row_sum (n : ℤ) :
    Summable (fun m : ℤ ↦ ‖fourAryTreeMatrix n m‖) ∧
      (∑' m : ℤ, ‖fourAryTreeMatrix n m‖) ≤ (3 / 2 : ℝ) := by
  by_cases hn : 1 ≤ n
  · have hsupp : ∀ m ∉ ({n, (n - 1) / 4} : Finset ℤ), ‖fourAryTreeMatrix n m‖ = 0 := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [fourAryTreeMatrix_apply, hm.1, hm.2]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_pair (fourAryTree_parent_lt hn).ne']
    simp [fourAryTreeMatrix_apply, (fourAryTree_parent_lt hn).ne, hn]; norm_num
  · have hsupp : ∀ m ∉ ({n} : Finset ℤ), ‖fourAryTreeMatrix n m‖ = 0 := fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm; simp [fourAryTreeMatrix_apply, hm, hn]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_singleton]
    simp only [fourAryTreeMatrix_apply, ↓reduceIte, norm_one]; norm_num

private lemma fourAryTree_col_sum (m : ℤ) :
    Summable (fun n : ℤ ↦ ‖fourAryTreeMatrix n m‖) ∧
      (∑' n : ℤ, ‖fourAryTreeMatrix n m‖) ≤ (3 : ℝ) := by
  by_cases hm0 : 0 ≤ m
  · let G : Finset ℤ := {4 * m + 1, 4 * m + 2, 4 * m + 3, 4 * m + 4}
    have hsupp : ∀ n ∉ insert m G, ‖fourAryTreeMatrix n m‖ = 0 := fun n hn ↦ by
      simp only [G, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [fourAryTreeMatrix_apply, Ne.symm hn.1,
        show ¬(1 ≤ n ∧ m = (n - 1) / 4) from fun ⟨_, h⟩ ↦ by omega]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by simp [G]; omega)]
    have hG_le : ∑ n ∈ G, ‖fourAryTreeMatrix n m‖ ≤ (G.card : ℝ) * (1 / 2) := by
      rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul G _ (1 / 2) fun n hn ↦ by
        have hnm : m ≠ n := by simp only [G, Finset.mem_insert, Finset.mem_singleton] at hn; omega
        simp only [fourAryTreeMatrix_apply, hnm, ↓reduceIte]; split_ifs <;> norm_num
    have hG_card : (G.card : ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    have hmm : ‖fourAryTreeMatrix m m‖ = 1 := by simp
    linarith
  · have hsupp : ∀ n ∉ ({m} : Finset ℤ), ‖fourAryTreeMatrix n m‖ = 0 := fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      simp [fourAryTreeMatrix_apply, Ne.symm hn,
        show ¬(1 ≤ n ∧ m = (n - 1) / 4) from fun ⟨_, h⟩ ↦ by omega]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_singleton]; simp

private def treeTestVec (N : ℕ) (n : ℤ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), if n ∈ treeLevelFinset k then ((1 / 2 : ℂ) ^ k) else 0

private lemma treeTestVec_eq_of_mem {N k : ℕ} {x : ℤ} (hk : k ≤ N)
    (hx : x ∈ treeLevelFinset k) : treeTestVec N x = (1 / 2 : ℂ) ^ k := by
  dsimp only [treeTestVec]; rw [Finset.sum_eq_single k]
  · simp [hx]
  · intro j _ hjk
    exact ite_eq_right (Finset.disjoint_left.mp (treeLevelFinset_pairwiseDisjoint hjk.symm) hx)
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

private lemma norm_half_pow_sq (k : ℕ) : ‖(1 / 2 : ℂ) ^ k‖ ^ 2 = (1 / 4 : ℝ) ^ k := by
  rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

private lemma card_treeLevelFinset_mul_quarter (k : ℕ) :
    ((treeLevelFinset k).card : ℝ) * (1 / 4 : ℝ) ^ k = 1 := by
  have hc : (treeLevelFinset k).card = 4 ^ k := by
    rw [treeLevelFinset, Int.card_Ico]; have h := (treeLevelStart_diff k).1; omega
  rw [hc]; push_cast; rw [← mul_pow]; norm_num

private lemma treeTestVec_norm_sq (N : ℕ) :
    Summable (fun n : ℤ ↦ ‖treeTestVec N n‖ ^ 2) ∧
      ∑' n : ℤ, ‖treeTestVec N n‖ ^ 2 = (N : ℝ) + 1 := by
  have hv_supp : ∀ n ∉ Finset.Ico (0 : ℤ) (treeLevelStart (N + 1) : ℤ), treeTestVec N n = 0 :=
    fun n hn ↦ Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; refine ite_eq_right fun hmem ↦ hn ?_
      simp only [treeLevelFinset, Finset.mem_Ico] at hmem ⊢
      have hle := treeLevelStart_mono (by omega : k + 1 ≤ N + 1); omega
  refine ⟨summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (treeLevelStart (N + 1) : ℤ))
    fun n hn ↦ by simp [hv_supp n hn], ?_⟩
  have hbiUnion : Finset.Ico (0 : ℤ) (treeLevelStart (N + 1) : ℤ) =
      (Finset.range (N + 1)).biUnion treeLevelFinset := by
    clear hv_supp; induction N with
    | zero => simp [treeLevelFinset, treeLevelStart]
    | succ m ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]; ext x
      simp only [Finset.mem_union, treeLevelFinset, Finset.mem_Ico]
      have hm0 : (treeLevelStart 0 : ℤ) = 0 := rfl
      have hm1 := (treeLevelStart_diff (m + 1)).2; omega
  rw [tsum_eq_sum (s := Finset.Ico (0 : ℤ) (treeLevelStart (N + 1) : ℤ))
    fun n hn ↦ by simp [hv_supp n hn], hbiUnion,
    Finset.sum_biUnion (fun a _ b _ hab ↦ treeLevelFinset_pairwiseDisjoint hab)]
  have hconst : ∀ k ∈ Finset.range (N + 1),
      ∑ n ∈ treeLevelFinset k, ‖treeTestVec N n‖ ^ 2 = (1 : ℝ) := fun k hk ↦ by
    rw [Finset.sum_congr rfl (fun n hn ↦ by
        rw [treeTestVec_eq_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn,
          norm_half_pow_sq]),
      Finset.sum_const, nsmul_eq_mul, card_treeLevelFinset_mul_quarter]
  rw [Finset.sum_congr rfl hconst]; simp

private lemma treeAction_eq (N : ℕ) (n : ℤ) :
    matrixAction fourAryTreeMatrix (treeTestVec N) n =
      if n = 0 then 1
      else if n ∈ treeLevelFinset (N + 1) then -((1 / 2 : ℂ) ^ (N + 1)) else 0 := by
  have hact : matrixAction fourAryTreeMatrix (treeTestVec N) n =
      treeTestVec N n + (if 1 ≤ n then (-1 / 2 : ℂ) * treeTestVec N ((n - 1) / 4) else 0) := by
    by_cases hn : 1 ≤ n
    · have hsupp : ∀ m ∉ ({n, (n - 1) / 4} : Finset ℤ),
          fourAryTreeMatrix n m * treeTestVec N m = 0 := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [fourAryTreeMatrix_apply, hm.1, hm.2]
      rw [matrixAction_apply, tsum_eq_sum hsupp, Finset.sum_pair (fourAryTree_parent_lt hn).ne']
      simp [fourAryTreeMatrix_apply, (fourAryTree_parent_lt hn).ne, hn]
    · have hsupp : ∀ m ∉ ({n} : Finset ℤ), fourAryTreeMatrix n m * treeTestVec N m = 0 :=
        fun m hm ↦ by simp only [Finset.mem_singleton] at hm; simp [fourAryTreeMatrix_apply, hm, hn]
      rw [matrixAction_apply, tsum_eq_sum hsupp, Finset.sum_singleton]; simp [hn]
  rw [hact]
  have hv0 : ∀ {x : ℤ}, (∀ k ≤ N, x ∉ treeLevelFinset k) → treeTestVec N x = 0 := fun hnot ↦
    Finset.sum_eq_zero fun k hk ↦
      ite_eq_right (hnot k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  by_cases hn0 : n = 0
  · subst hn0; rw [ite_eq_left rfl, ite_eq_right (by omega),
      treeTestVec_eq_of_mem (Nat.zero_le N) (by simp [treeLevelFinset, treeLevelStart])]; simp
  · rw [ite_eq_right hn0]; by_cases hN1 : n ∈ treeLevelFinset (N + 1)
    · rw [ite_eq_left hN1]; obtain ⟨hn1, hpar⟩ := mem_treeLevelFinset_succ_iff.mp hN1
      rw [hv0 (fun k hk hm ↦ Finset.disjoint_left.mp
        (treeLevelFinset_pairwiseDisjoint (by omega : k ≠ N + 1)) hm hN1), zero_add,
        ite_eq_left hn1, treeTestVec_eq_of_mem le_rfl hpar]; ring
    · rw [ite_eq_right hN1]; by_cases hn1 : 1 ≤ n
      · rw [ite_eq_left hn1]; by_cases hmem : ∃ k ≤ N, n ∈ treeLevelFinset k
        · obtain ⟨k, hkN, hkn⟩ := hmem; rcases k with _ | k
          · simp [treeLevelFinset, treeLevelStart] at hkn; omega
          · obtain ⟨_, hpar⟩ := mem_treeLevelFinset_succ_iff.mp hkn
            rw [treeTestVec_eq_of_mem hkN hkn, treeTestVec_eq_of_mem (by omega) hpar]; ring
        · push Not at hmem
          have hnot_par : ∀ k ≤ N, (n - 1) / 4 ∉ treeLevelFinset k := fun k hk hp ↦ by
            have hs := mem_treeLevelFinset_succ_iff.mpr ⟨hn1, hp⟩
            by_cases hkN : k = N; · exact hN1 (hkN ▸ hs)
            · exact hmem (k + 1) (by omega) hs
          rw [hv0 hmem, hv0 hnot_par, mul_zero, add_zero]
      · rw [ite_eq_right hn1, add_zero]; refine hv0 fun k _ hk ↦ ?_
        simp only [treeLevelFinset, Finset.mem_Ico] at hk; omega

private lemma treeAction_norm_sq (N : ℕ) :
    ∑' n : ℤ, ‖matrixAction fourAryTreeMatrix (treeTestVec N) n‖ ^ 2 = 2 := by
  let S : Finset ℤ := insert 0 (treeLevelFinset (N + 1))
  have h0 : (0 : ℤ) ∉ treeLevelFinset (N + 1) := by
    simp only [treeLevelFinset, Finset.mem_Ico, treeLevelStart]; omega
  have hsupp : ∀ n ∉ S, ‖matrixAction fourAryTreeMatrix (treeTestVec N) n‖ ^ 2 = 0 := fun n hn ↦ by
    simp only [S, Finset.mem_insert, not_or] at hn
    rw [treeAction_eq N n, ite_eq_right hn.1, ite_eq_right hn.2, norm_zero, zero_pow two_ne_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_insert h0, treeAction_eq N 0, ite_eq_left rfl,
    norm_one, one_pow]
  rw [Finset.sum_congr rfl (fun n hn ↦ by
    rw [treeAction_eq N n, ite_eq_right (fun (h : n = 0) ↦ h0 (h ▸ hn)), ite_eq_left hn,
      norm_neg, norm_half_pow_sq]), Finset.sum_const, nsmul_eq_mul,
    card_treeLevelFinset_mul_quarter]; norm_num

/-- Sharpness counterexample (`not_uniform_lower_bound_without_expDecay`): without exponential
off-diagonal decay, diagonal lower bound `1 ≤ ‖d n n‖`, strict row diagonal dominance
`∑'_{m ≠ n} ‖d n m‖ ≤ (1/2) * ‖d n n‖`, and boundedness of `matrixAction d` on `ℓ²(ℤ, ℂ)` do not
guarantee any positive uniform lower bound `ε > 0`. -/
theorem not_uniform_lower_bound_without_expDecay :
    ∃ (d : ℤ → ℤ → ℂ) (T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2),
      (∀ (v : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ), (T v : ℤ → ℂ) n = matrixAction d v n) ∧
      (∀ n : ℤ, 1 ≤ ‖d n n‖) ∧
      (∀ n : ℤ, (∑' m : ℤ, if m = n then 0 else ‖d n m‖) ≤ (1 / 2) * ‖d n n‖) ∧
      (∀ ε : ℝ, 0 < ε → ∃ v : ℤ → ℂ, Summable (fun n : ℤ ↦ ‖v n‖ ^ 2) ∧
        (∑' n : ℤ, ‖v n‖ ^ 2) ≠ 0 ∧
        ∑' n : ℤ, ‖matrixAction d v n‖ ^ 2 < ε ^ 2 * ∑' n : ℤ, ‖v n‖ ^ 2) := by
  let T := schurMatrixCLM fourAryTreeMatrix (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by norm_num : (0 : ℝ) ≤ 3) fourAryTree_row_sum fourAryTree_col_sum
  refine ⟨fourAryTreeMatrix, T, fun v n ↦ rfl, fun n ↦ by simp, fun n ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases hn : 1 ≤ n
    · have hsupp : ∀ m ∉ ({(n - 1) / 4} : Finset ℤ),
          (if m = n then (0 : ℝ) else ‖fourAryTreeMatrix n m‖) = 0 := fun m hm ↦ by
        simp only [Finset.mem_singleton] at hm; by_cases hmn : m = n <;> simp [hmn, hm]
      rw [tsum_eq_sum hsupp, Finset.sum_singleton]; simp [(fourAryTree_parent_lt hn).ne, hn]
    · have hzero : ∀ m : ℤ, (if m = n then (0 : ℝ) else ‖fourAryTreeMatrix n m‖) = 0 := fun m ↦ by
        by_cases hmn : m = n <;> simp [hmn, hn]
      simp_rw [hzero, tsum_zero]; simp
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 2)
    obtain ⟨hv_sum, hv_norm⟩ := treeTestVec_norm_sq N
    refine ⟨treeTestVec N, hv_sum, by rw [hv_norm]; positivity, ?_⟩
    rw [treeAction_norm_sq N, hv_norm]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    calc (2 : ℝ) = ε ^ 2 * (2 / ε ^ 2) := by field_simp [hε2.ne']
      _ < ε ^ 2 * ((N : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) hε2

end Gabor
