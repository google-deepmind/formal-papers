module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs

import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.NumberTheory.Real.Irrational

/-!
# Recession-Cone Quadratic Decomposition and Indefinite Continuous QP Stability

Polyhedral recession-cone quadratic decomposition
(`PaperLib.Optimization.exists_cone_decomp_of_step`,
`PaperLib.Optimization.exists_recession_quad_cone_decomp_real`) and parametric stability for
continuous (possibly indefinite, non-rational) quadratic programs (`S = ∅`) over arbitrary real
matrices `Q : Matrix ι ι ℝ` and `A : Matrix κ ι ℝ`.

## Main declarations

- `PaperLib.Optimization.mixedIntQuadGradVec`,
  `PaperLib.Optimization.mixedIntQuadObj_add_eq_gradVec`,
  `PaperLib.Optimization.dotProduct_mulVec_nonneg_of_mem_mixedIntQuadDom_empty`,
  `PaperLib.Optimization.dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty`
- `PaperLib.Optimization.exists_pos_mul_norm_sq_le_of_recession_pos`,
  `PaperLib.Optimization.extend_cone_piece_by_zero_ray`,
  `PaperLib.Optimization.exists_cone_decomp_of_step`,
  `PaperLib.Optimization.exists_recession_quad_cone_decomp_real`
- `PaperLib.Optimization.exists_bounded_add_zero_ray_sum_empty`,
  `PaperLib.Optimization.exists_isLeast_mixedIntQuadObj_empty`,
  `PaperLib.Optimization.nonempty_mixedIntQuadOptSet_empty_iff`
- `PaperLib.Optimization.lowerSemicontinuousOn_mixedIntQuadVal_empty`,
  `PaperLib.Optimization.upperSemicontinuousOn_mixedIntQuadVal_empty`,
  `PaperLib.Optimization.continuousOn_mixedIntQuadVal_empty`,
  `PaperLib.Optimization.isClosed_mixedIntQuadDom_empty`
- `PaperLib.Optimization.isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_empty`,
  `PaperLib.Optimization.isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_empty`,
  `PaperLib.Optimization.eventually_mixedIntQuadSublevel_empty_subset_thickening`,
  `PaperLib.Optimization.isUpperSemicontinuousSetValuedOn_mixedIntQuadEpsOptSet_empty`
- `PaperLib.Optimization.exists_indefinite_irrational_empty_qp_stability_fin_two`,
  `PaperLib.Optimization.exists_noncopositive_cone_empty_dom_fin_two`

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Metric Set Topology
open scoped BigOperators

namespace PaperLib.Optimization

open _root_.Optimization
open PaperLib.Matrix

section QuadraticAlgebra

variable {ι κ : Type*} [Fintype ι]

/-- Coordinate-vector gradient $\nabla q_c(y) = (Q + Q^\top) y + c$ of `mixedIntQuadObj Q c y`. -/
@[expose] def mixedIntQuadGradVec (Q : Matrix ι ι ℝ) (c y : ι → ℝ) : ι → ℝ := (Q + Qᵀ) *ᵥ y + c

lemma mixedIntQuadGradVec_def (Q : Matrix ι ι ℝ) (c y : ι → ℝ) :
    mixedIntQuadGradVec Q c y = (Q + Qᵀ) *ᵥ y + c := rfl

@[simp, grind =] lemma mixedIntQuadGradVec_apply (Q : Matrix ι ι ℝ) (c y : ι → ℝ) (i : ι) :
    mixedIntQuadGradVec Q c y i = ((Q + Qᵀ) *ᵥ y) i + c i := rfl

@[simp] lemma mixedIntQuadGradVec_zero (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    mixedIntQuadGradVec Q c 0 = c := by simp [mixedIntQuadGradVec_def]

@[simp] lemma mixedIntQuadGradVec_zero_mat (c y : ι → ℝ) :
    mixedIntQuadGradVec (0 : Matrix ι ι ℝ) c y = c := by simp [mixedIntQuadGradVec_def]

private lemma dotProduct_symmHalf_comm (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y) = y ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) := by
  have htr (M : Matrix ι ι ℝ) : x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [htr Q, ← htr Qᵀ, transpose_transpose]; ring

private lemma dotProduct_symmHalf_self (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
  have htr : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, htr]; ring

/-- Second-order increment identity for `mixedIntQuadObj` with arbitrary `Q`. -/
theorem mixedIntQuadObj_add_eq_gradVec (Q : Matrix ι ι ℝ) (c y d : ι → ℝ) :
    mixedIntQuadObj Q c (y + d) =
      mixedIntQuadObj Q c y + mixedIntQuadGradVec Q c y ⬝ᵥ d + d ⬝ᵥ (Q *ᵥ d) := by
  have htr2 : y ⬝ᵥ (Q *ᵥ d) = (Qᵀ *ᵥ y) ⬝ᵥ d := by rw [dotProduct_mulVec, ← mulVec_transpose]
  have htr3 : d ⬝ᵥ (Q *ᵥ y) = (Q *ᵥ y) ⬝ᵥ d := dotProduct_comm _ _
  rw [mixedIntQuadObj_def, mixedIntQuadObj_def, mixedIntQuadGradVec_def, mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_add, add_dotProduct, add_mulVec, add_dotProduct,
    htr2, htr3]; ring

/-- Joint continuity of `(c, y) ↦ mixedIntQuadGradVec Q c y`. -/
theorem continuous_mixedIntQuadGradVec_uncurry (Q : Matrix ι ι ℝ) :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ mixedIntQuadGradVec Q p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_; simp only [mixedIntQuadGradVec_apply, mulVec, dotProduct]
  exact (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
    ((continuous_apply i).comp continuous_fst)

private lemma dotProduct_mulVec_add (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (x + y) ⬝ᵥ (Q *ᵥ (x + y)) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y)) + y ⬝ᵥ (Q *ᵥ y) := by
  have h := mixedIntQuadObj_add_eq_gradVec Q 0 x y
  simp only [mixedIntQuadObj_zero_lin, mixedIntQuadGradVec_def, add_zero] at h
  have h2 (u v : ι → ℝ) : u ⬝ᵥ ((Q + Qᵀ) *ᵥ v) = 2 * (u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ v)) := by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
  rw [h, dotProduct_comm ((Q + Qᵀ) *ᵥ x) y, h2, dotProduct_symmHalf_comm]

private lemma quad_sum_eq_zero_of_pairwise_symmHalf_orth (Q : Matrix ι ι ℝ)
    (Z : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ)
    (hZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0) :
    (∑ z ∈ Z, w z • z) ⬝ᵥ (Q *ᵥ (∑ z ∈ Z, w z • z)) = 0 := by
  rw [← dotProduct_symmHalf_self, mulVec_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun z₁ hz₁ ↦ ?_; rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun z₂ hz₂ ↦ ?_
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hZ z₁ hz₁ z₂ hz₂]; simp

private lemma add_smul_mem_halfspacePolyhedron {M : Matrix κ ι ℝ} {η : κ → ℝ} {y d : ι → ℝ}
    (hy : y ∈ M.halfspacePolyhedron η) (hd : d ∈ M.halfspacePolyhedron 0) {t : ℝ} (ht : 0 ≤ t) :
    y + t • d ∈ M.halfspacePolyhedron η := fun i ↦ by
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hyi : (M *ᵥ y) i ≤ η i := hy i
  linarith [mul_nonpos_of_nonneg_of_nonpos ht (hd i)]

private lemma dotProduct_symmHalf_nonneg_of_copositive {Q : Matrix ι ι ℝ} {M : Matrix κ ι ℝ}
    (hcopos : ∀ d : ι → ℝ, M *ᵥ d ≤ 0 → 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {u z : ι → ℝ} (hu : M *ᵥ u ≤ 0) (hz : M *ᵥ z ≤ 0) (hzQ : z ⬝ᵥ (Q *ᵥ z) = 0) :
    0 ≤ u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z) := by
  by_contra hneg; push Not at hneg
  set b : ℝ := -(u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z)); have hb : 0 < b := neg_pos.mpr hneg
  let t : ℝ := (|u ⬝ᵥ (Q *ᵥ u)| + 1) / (2 * b)
  have hnn := hcopos (u + t • z)
    (add_smul_mem_halfspacePolyhedron hu hz (div_pos (by positivity) (by positivity)).le)
  rw [dotProduct_mulVec_add, mulVec_smul, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hzQ, mul_zero, mul_zero,
    add_zero] at hnn
  have hcancel : 2 * (t * (u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z))) = -(|u ⬝ᵥ (Q *ᵥ u)| + 1) := by
    rw [show u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z) = -b by dsimp [b]; ring]
    dsimp [t]; field_simp [hb.ne']
  linarith [le_abs_self (u ⬝ᵥ (Q *ᵥ u))]

/-- If `(c, η) ∈ mixedIntQuadDom Q A ∅`, then `Q` is copositive on `A.halfspacePolyhedron 0`. -/
theorem dotProduct_mulVec_nonneg_of_mem_mixedIntQuadDom_empty {Q : Matrix ι ι ℝ}
    {A : Matrix κ ι ℝ} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A ∅)
    {d : ι → ℝ} (hd : d ∈ A.halfspacePolyhedron 0) : 0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
  obtain ⟨⟨y, hy⟩, B, hB⟩ := hdom
  by_contra hneg; push Not at hneg
  set a : ℝ := -(d ⬝ᵥ (Q *ᵥ d)); have ha : 0 < a := neg_pos.mpr hneg
  let g : ℝ := mixedIntQuadGradVec Q c y ⬝ᵥ d
  let t : ℝ := max 1 ((|g| + |mixedIntQuadObj Q c y| + |B| + 1) / a)
  have ht_ge1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have hge := hB ⟨y + t • d, mem_mixedIntFeasibleSet_iff.mpr
    ⟨add_smul_mem_halfspacePolyhedron hy.1 hd ht_pos.le, fun _ h ↦ h.elim⟩, rfl⟩
  rw [mixedIntQuadObj_add_eq_gradVec, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hge
  have hta_sq : t * (|g| + |mixedIntQuadObj Q c y| + |B| + 1) ≤ t * (t * a) :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp (le_max_right _ _)) ht_pos.le
  have hle_t : |g| * t + |mixedIntQuadObj Q c y| + |B| + 1 ≤
      t * (|g| + |mixedIntQuadObj Q c y| + |B| + 1) := by
    nlinarith [abs_nonneg (mixedIntQuadObj Q c y), abs_nonneg B]
  have hgt_g : g * t ≤ |g| * t := mul_le_mul_of_nonneg_right (le_abs_self g) ht_pos.le
  rw [show d ⬝ᵥ (Q *ᵥ d) = -a by dsimp [a]; ring] at hge
  dsimp only [g] at hgt_g hle_t hta_sq; linarith [le_abs_self (mixedIntQuadObj Q c y), neg_abs_le B]

/-- If `(c, η) ∈ mixedIntQuadDom Q A ∅`, `y ∈ A.halfspacePolyhedron η`, and
`d ∈ A.halfspacePolyhedron 0` has `d ⬝ᵥ (Q *ᵥ d) = 0`, then
`0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ d`. -/
theorem dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty {Q : Matrix ι ι ℝ}
    {A : Matrix κ ι ℝ} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A ∅)
    {y : ι → ℝ} (hy : y ∈ A.halfspacePolyhedron η) {d : ι → ℝ} (hd : d ∈ A.halfspacePolyhedron 0)
    (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0) : 0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ d := by
  obtain ⟨_, B, hB⟩ := hdom
  by_contra hneg; push Not at hneg
  set b : ℝ := -(mixedIntQuadGradVec Q c y ⬝ᵥ d); have hb : 0 < b := neg_pos.mpr hneg
  let t : ℝ := (|mixedIntQuadObj Q c y - B| + 1) / b
  have hge := hB ⟨y + t • d, mem_mixedIntFeasibleSet_iff.mpr
    ⟨add_smul_mem_halfspacePolyhedron hy hd (div_pos (by positivity) hb).le, fun _ h ↦ h.elim⟩, rfl⟩
  rw [mixedIntQuadObj_add_eq_gradVec, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hdQ, mul_zero, mul_zero,
    add_zero] at hge
  have htb : t * (mixedIntQuadGradVec Q c y ⬝ᵥ d) = -(|mixedIntQuadObj Q c y - B| + 1) := by
    rw [show mixedIntQuadGradVec Q c y ⬝ᵥ d = -b by dsimp [b]; ring]; dsimp [t]; field_simp [hb.ne']
  linarith [le_abs_self (mixedIntQuadObj Q c y - B)]

private lemma abs_apply_le_norm (x : ι → ℝ) (j : ι) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x j

private lemma norm_mixedIntQuadGradVec_le_of_norm_le (Q : Matrix ι ι ℝ) {c q : ι → ℝ} {Rc Rq : ℝ}
    (hRc : 0 ≤ Rc) (hRq : 0 ≤ Rq) (hc : ‖c‖ ≤ Rc) (hq : ‖q‖ ≤ Rq) :
    ‖mixedIntQuadGradVec Q c q‖ ≤ (∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + Rc := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hRq) hRc)).mpr fun i ↦ ?_
  rw [mixedIntQuadGradVec_apply, Real.norm_eq_abs]
  have hrow : |((Q + Qᵀ) *ᵥ q) i| ≤ (∑ j : ι, |(Q + Qᵀ) i j|) * Rq := by
    simp only [mulVec, dotProduct]
    calc |∑ j : ι, (Q + Qᵀ) i j * q j|
        ≤ ∑ j : ι, |(Q + Qᵀ) i j * q j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, |(Q + Qᵀ) i j| * Rq := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_apply_le_norm q j).trans hq)
            (abs_nonneg _)
      _ = (∑ j : ι, |(Q + Qᵀ) i j|) * Rq := (Finset.sum_mul _ _ Rq).symm
  have hall : ∑ j : ι, |(Q + Qᵀ) i j| ≤ ∑ i' : ι, ∑ j : ι, |(Q + Qᵀ) i' j| :=
    Finset.single_le_sum (f := fun i' : ι ↦ ∑ j : ι, |(Q + Qᵀ) i' j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact ((abs_add_le _ _).trans (add_le_add hrow ((abs_apply_le_norm c i).trans hc))).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hall hRq) _)

private lemma quad_add_grad_lower_bound (Q : Matrix ι ι ℝ) {c q p : ι → ℝ} {Rc Rq γ : ℝ}
    (hRc : 0 ≤ Rc) (hRq : 0 ≤ Rq) (hc : ‖c‖ ≤ Rc) (hq : ‖q‖ ≤ Rq)
    (hp_Q : γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p)) :
    -((∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 + (Fintype.card ι : ℝ) * Rc * Rq) +
      (γ * ‖p‖ ^ 2 -
        (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + Rc) * ‖p‖) ≤
      mixedIntQuadObj Q c (q + p) := by
  have hgrad_le := norm_mixedIntQuadGradVec_le_of_norm_le Q hRc hRq hc hq
  have hq_c (j : ι) : |q j| ≤ Rq := (abs_apply_le_norm q j).trans hq
  have hc_c (j : ι) : |c j| ≤ Rc := (abs_apply_le_norm c j).trans hc
  have hq_quad : |q ⬝ᵥ (Q *ᵥ q)| ≤ (∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 := by
    simp only [dotProduct, mulVec]
    calc |∑ i : ι, q i * ∑ j : ι, Q i j * q j|
        ≤ ∑ i : ι, |q i * ∑ j : ι, Q i j * q j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, Rq * ((∑ j : ι, |Q i j|) * Rq) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; refine mul_le_mul (hq_c i) ?_ (abs_nonneg _) hRq
          calc |∑ j : ι, Q i j * q j| ≤ ∑ j : ι, |Q i j * q j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : ι, |Q i j| * Rq := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_c j) (abs_nonneg _)
            _ = (∑ j : ι, |Q i j|) * Rq := (Finset.sum_mul _ _ Rq).symm
      _ = (∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 := by
          simp_rw [← mul_assoc, mul_comm Rq _, mul_assoc, ← sq, ← Finset.sum_mul]
  have hq_lin : |c ⬝ᵥ q| ≤ (Fintype.card ι : ℝ) * Rc * Rq := by
    simp only [dotProduct]
    calc |∑ i : ι, c i * q i| ≤ ∑ i : ι, |c i * q i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, Rc * Rq := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hc_c i) (hq_c i) (abs_nonneg _) hRc
      _ = (Fintype.card ι : ℝ) * Rc * Rq := by simp [mul_assoc]
  have hcs : |mixedIntQuadGradVec Q c q ⬝ᵥ p| ≤
      (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + Rc) * ‖p‖ := by
    have h1 : |mixedIntQuadGradVec Q c q ⬝ᵥ p| ≤
        (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c q‖ * ‖p‖ := by
      simp only [dotProduct]
      calc |∑ i : ι, mixedIntQuadGradVec Q c q i * p i|
          ≤ ∑ i : ι, |mixedIntQuadGradVec Q c q i * p i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, ‖mixedIntQuadGradVec Q c q‖ * ‖p‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (abs_apply_le_norm _ i) (abs_apply_le_norm p i)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card ι : ℝ) * ‖mixedIntQuadGradVec Q c q‖ * ‖p‖ := by simp [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad_le (Nat.cast_nonneg _)) (norm_nonneg _))
  rw [mixedIntQuadObj_add_eq_gradVec, mixedIntQuadObj_def]
  linarith [neg_abs_le (q ⬝ᵥ (Q *ᵥ q)), neg_abs_le (c ⬝ᵥ q),
    neg_abs_le (mixedIntQuadGradVec Q c q ⬝ᵥ p)]

end QuadraticAlgebra

section RecessionConeDecomposition

variable {ι : Type*} [Fintype ι]

/-- **Coercivity on strictly copositive polyhedral cones**: if `d ⬝ᵥ (Q *ᵥ d) > 0` for every
nonzero `d ∈ M.halfspacePolyhedron 0`, there exists `γ > 0` with `γ * ‖d‖ ^ 2 ≤ d ⬝ᵥ (Q *ᵥ d)`. -/
theorem exists_pos_mul_norm_sq_le_of_recession_pos {κ : Type*} {Q : Matrix ι ι ℝ}
    {M : Matrix κ ι ℝ} (hpos : ∀ d ∈ M.halfspacePolyhedron 0, d ≠ 0 → 0 < d ⬝ᵥ (Q *ᵥ d)) :
    ∃ γ > 0, ∀ d ∈ M.halfspacePolyhedron 0, γ * ‖d‖ ^ 2 ≤ d ⬝ᵥ (Q *ᵥ d) := by
  let S : Set (ι → ℝ) := M.halfspacePolyhedron 0 ∩ Metric.sphere (0 : ι → ℝ) 1
  have hunit {d : ι → ℝ} (hd : d ∈ M.halfspacePolyhedron 0) (hd0 : d ≠ 0) : ‖d‖⁻¹ • d ∈ S := by
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    exact ⟨fun i ↦ by rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; exact
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdn.le) (hd i),
      by rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hdn.ne']⟩
  by_cases hS : S.Nonempty
  · have hcont : Continuous fun d : ι → ℝ ↦ d ⬝ᵥ (Q *ᵥ d) := by
      simpa [show (fun d : ι → ℝ ↦ d ⬝ᵥ (Q *ᵥ d)) = mixedIntQuadObj Q 0 by
        ext; simp [mixedIntQuadObj_def]] using continuous_mixedIntQuadObj Q 0
    obtain ⟨u, huS, humin⟩ := ((isCompact_sphere (0 : ι → ℝ) 1).inter_left
      (M.isClosed_halfspacePolyhedron 0)).exists_isMinOn hS hcont.continuousOn
    refine ⟨u ⬝ᵥ (Q *ᵥ u), hpos u huS.1 (fun h0 ↦ by simpa [h0] using huS.2), fun d hd ↦ ?_⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hle : u ⬝ᵥ (Q *ᵥ u) ≤ (‖d‖⁻¹ • d) ⬝ᵥ (Q *ᵥ (‖d‖⁻¹ • d)) := humin (hunit hd hd0)
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d‖)
      rwa [show (‖d‖⁻¹ * (‖d‖⁻¹ * (d ⬝ᵥ (Q *ᵥ d)))) * ‖d‖ ^ 2 = d ⬝ᵥ (Q *ᵥ d) by
        field_simp [hdn.ne']] at hmul
  · refine ⟨1, zero_lt_one, fun d hd ↦ ?_⟩
    by_cases hd0 : d = 0; · simp [hd0]
    · exact (hS ⟨_, hunit hd hd0⟩).elim

private lemma coerc_add_zero_ray_pair {κ : Type*} {Q : Matrix ι ι ℝ} {M : Matrix κ ι ℝ}
    (hcopos : ∀ d : ι → ℝ, M *ᵥ d ≤ 0 → 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {z₁ z₀ : ι → ℝ}
    (hz₁_M : M *ᵥ z₁ ≤ 0) (hz₁_Q : z₁ ⬝ᵥ (Q *ᵥ z₁) = 0)
    (hz₀_M : M *ᵥ z₀ ≤ 0) (hz₀_Q : z₀ ⬝ᵥ (Q *ᵥ z₀) = 0)
    (hcross : 0 < z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₀)) :
    ∃ γ > 0, ∀ (p : ι → ℝ) (a : ℝ), M *ᵥ p ≤ 0 → γ₀ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) → 0 ≤ a →
      γ * ‖p + a • (z₁ + z₀)‖ ^ 2 ≤ (p + a • (z₁ + z₀)) ⬝ᵥ (Q *ᵥ (p + a • (z₁ + z₀))) := by
  set w : ι → ℝ := z₁ + z₀
  have hw_Q : w ⬝ᵥ (Q *ᵥ w) = 2 * (z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₀)) := by
    rw [show w = z₁ + z₀ from rfl, dotProduct_mulVec_add, hz₁_Q, hz₀_Q, zero_add, add_zero]
  have hw_Q_pos : 0 < w ⬝ᵥ (Q *ᵥ w) := by linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, mulVec_zero, dotProduct_zero] at hw_Q_pos; linarith
  have hwn_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  let γ : ℝ := (1 / 2 : ℝ) * min γ₀ (w ⬝ᵥ (Q *ᵥ w) / ‖w‖ ^ 2)
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (lt_min hγ₀ (div_pos hw_Q_pos hwn_pos))
  refine ⟨γ, hγ_pos, fun p a hp_M hp_Q ha ↦ ?_⟩
  have hpw_nn : 0 ≤ p ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ w) := by
    rw [show w = z₁ + z₀ from rfl, mulVec_add, dotProduct_add]
    exact add_nonneg (dotProduct_symmHalf_nonneg_of_copositive hcopos hp_M hz₁_M hz₁_Q)
      (dotProduct_symmHalf_nonneg_of_copositive hcopos hp_M hz₀_M hz₀_Q)
  have hquad_ge : p ⬝ᵥ (Q *ᵥ p) + a ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) ≤
      (p + a • w) ⬝ᵥ (Q *ᵥ (p + a • w)) := by
    have hexp := dotProduct_mulVec_add Q p (a • w)
    rw [mulVec_smul, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hexp
    have hcross_nn : 0 ≤ 2 * (a * (p ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ w))) :=
      mul_nonneg (by norm_num) (mul_nonneg ha hpw_nn)
    nlinarith
  have hnorm_sq : ‖p + a • w‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * (a ^ 2 * ‖w‖ ^ 2) := by
    have htri : ‖p + a • w‖ ≤ ‖p‖ + a * ‖w‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ha])
    have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htri
    nlinarith [sq_nonneg (‖p‖ - a * ‖w‖)]
  have hγ1 : 2 * γ ≤ γ₀ := by dsimp [γ]; linarith [min_le_left γ₀ (w ⬝ᵥ (Q *ᵥ w) / ‖w‖ ^ 2)]
  have hγ2 : 2 * γ * ‖w‖ ^ 2 ≤ w ⬝ᵥ (Q *ᵥ w) := (le_div_iff₀ hwn_pos).mp
    (by dsimp [γ]; linarith [min_le_right γ₀ (w ⬝ᵥ (Q *ᵥ w) / ‖w‖ ^ 2)])
  have h1 : γ * ‖p + a • w‖ ^ 2 ≤ 2 * γ * ‖p‖ ^ 2 + a ^ 2 * (2 * γ * ‖w‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hnorm_sq hγ_pos.le).trans_eq (by ring)
  exact h1.trans ((add_le_add ((mul_le_mul_of_nonneg_right hγ1 (sq_nonneg _)).trans hp_Q)
    (mul_le_mul_of_nonneg_left hγ2 (sq_nonneg a))).trans hquad_ge)

/-- **Zero-ray piece extension lemma** (parametric in `VecAdm`): adding `t • z₀` (`t ≥ 0`) to a
`γ₀`-coercive piece `p + ∑ z ∈ Z, β z • z` decomposes into finitely many `γ`-coercive pieces over
pairwise orthogonal zero-ray sets `Z' ∈ L` preserving `VecAdm`. -/
theorem extend_cone_piece_by_zero_ray {κ : Type*} {Q : Matrix ι ι ℝ} {M : Matrix κ ι ℝ}
    {VecAdm : (ι → ℝ) → Prop}
    (hcopos : ∀ d : ι → ℝ, M *ᵥ d ≤ 0 → 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {z₀ : ι → ℝ} (hz₀_M : M *ᵥ z₀ ≤ 0) (hz₀_adm : VecAdm z₀) (hz₀_Q : z₀ ⬝ᵥ (Q *ᵥ z₀) = 0) :
    ∀ (k : ℕ) {γ₀ : ℝ}, 0 < γ₀ → ∀ (Z : Finset (ι → ℝ)), Z.card ≤ k →
      (∀ z ∈ Z, M *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) →
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0) →
      ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
        (∀ Z' ∈ L, (∀ z ∈ Z', M *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
          (∀ z₁ ∈ Z', ∀ z₂ ∈ Z', z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
        ∀ (p : ι → ℝ) (β : (ι → ℝ) → ℝ) (t : ℝ),
          M *ᵥ p ≤ 0 → γ₀ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) → (∀ z ∈ Z, 0 ≤ β z) → 0 ≤ t →
          ∃ Z' ∈ L, ∃ p' : ι → ℝ, ∃ β' : (ι → ℝ) → ℝ,
            M *ᵥ p' ≤ 0 ∧ γ * ‖p'‖ ^ 2 ≤ p' ⬝ᵥ (Q *ᵥ p') ∧ (∀ z ∈ Z', 0 ≤ β' z) ∧
            p + (∑ z ∈ Z, β z • z) + t • z₀ = p' + ∑ z ∈ Z', β' z • z := by
  classical
  intro k; induction k with
  | zero =>
    intro γ₀ hγ₀ Z hcard _ _
    have hZ : Z = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard); subst hZ
    refine ⟨γ₀, [{z₀}], hγ₀, fun Z' hZ' ↦ ?_, fun p _ t hp_M hp_Q _ ht ↦
      ⟨{z₀}, List.mem_singleton.mpr rfl, p, fun _ ↦ t, hp_M, hp_Q, fun _ _ ↦ ht, by simp⟩⟩
    rw [List.mem_singleton.mp hZ']
    exact ⟨fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ ⟨hz₀_M, hz₀_adm, hz₀_Q⟩,
      fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [Finset.mem_singleton.mp hz₁, Finset.mem_singleton.mp hz₂, dotProduct_symmHalf_self]
        exact hz₀_Q⟩
  | succ k ih =>
    intro γ₀ hγ₀ Z hcard hZ_mem hZ_orth
    by_cases horth : ∀ z ∈ Z, z ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₀) = 0
    · refine ⟨γ₀, [insert z₀ Z], hγ₀, fun Z' hZ' ↦ ?_, fun p β t hp_M hp_Q hβ ht ↦ ?_⟩
      · rw [List.mem_singleton.mp hZ']
        refine ⟨fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ ⟨hz₀_M, hz₀_adm, hz₀_Q⟩)
            (hZ_mem z), fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁Z <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂Z
        · rw [dotProduct_symmHalf_self]; exact hz₀_Q
        · rw [dotProduct_symmHalf_comm]; exact horth z₂ hz₂Z
        · exact horth z₁ hz₁Z
        · exact hZ_orth z₁ hz₁Z z₂ hz₂Z
      · let β' : (ι → ℝ) → ℝ := fun z ↦ if z = z₀ then (if z₀ ∈ Z then β z₀ + t else t) else β z
        refine ⟨insert z₀ Z, List.mem_singleton.mpr rfl, p, β', hp_M, hp_Q, fun z hz ↦ ?_, ?_⟩
        · dsimp [β']; split_ifs with h1 h2
          · exact add_nonneg (hβ z₀ h2) ht
          · exact ht
          · exact hβ z (Finset.mem_insert.mp hz |>.resolve_left h1)
        · by_cases hz₀Z : z₀ ∈ Z
          · rw [Finset.insert_eq_of_mem hz₀Z, ← Finset.add_sum_erase Z (fun z ↦ β' z • z) hz₀Z,
              ← Finset.add_sum_erase Z (fun z ↦ β z • z) hz₀Z]
            have hsum_er : ∑ z ∈ Z.erase z₀, β' z • z = ∑ z ∈ Z.erase z₀, β z • z :=
              Finset.sum_congr rfl fun z hz ↦ by simp [β', (Finset.mem_erase.mp hz).1]
            rw [hsum_er]; simp only [β', ↓reduceIte, hz₀Z, add_smul]; abel
          · rw [Finset.sum_insert hz₀Z]
            have hsum_Z : ∑ z ∈ Z, β' z • z = ∑ z ∈ Z, β z • z :=
              Finset.sum_congr rfl fun z hz ↦ by
                simp [β', show z ≠ z₀ from fun heq ↦ hz₀Z (heq ▸ hz)]
            rw [hsum_Z]; simp only [β', ↓reduceIte, hz₀Z]; abel
    · push Not at horth; obtain ⟨z₁, hz₁Z, hne_cross⟩ := horth
      have hpos_cross : 0 < z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₀) :=
        lt_of_le_of_ne (dotProduct_symmHalf_nonneg_of_copositive hcopos
          (hZ_mem z₁ hz₁Z).1 hz₀_M hz₀_Q) (Ne.symm hne_cross)
      obtain ⟨γ₁, hγ₁_pos, hγ₁_coerc⟩ := coerc_add_zero_ray_pair hcopos hγ₀
        (hZ_mem z₁ hz₁Z).1 (hZ_mem z₁ hz₁Z).2.2 hz₀_M hz₀_Q hpos_cross
      let Z₁ : Finset (ι → ℝ) := Z.erase z₁
      have hZ₁_card : Z₁.card ≤ k := by
        have hlt : Z₁.card < Z.card := Finset.card_erase_lt_of_mem hz₁Z; omega
      obtain ⟨γ₂, L₂, hγ₂_pos, hL₂_good, hL₂_ext⟩ := ih hγ₁_pos Z₁ hZ₁_card
        (fun z hz ↦ hZ_mem z (Finset.mem_of_mem_erase hz))
        (fun u hu v hv ↦ hZ_orth u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      have hw_rec : z₁ + z₀ ∈ M.halfspacePolyhedron 0 := fun i ↦ by
        rw [mulVec_add, Pi.add_apply, Pi.zero_apply]
        exact add_nonpos ((hZ_mem z₁ hz₁Z).1 i) (hz₀_M i)
      refine ⟨min γ₁ γ₂, Z :: L₂, lt_min hγ₁_pos hγ₂_pos,
        fun Z' hZ' ↦ (List.mem_cons.mp hZ').elim (fun h ↦ h ▸ ⟨hZ_mem, hZ_orth⟩) (hL₂_good Z'),
        fun p β t hp_M hp_Q hβ ht ↦ ?_⟩
      rcases le_or_gt (β z₁) t with hle | hlt
      · let p₁ : ι → ℝ := p + β z₁ • (z₁ + z₀)
        obtain ⟨Z', hZ'₂, p', β', hp'_M, hp'_Q, hβ', heq⟩ :=
          hL₂_ext p₁ β (t - β z₁) (add_smul_mem_halfspacePolyhedron hp_M hw_rec (hβ z₁ hz₁Z))
            (hγ₁_coerc p (β z₁) hp_M hp_Q (hβ z₁ hz₁Z))
            (fun z hz ↦ hβ z (Finset.mem_of_mem_erase hz)) (sub_nonneg.mpr hle)
        refine ⟨Z', List.mem_cons_of_mem Z hZ'₂, p', β', hp'_M,
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hp'_Q, hβ', ?_⟩
        rw [← heq, (Finset.add_sum_erase Z (fun z ↦ β z • z) hz₁Z).symm]
        dsimp only [p₁]; rw [smul_add, sub_smul]; abel
      · let p₁ : ι → ℝ := p + t • (z₁ + z₀)
        let β' : (ι → ℝ) → ℝ := fun z ↦ if z = z₁ then β z₁ - t else β z
        refine ⟨Z, List.mem_cons_self, p₁, β', add_smul_mem_halfspacePolyhedron hp_M hw_rec ht,
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
            (hγ₁_coerc p t hp_M hp_Q ht), fun z hz ↦ ?_, ?_⟩
        · dsimp [β']; split_ifs; · exact sub_nonneg.mpr hlt.le
          · exact hβ z hz
        · rw [← Finset.add_sum_erase Z (fun z ↦ β z • z) hz₁Z,
            ← Finset.add_sum_erase Z (fun z ↦ β' z • z) hz₁Z]
          have hsum_er : ∑ z ∈ Z.erase z₁, β' z • z = ∑ z ∈ Z.erase z₁, β z • z :=
            Finset.sum_congr rfl fun z hz ↦ by simp [β', (Finset.mem_erase.mp hz).1]
          rw [hsum_er]; dsimp only [p₁, β']; simp only [↓reduceIte, smul_add, sub_smul]; abel

private lemma extend_cone_list_by_zero_ray {κ : Type*} {Q : Matrix ι ι ℝ} {M : Matrix κ ι ℝ}
    {VecAdm : (ι → ℝ) → Prop} (hcopos : ∀ d : ι → ℝ, M *ᵥ d ≤ 0 → 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {z₀ : ι → ℝ} (hz₀_M : M *ᵥ z₀ ≤ 0) (hz₀_adm : VecAdm z₀) (hz₀_Q : z₀ ⬝ᵥ (Q *ᵥ z₀) = 0)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (L₀ : List (Finset (ι → ℝ)))
    (hL₀_good : ∀ Z ∈ L₀, (∀ z ∈ Z, M *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) :
    ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
      (∀ Z' ∈ L, (∀ z ∈ Z', M *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z', ∀ z₂ ∈ Z', z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ Z ∈ L₀, ∀ (p : ι → ℝ) (β : (ι → ℝ) → ℝ) (t : ℝ),
        M *ᵥ p ≤ 0 → γ₀ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) → (∀ z ∈ Z, 0 ≤ β z) → 0 ≤ t →
        ∃ Z' ∈ L, ∃ p' : ι → ℝ, ∃ β' : (ι → ℝ) → ℝ,
          M *ᵥ p' ≤ 0 ∧ γ * ‖p'‖ ^ 2 ≤ p' ⬝ᵥ (Q *ᵥ p') ∧ (∀ z ∈ Z', 0 ≤ β' z) ∧
          p + (∑ z ∈ Z, β z • z) + t • z₀ = p' + ∑ z ∈ Z', β' z • z := by
  induction L₀ with
  | nil => exact ⟨1, [], zero_lt_one, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons Z₀ _ ih =>
    obtain ⟨hZ₀_mem, hZ₀_orth⟩ := hL₀_good Z₀ List.mem_cons_self
    obtain ⟨γ₁, L₁, hγ₁_pos, hL₁_good, hL₁_ext⟩ :=
      extend_cone_piece_by_zero_ray hcopos hz₀_M hz₀_adm hz₀_Q Z₀.card hγ₀ Z₀ le_rfl hZ₀_mem
        hZ₀_orth
    obtain ⟨γ₂, L₂, hγ₂_pos, hL₂_good, hL₂_ext⟩ :=
      ih fun Z hZ ↦ hL₀_good Z (List.mem_cons_of_mem Z₀ hZ)
    refine ⟨min γ₁ γ₂, L₁ ++ L₂, lt_min hγ₁_pos hγ₂_pos,
      fun Z' hZ' ↦ (List.mem_append.mp hZ').elim (hL₁_good Z') (hL₂_good Z'),
      fun Z hZ p β t hp_M hp_Q hβ ht ↦ ?_⟩
    rcases List.mem_cons.mp hZ with rfl | htail
    · obtain ⟨Z', hZ'₁, p', β', hp'_M, hp'_Q, hβ', heq⟩ := hL₁_ext p β t hp_M hp_Q hβ ht
      exact ⟨Z', List.mem_append_left L₂ hZ'₁, p', β', hp'_M,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hp'_Q, hβ', heq⟩
    · obtain ⟨Z', hZ'₂, p', β', hp'_M, hp'_Q, hβ', heq⟩ :=
        hL₂_ext Z htail p β t hp_M hp_Q hβ ht
      exact ⟨Z', List.mem_append_right L₁ hZ'₂, p', β', hp'_M,
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hp'_Q, hβ', heq⟩

private lemma finrank_coneSpan_lt_of_eq_zero {κ₁ κ₂ : Type*}
    (B : Matrix κ₁ ι ℝ) (B₁ : Matrix κ₂ ι ℝ) (φ : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hsub : ∀ d : ι → ℝ, B₁ *ᵥ d ≤ 0 → B *ᵥ d ≤ 0) (heq0 : ∀ d : ι → ℝ, B₁ *ᵥ d ≤ 0 → φ d = 0)
    {z₀ : ι → ℝ} (hz₀_B : B *ᵥ z₀ ≤ 0) (hz₀_ne : φ z₀ ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {d : ι → ℝ | B₁ *ᵥ d ≤ 0}) <
      Module.finrank ℝ (Submodule.span ℝ {d : ι → ℝ | B *ᵥ d ≤ 0}) := by
  have hker : Submodule.span ℝ {d : ι → ℝ | B₁ *ᵥ d ≤ 0} ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun d hd ↦ heq0 d hd
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (Submodule.span_mono fun d hd ↦ hsub d hd)
      fun heq ↦ hz₀_ne (hker (heq ▸ Submodule.subset_span hz₀_B)))

private lemma dotProduct_self_pos_of_ne_zero {z₀ : ι → ℝ} (hz₀_ne : z₀ ≠ 0) : 0 < z₀ ⬝ᵥ z₀ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz₀_ne
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (f := fun j : ι ↦ z₀ j * z₀ j) (fun j _ ↦ mul_self_nonneg (z₀ j))
      (Finset.mem_univ i))

private lemma exists_lineality_cone_decomp_of_ih {κ : Type*} {Q : Matrix ι ι ℝ}
    {VecAdm : (ι → ℝ) → Prop} {B : Matrix κ ι ℝ}
    (hB_copos : ∀ d : ι → ℝ, B *ᵥ d ≤ 0 → 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {z₀ : ι → ℝ} (hz₀_B : B *ᵥ z₀ ≤ 0) (hline : B *ᵥ (-z₀) ≤ 0)
    (hz₀_adm : VecAdm z₀) (hz₀_neg_adm : VecAdm (-z₀))
    (hz₀_ne : z₀ ≠ 0) (hz₀_Q : z₀ ⬝ᵥ (Q *ᵥ z₀) = 0)
    {γ₁ : ℝ} {L₁ : List (Finset (ι → ℝ))} (hγ₁_pos : 0 < γ₁)
    (hL₁_B : ∀ Z ∈ L₁, (∀ z ∈ Z, B *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0))
    (hL₁_decomp : ∀ d : ι → ℝ, B *ᵥ d ≤ 0 → z₀ ⬝ᵥ d = 0 →
      ∃ Z ∈ L₁, ∃ p : ι → ℝ, ∃ β : (ι → ℝ) → ℝ, B *ᵥ p ≤ 0 ∧ γ₁ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧
        (∀ z ∈ Z, 0 ≤ β z) ∧ d = p + ∑ z ∈ Z, β z • z) :
    ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
      (∀ Z ∈ L, (∀ z ∈ Z, B *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ d : ι → ℝ, B *ᵥ d ≤ 0 → ∃ Z ∈ L, ∃ p : ι → ℝ, ∃ β : (ι → ℝ) → ℝ,
        B *ᵥ p ≤ 0 ∧ γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧
        (∀ z ∈ Z, 0 ≤ β z) ∧ d = p + ∑ z ∈ Z, β z • z := by
  have hz₀_dot_pos : 0 < z₀ ⬝ᵥ z₀ := dotProduct_self_pos_of_ne_zero hz₀_ne
  obtain ⟨γ₂, L₂, hγ₂_pos, hL₂_good, hL₂_ext⟩ :=
    extend_cone_list_by_zero_ray hB_copos hz₀_B hz₀_adm hz₀_Q hγ₁_pos L₁ hL₁_B
  have hz₀_neg_Q : (-z₀) ⬝ᵥ (Q *ᵥ (-z₀)) = 0 := by
    rw [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hz₀_Q]
  obtain ⟨γ₃, L₃, hγ₃_pos, hL₃_good, hL₃_ext⟩ :=
    extend_cone_list_by_zero_ray hB_copos hline hz₀_neg_adm hz₀_neg_Q hγ₁_pos L₁ hL₁_B
  refine ⟨min γ₂ γ₃, L₂ ++ L₃, lt_min hγ₂_pos hγ₃_pos,
    fun Z hZ ↦ (List.mem_append.mp hZ).elim (hL₂_good Z) (hL₃_good Z), fun d hd ↦ ?_⟩
  let α : ℝ := (z₀ ⬝ᵥ d) / (z₀ ⬝ᵥ z₀)
  let d₁ : ι → ℝ := d - α • z₀
  have hz₀_Beq0 : B *ᵥ z₀ = 0 := funext fun i ↦ by
    have h1 : (B *ᵥ z₀) i ≤ 0 := hz₀_B i; have h2 : (B *ᵥ (-z₀)) i ≤ 0 := hline i
    rw [mulVec_neg, Pi.neg_apply] at h2; rw [Pi.zero_apply]; linarith
  have hd₁_B : B *ᵥ d₁ ≤ 0 := fun i ↦ by
    rw [mulVec_sub, mulVec_smul, hz₀_Beq0, smul_zero, sub_zero]; exact hd i
  have hd₁_orth : z₀ ⬝ᵥ d₁ = 0 := by
    dsimp [d₁, α]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hz₀_dot_pos.ne', sub_self]
  obtain ⟨Z₁, hZ₁, p₁, β₁, hp₁_B, hp₁_Q, hβ₁, hd₁_eq⟩ := hL₁_decomp d₁ hd₁_B hd₁_orth
  rcases le_or_gt 0 α with hα_nn | hα_neg
  · obtain ⟨Z', hZ'₂, p', β', hp'_B, hp'_Q, hβ', heq⟩ :=
      hL₂_ext Z₁ hZ₁ p₁ β₁ α hp₁_B hp₁_Q hβ₁ hα_nn
    refine ⟨Z', List.mem_append_left L₃ hZ'₂, p', β', hp'_B,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hp'_Q, hβ', ?_⟩
    calc d = d₁ + α • z₀ := (sub_add_cancel d (α • z₀)).symm
      _ = p' + ∑ z ∈ Z', β' z • z := by rw [hd₁_eq, heq]
  · obtain ⟨Z', hZ'₃, p', β', hp'_B, hp'_Q, hβ', heq⟩ :=
      hL₃_ext Z₁ hZ₁ p₁ β₁ (-α) hp₁_B hp₁_Q hβ₁ (neg_nonneg.mpr hα_neg.le)
    refine ⟨Z', List.mem_append_right L₂ hZ'₃, p', β', hp'_B,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hp'_Q, hβ', ?_⟩
    calc d = d₁ + (-α) • (-z₀) := by dsimp [d₁]; rw [smul_neg, neg_smul, neg_neg, sub_add_cancel]
      _ = p' + ∑ z ∈ Z', β' z • z := by rw [hd₁_eq, heq]

private lemma exists_pointed_cone_decomp_of_facet_ih {κ : Type*} [Finite κ] {Q : Matrix ι ι ℝ}
    {VecAdm : (ι → ℝ) → Prop} {B : Matrix κ ι ℝ} {z₀ : ι → ℝ}
    (hz₀_B : B *ᵥ z₀ ≤ 0) (hnline : ¬ B *ᵥ (-z₀) ≤ 0)
    (hfacet_ih : ∀ i : κ, (B *ᵥ z₀) i < 0 →
      ∃ (γ_i : ℝ) (L_i : List (Finset (ι → ℝ))), 0 < γ_i ∧
        (∀ Z ∈ L_i, (∀ z ∈ Z, B *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
          (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
        ∀ (w : ι → ℝ) (t : ℝ), B *ᵥ w ≤ 0 → (B *ᵥ w) i = 0 → 0 ≤ t →
          ∃ Z' ∈ L_i, ∃ p' : ι → ℝ, ∃ β' : (ι → ℝ) → ℝ,
            B *ᵥ p' ≤ 0 ∧ γ_i * ‖p'‖ ^ 2 ≤ p' ⬝ᵥ (Q *ᵥ p') ∧
            (∀ z ∈ Z', 0 ≤ β' z) ∧ w + t • z₀ = p' + ∑ z ∈ Z', β' z • z) :
    ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
      (∀ Z ∈ L, (∀ z ∈ Z, B *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ d : ι → ℝ, B *ᵥ d ≤ 0 → ∃ Z ∈ L, ∃ p : ι → ℝ, ∃ β : (ι → ℝ) → ℝ,
        B *ᵥ p ≤ 0 ∧ γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧
        (∀ z ∈ Z, 0 ≤ β z) ∧ d = p + ∑ z ∈ Z, β z • z := by
  classical
  cases nonempty_fintype κ
  let J : Finset κ := Finset.univ.filter fun j : κ ↦ (B *ᵥ z₀) j < 0
  have hJ_ne : J.Nonempty := by
    by_contra hJ_emp; rw [Finset.not_nonempty_iff_eq_empty] at hJ_emp
    refine hnline fun j ↦ ?_
    have hj0 : (B *ᵥ z₀) j = 0 := by
      by_contra hne0
      exact Finset.notMem_empty j
        (hJ_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hz₀_B j) hne0⟩)
    rw [mulVec_neg, Pi.neg_apply, hj0, neg_zero, Pi.zero_apply]
  have hcomb : ∀ (l : List κ), (∀ i ∈ l, i ∈ J) →
      ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
        (∀ Z ∈ L, (∀ z ∈ Z, B *ᵥ z ≤ 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
          (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
        ∀ i ∈ l, ∀ (w : ι → ℝ) (t : ℝ), B *ᵥ w ≤ 0 → (B *ᵥ w) i = 0 → 0 ≤ t →
          ∃ Z' ∈ L, ∃ p' : ι → ℝ, ∃ β' : (ι → ℝ) → ℝ,
            B *ᵥ p' ≤ 0 ∧ γ * ‖p'‖ ^ 2 ≤ p' ⬝ᵥ (Q *ᵥ p') ∧
            (∀ z ∈ Z', 0 ≤ β' z) ∧ w + t • z₀ = p' + ∑ z ∈ Z', β' z • z := by
    intro l; induction l with
    | nil => exact fun _ ↦ ⟨1, [], zero_lt_one, fun _ h ↦ (List.not_mem_nil h).elim,
        fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons i₀ _ ihl =>
      intro hl
      obtain ⟨γ₁, L₁, hγ₁, hL₁_good, hL₁_ext⟩ :=
        hfacet_ih i₀ (Finset.mem_filter.mp (hl i₀ List.mem_cons_self)).2
      obtain ⟨γ₂, L₂, hγ₂, hL₂_good, hL₂_ext⟩ := ihl fun i hi ↦ hl i (List.mem_cons_of_mem i₀ hi)
      refine ⟨min γ₁ γ₂, L₁ ++ L₂, lt_min hγ₁ hγ₂,
        fun Z hZ ↦ (List.mem_append.mp hZ).elim (hL₁_good Z) (hL₂_good Z),
        fun i hi w t hw_B hw_i ht ↦ ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi_tail
      · obtain ⟨Z', hZ'₁, p', β', hp'_B, hp'_Q, hβ', heq⟩ := hL₁_ext w t hw_B hw_i ht
        exact ⟨Z', List.mem_append_left L₂ hZ'₁, p', β', hp'_B,
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hp'_Q, hβ', heq⟩
      · obtain ⟨Z', hZ'₂, p', β', hp'_B, hp'_Q, hβ', heq⟩ := hL₂_ext i hi_tail w t hw_B hw_i ht
        exact ⟨Z', List.mem_append_right L₁ hZ'₂, p', β', hp'_B,
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hp'_Q, hβ', heq⟩
  obtain ⟨γ, L, hγ_pos, hL_good, hL_facet⟩ := hcomb J.toList fun i hi ↦ Finset.mem_toList.mp hi
  refine ⟨γ, L, hγ_pos, hL_good, fun d hd ↦ ?_⟩
  let τ : κ → ℝ := fun j ↦ (-(B *ᵥ d) j) / (-(B *ᵥ z₀) j)
  obtain ⟨iStar, hiStar_J, hiStar_min⟩ := J.exists_min_image τ hJ_ne
  let tStar : ℝ := τ iStar
  have htStar_nn : 0 ≤ tStar := div_nonneg (neg_nonneg.mpr (hd iStar))
    (neg_pos.mpr (Finset.mem_filter.mp hiStar_J).2).le
  let w : ι → ℝ := d - tStar • z₀
  have hw_B : B *ᵥ w ≤ 0 := fun j ↦ by
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hjJ : j ∈ J
    · linarith [(le_div_iff₀ (neg_pos.mpr (Finset.mem_filter.mp hjJ).2)).mp (hiStar_min j hjJ)]
    · have hj0 : (B *ᵥ z₀) j = 0 := by
        by_contra hne0
        exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hz₀_B j) hne0⟩)
      rw [hj0, mul_zero, sub_zero]; exact hd j
  have hw_iStar : (B *ᵥ w) iStar = 0 := by
    have hden_pos : 0 < -(B *ᵥ z₀) iStar := neg_pos.mpr (Finset.mem_filter.mp hiStar_J).2
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hmul_eq : tStar * (B *ᵥ z₀) iStar = (B *ᵥ d) iStar := by
      dsimp [tStar, τ]
      calc (-(B *ᵥ d) iStar / -(B *ᵥ z₀) iStar) * (B *ᵥ z₀) iStar
          = -((-(B *ᵥ d) iStar / -(B *ᵥ z₀) iStar) * -(B *ᵥ z₀) iStar) := by ring
        _ = (B *ᵥ d) iStar := by rw [div_mul_cancel₀ _ hden_pos.ne', neg_neg]
    linarith
  obtain ⟨Z', hZ', p', β', hp'_B, hp'_Q, hβ', heq⟩ :=
    hL_facet iStar (Finset.mem_toList.mpr hiStar_J) w tStar hw_B hw_iStar htStar_nn
  exact ⟨Z', hZ', p', β', hp'_B, hp'_Q, hβ', by rw [← heq]; dsimp [w]; abel⟩

/-- **Parametric polyhedral recession-cone quadratic decomposition**: given a matrix invariant
`PMat` closed under appending `±v` (for `VecAdm v`) and `-B i`, and a zero-ray oracle `hfind`
producing nonzero `VecAdm` zero-curvature rays whenever strict copositivity fails, every polyhedral
cone `{d | B *ᵥ d ≤ 0}` with `PMat B` and copositive `Q` decomposes into finitely many `γ`-coercive
pieces plus nonnegative combinations of pairwise `((1 / 2) • (Q + Qᵀ))`-orthogonal `VecAdm`
zero-curvature rays. -/
theorem exists_cone_decomp_of_step {Q : Matrix ι ι ℝ} {VecAdm : (ι → ℝ) → Prop}
    (PMat : ∀ {κ : Type}, Matrix κ ι ℝ → Prop)
    (hP_snoc_orth : ∀ {κ : Type} [Finite κ] (B : Matrix κ ι ℝ) (v : ι → ℝ), PMat B → VecAdm v →
      PMat (Matrix.of fun idx : κ ⊕ Bool ↦ match idx with
        | Sum.inl i => B i | Sum.inr true => v | Sum.inr false => -v))
    (hP_snoc_neg : ∀ {κ : Type} [Finite κ] (B : Matrix κ ι ℝ) (i : κ), PMat B →
      PMat (Matrix.of fun idx : κ ⊕ Unit ↦ match idx with
        | Sum.inl j => B j | Sum.inr () => -B i))
    (hfind : ∀ {κ : Type} [Finite κ] (B : Matrix κ ι ℝ), PMat B →
      (∀ d ∈ B.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) →
      (∃ d ∈ B.halfspacePolyhedron 0, d ≠ 0 ∧ d ⬝ᵥ (Q *ᵥ d) = 0) →
      ∃ z₀ ∈ B.halfspacePolyhedron 0, VecAdm z₀ ∧ z₀ ≠ 0 ∧ z₀ ⬝ᵥ (Q *ᵥ z₀) = 0)
    (hAdm_neg : ∀ v, VecAdm v → VecAdm (-v)) :
    ∀ (dimBound : ℕ) {κ : Type} [Finite κ] (B : Matrix κ ι ℝ), PMat B →
      Module.finrank ℝ (Submodule.span ℝ (B.halfspacePolyhedron 0)) ≤ dimBound →
      (∀ d ∈ B.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) →
      ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
        (∀ Z ∈ L, (∀ z ∈ Z, z ∈ B.halfspacePolyhedron 0 ∧ VecAdm z ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
          (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
        ∀ d ∈ B.halfspacePolyhedron 0,
          ∃ Z ∈ L, ∃ p ∈ B.halfspacePolyhedron 0, ∃ β : (ι → ℝ) → ℝ,
            γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧ (∀ z ∈ Z, 0 ≤ β z) ∧ d = p + ∑ z ∈ Z, β z • z := by
  classical
  intro dimBound; induction dimBound with
  | zero =>
    intro κ _ B _ hdim _
    have hbot : Submodule.span ℝ (B.halfspacePolyhedron 0) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hdim)
    refine ⟨1, [∅], zero_lt_one, fun Z hZ ↦ ?_, fun d hd ↦ ?_⟩
    · rw [List.mem_singleton.mp hZ]
      exact ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    · have hd0 : d = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span hd); subst hd0
      exact ⟨∅, List.mem_singleton.mpr rfl, 0, by simp, fun _ ↦ 0, by simp,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  | succ dim' ih =>
    intro κ _ B hPB hdim hB_copos
    cases nonempty_fintype κ
    by_cases hstrict : ∀ u ∈ B.halfspacePolyhedron 0, u ≠ 0 → 0 < u ⬝ᵥ (Q *ᵥ u)
    · obtain ⟨γ, hγ_pos, hγ⟩ := exists_pos_mul_norm_sq_le_of_recession_pos (M := B) hstrict
      refine ⟨γ, [∅], hγ_pos, fun Z hZ ↦ ?_, fun d hd ↦ ⟨∅, List.mem_singleton.mpr rfl, d,
        hd, fun _ ↦ 0, hγ d hd, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩⟩
      rw [List.mem_singleton.mp hZ]
      exact ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    · push Not at hstrict; obtain ⟨d₀, hd₀_B, hd₀_ne, hd₀_le0⟩ := hstrict
      obtain ⟨z₀, hz₀_B, hz₀_adm, hz₀_ne, hz₀_Q⟩ :=
        hfind B hPB hB_copos ⟨d₀, hd₀_B, hd₀_ne, le_antisymm hd₀_le0 (hB_copos d₀ hd₀_B)⟩
      by_cases hline : B *ᵥ (-z₀) ≤ 0
      · let B₁ : Matrix (κ ⊕ Bool) ι ℝ := Matrix.of fun idx ↦ match idx with
          | Sum.inl i => B i | Sum.inr true => z₀ | Sum.inr false => -z₀
        have hB₁_iff (d : ι → ℝ) : B₁ *ᵥ d ≤ 0 ↔ B *ᵥ d ≤ 0 ∧ z₀ ⬝ᵥ d = 0 := by
          rw [Pi.le_def, Pi.le_def]
          simp only [Sum.forall, Bool.forall_bool, B₁, mulVec, of_apply, Pi.zero_apply,
            neg_dotProduct]
          exact ⟨fun ⟨hB, hn, hp⟩ ↦ ⟨hB, by linarith⟩,
            fun ⟨hB, h0⟩ ↦ ⟨hB, by linarith, by linarith⟩⟩
        let φ₀ : (ι → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ z₀ ⬝ᵥ v, map_add' := dotProduct_add z₀
            map_smul' := fun a x ↦ by rw [dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
        have hfin_lt := finrank_coneSpan_lt_of_eq_zero B B₁ φ₀
          (fun d hd ↦ ((hB₁_iff d).mp hd).1) (fun d hd ↦ ((hB₁_iff d).mp hd).2)
          hz₀_B (dotProduct_self_pos_of_ne_zero hz₀_ne).ne'
        obtain ⟨γ₁, L₁, hγ₁_pos, hL₁_good, hL₁_decomp⟩ := ih B₁ (hP_snoc_orth B z₀ hPB hz₀_adm)
          (Nat.lt_succ_iff.mp (hfin_lt.trans_le hdim)) fun d hd ↦ hB_copos d ((hB₁_iff d).mp hd).1
        obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ := exists_lineality_cone_decomp_of_ih hB_copos
          hz₀_B hline hz₀_adm (hAdm_neg z₀ hz₀_adm) hz₀_ne hz₀_Q hγ₁_pos
          (fun Z hZ ↦ ⟨fun z hz ↦ ⟨((hB₁_iff z).mp ((hL₁_good Z hZ).1 z hz).1).1,
            ((hL₁_good Z hZ).1 z hz).2⟩, (hL₁_good Z hZ).2⟩) fun d₁ hd₁_B hd₁_orth ↦ by
            obtain ⟨Z₁, hZ₁, p₁, hp₁_B₁, β₁, hp₁_Q, hβ₁, hd₁_eq⟩ :=
              hL₁_decomp d₁ ((hB₁_iff d₁).mpr ⟨hd₁_B, hd₁_orth⟩)
            exact ⟨Z₁, hZ₁, p₁, β₁, ((hB₁_iff p₁).mp hp₁_B₁).1, hp₁_Q, hβ₁, hd₁_eq⟩
        exact ⟨γ, L, hγ, hL_good, fun d hd ↦ by
          obtain ⟨Z, hZ, p, β, hp_B, hp_Q, hβ, heq⟩ := hL_decomp d hd
          exact ⟨Z, hZ, p, hp_B, β, hp_Q, hβ, heq⟩⟩
      · obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ := exists_pointed_cone_decomp_of_facet_ih
          (VecAdm := VecAdm) hz₀_B hline fun i hi_lt ↦ by
            let Bi : Matrix (κ ⊕ Unit) ι ℝ := Matrix.of fun idx ↦ match idx with
              | Sum.inl j => B j | Sum.inr () => -B i
            have hBi_iff (d : ι → ℝ) : Bi *ᵥ d ≤ 0 ↔ B *ᵥ d ≤ 0 ∧ (B *ᵥ d) i = 0 := by
              rw [Pi.le_def, Pi.le_def]
              simp only [Sum.forall, Unique.forall_iff, Bi, mulVec, of_apply, Pi.zero_apply,
                neg_dotProduct]
              exact ⟨fun ⟨hdB, hn⟩ ↦ ⟨hdB, by linarith [hdB i]⟩, fun ⟨hdB, h0⟩ ↦ ⟨hdB, by linarith⟩⟩
            let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
              { toFun := fun v ↦ (B *ᵥ v) i
                map_add' := fun x y ↦ by rw [mulVec_add, Pi.add_apply]
                map_smul' := fun a x ↦ by rw [mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
            have hfin_lt := finrank_coneSpan_lt_of_eq_zero B Bi φ
              (fun d hd ↦ ((hBi_iff d).mp hd).1) (fun d hd ↦ ((hBi_iff d).mp hd).2) hz₀_B hi_lt.ne
            obtain ⟨γ₀, L₀, hγ₀_pos, hL₀_good, hL₀_decomp⟩ := ih Bi (hP_snoc_neg B i hPB)
              (Nat.lt_succ_iff.mp (hfin_lt.trans_le hdim))
              fun d hd ↦ hB_copos d ((hBi_iff d).mp hd).1
            obtain ⟨γ_i, L_i, hγ_i_pos, hL_i_good, hL_i_ext⟩ :=
              extend_cone_list_by_zero_ray hB_copos hz₀_B hz₀_adm hz₀_Q hγ₀_pos L₀ fun Z hZ ↦
                ⟨fun z hz ↦ ⟨((hBi_iff z).mp ((hL₀_good Z hZ).1 z hz).1).1,
                  ((hL₀_good Z hZ).1 z hz).2⟩, (hL₀_good Z hZ).2⟩
            refine ⟨γ_i, L_i, hγ_i_pos, hL_i_good, fun w t hw_B hw_i ht ↦ ?_⟩
            obtain ⟨Z₀, hZ₀, p₀, hp₀_Bi, β₀, hp₀_Q, hβ₀, hw_eq⟩ :=
              hL₀_decomp w ((hBi_iff w).mpr ⟨hw_B, hw_i⟩)
            obtain ⟨Z', hZ', p', β', hp'_B, hp'_Q, hβ', heq⟩ :=
              hL_i_ext Z₀ hZ₀ p₀ β₀ t ((hBi_iff p₀).mp hp₀_Bi).1 hp₀_Q hβ₀ ht
            exact ⟨Z', hZ', p', β', hp'_B, hp'_Q, hβ', by rw [hw_eq, heq]⟩
        exact ⟨γ, L, hγ, hL_good, fun d hd ↦ by
          obtain ⟨Z, hZ, p, β, hp_B, hp_Q, hβ, heq⟩ := hL_decomp d hd
          exact ⟨Z, hZ, p, hp_B, β, hp_Q, hβ, heq⟩⟩

/-- **Real Polyhedral Recession-Cone Quadratic Decomposition**: for arbitrary real matrices
`Q : Matrix ι ι ℝ` and `M : Matrix κ ι ℝ` (`[Fintype ι] [Finite κ]`) copositive on
`M.halfspacePolyhedron 0`, there exist `γ > 0` and a finite list `L` of pairwise
`((1 / 2) • (Q + Qᵀ))`-orthogonal zero-curvature ray sets decomposing every
`d ∈ M.halfspacePolyhedron 0` as `d = p + ∑ z ∈ Z, β z • z` (`Z ∈ L`, `p ∈ M.halfspacePolyhedron 0`,
`γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p)`, `β ≥ 0`). -/
theorem exists_recession_quad_cone_decomp_real {κ : Type*} [Finite κ]
    {Q : Matrix ι ι ℝ} {M : Matrix κ ι ℝ}
    (hcopos : ∀ d : ι → ℝ, M *ᵥ d ≤ 0 → 0 ≤ d ⬝ᵥ (Q *ᵥ d)) :
    ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))), 0 < γ ∧
      (∀ Z ∈ L, (∀ z ∈ Z, z ∈ M.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ d ∈ M.halfspacePolyhedron 0,
        ∃ Z ∈ L, ∃ p ∈ M.halfspacePolyhedron 0, ∃ β : (ι → ℝ) → ℝ,
          γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧ (∀ z ∈ Z, 0 ≤ β z) ∧ d = p + ∑ z ∈ Z, β z • z := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let B₀ : Matrix (Fin m) ι ℝ := M.submatrix e.symm id
  have hB₀_eq : B₀.halfspacePolyhedron 0 = M.halfspacePolyhedron 0 := by
    ext d; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.zero_apply, B₀, mulVec,
      dotProduct, submatrix_apply, id_eq]
    exact ⟨fun h i ↦ by simpa using h (e i), fun h j ↦ h (e.symm j)⟩
  obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ :=
    exists_cone_decomp_of_step (Q := Q) (VecAdm := fun _ ↦ True) (fun _ ↦ True)
      (fun _ _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (fun _ _ _ ⟨d, hd, hne, h0⟩ ↦ ⟨d, hd, trivial, hne, h0⟩) (fun _ _ ↦ trivial)
      (Module.finrank ℝ (Submodule.span ℝ (B₀.halfspacePolyhedron 0))) B₀ trivial le_rfl
      (fun d hd ↦ hcopos d (Matrix.mem_halfspacePolyhedron_iff.mp (hB₀_eq ▸ hd)))
  refine ⟨γ, L, hγ, fun Z hZ ↦ ⟨fun z hz ↦ ?_, (hL_good Z hZ).2⟩, fun d hd ↦ ?_⟩
  · have h := (hL_good Z hZ).1 z hz; exact ⟨hB₀_eq ▸ h.1, h.2.2⟩
  · obtain ⟨Z, hZ, p, hp, β, hpQ, hβ, heq⟩ := hL_decomp d (hB₀_eq.symm ▸ hd)
    exact ⟨Z, hZ, p, hB₀_eq ▸ hp, β, hpQ, hβ, heq⟩

end RecessionConeDecomposition

section ContinuousStability

variable {ι κ : Type*} [Fintype ι]

private noncomputable def maxPieceNormSum (L : List (Finset (ι → ℝ))) : ℝ :=
  L.foldr (fun Z acc ↦ max (∑ z ∈ Z, ‖z‖) acc) 0

private lemma maxPieceNormSum_nonneg (L : List (Finset (ι → ℝ))) : 0 ≤ maxPieceNormSum L := by
  dsimp [maxPieceNormSum]; induction L with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma sum_norm_le_maxPieceNormSum {L : List (Finset (ι → ℝ))} {Z : Finset (ι → ℝ)}
    (hZ : Z ∈ L) : ∑ z ∈ Z, ‖z‖ ≤ maxPieceNormSum L := by
  dsimp [maxPieceNormSum]; induction L with
  | nil => exact (List.not_mem_nil hZ).elim
  | cons Z₀ _ ih =>
    rcases List.mem_cons.mp hZ with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

private lemma exists_union_finset_of_pieces {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    (L : List (Finset (ι → ℝ)))
    (hL : ∀ Z ∈ L, ∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0) :
    ∃ U₀ : Finset (ι → ℝ), (∀ Z ∈ L, Z ⊆ U₀) ∧
      ∀ z ∈ U₀, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0 := by
  classical
  refine ⟨L.foldr (· ∪ ·) ∅, ?_, ?_⟩
  · induction L with
    | nil => intro _ h; exact (List.not_mem_nil h).elim
    | cons Z₀ _ ih =>
      intro Z hZ; rcases List.mem_cons.mp hZ with rfl | hl
      · exact Finset.subset_union_left
      · exact (ih (fun Z' hZ' ↦ hL Z' (List.mem_cons_of_mem Z₀ hZ')) Z hl).trans
          Finset.subset_union_right
  · induction L with
    | nil => intro _ hz; exact (Finset.notMem_empty _ hz).elim
    | cons Z₀ _ ih =>
      intro z hz; rcases Finset.mem_union.mp hz with hz₀ | hzl
      · exact hL Z₀ List.mem_cons_self z hz₀
      · exact ih (fun Z' hZ' ↦ hL Z' (List.mem_cons_of_mem Z₀ hZ')) z hzl

private lemma sum_mem_halfspacePolyhedron_zero (A : Matrix κ ι ℝ) (Z : Finset (ι → ℝ))
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ∀ z ∈ Z, f z ∈ A.halfspacePolyhedron 0) :
    (∑ z ∈ Z, f z) ∈ A.halfspacePolyhedron 0 := fun i ↦ by
  rw [mulVec_sum, Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_nonpos fun z hz ↦ hf z hz i

private lemma add_mem_halfspacePolyhedron_of_zero {A : Matrix κ ι ℝ} {η : κ → ℝ} {x d : ι → ℝ}
    (hx : x ∈ A.halfspacePolyhedron η) (hd : d ∈ A.halfspacePolyhedron 0) :
    x + d ∈ A.halfspacePolyhedron η := by
  simpa using add_smul_mem_halfspacePolyhedron hx hd zero_le_one

private lemma exists_fract_add_natCast_zero_ray_sum {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {Z : Finset (ι → ℝ)}
    (hZ_mem : ∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0)
    {β : (ι → ℝ) → ℝ} (hβ_nn : ∀ z ∈ Z, 0 ≤ β z) :
    ∃ (fVec : ι → ℝ) (mZ : (ι → ℝ) → ℕ),
      fVec ∈ A.halfspacePolyhedron 0 ∧ ‖fVec‖ ≤ ∑ z ∈ Z, ‖z‖ ∧
      ∑ z ∈ Z, β z • z = fVec + ∑ z ∈ Z, (mZ z : ℝ) • z := by
  let mZ : (ι → ℝ) → ℕ := fun z ↦ ⌊β z⌋.toNat
  let fZ : (ι → ℝ) → ℝ := fun z ↦ Int.fract (β z)
  refine ⟨∑ z ∈ Z, fZ z • z, mZ, ?_, ?_, ?_⟩
  · refine sum_mem_halfspacePolyhedron_zero A Z fun z hz i ↦ ?_
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg _) ((hZ_mem z hz).1 i)
  · calc ‖∑ z ∈ Z, fZ z • z‖ ≤ ∑ z ∈ Z, ‖fZ z • z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z, 1 * ‖z‖ := Finset.sum_le_sum fun z _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg z)
      _ = ∑ z ∈ Z, ‖z‖ := by simp
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hm_cast : ((mZ z : ℕ) : ℝ) = (⌊β z⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hβ_nn z hz))
    rw [← add_smul, hm_cast]; congr 1; linarith [Int.floor_add_fract (β z)]

private noncomputable def quadPieceLowerBound (Q : Matrix ι ι ℝ) (c : ι → ℝ) (Rq γ : ℝ) : ℝ :=
  -((∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 + (Fintype.card ι : ℝ) * ‖c‖ * Rq) -
    ((Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + ‖c‖)) ^ 2 / (4 * γ)

private lemma quadPieceLowerBound_le_mixedIntQuadObj_add (Q : Matrix ι ι ℝ) (c q p : ι → ℝ)
    {Rq γ : ℝ} (hRq_nn : 0 ≤ Rq) (hγ_pos : 0 < γ) (hq_norm : ‖q‖ ≤ Rq)
    (hp_Q : γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p)) {Z : Finset (ι → ℝ)}
    (hZ_orth : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)
    (mZ : (ι → ℝ) → ℕ) (hgrad_nn : ∀ z ∈ Z, 0 ≤ mixedIntQuadGradVec Q c (q + p) ⬝ᵥ z) :
    quadPieceLowerBound Q c Rq γ ≤
      mixedIntQuadObj Q c (q + p + ∑ z ∈ Z, (mZ z : ℝ) • z) := by
  let B₁ : ℝ := (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + ‖c‖)
  set u : ι → ℝ := ∑ z ∈ Z, (mZ z : ℝ) • z
  have hu_Q : u ⬝ᵥ (Q *ᵥ u) = 0 :=
    quad_sum_eq_zero_of_pairwise_symmHalf_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth
  have hy_le_x : mixedIntQuadObj Q c (q + p) ≤ mixedIntQuadObj Q c (q + p + u) := by
    have hexp := mixedIntQuadObj_add_eq_gradVec Q c (q + p) u; rw [hu_Q, add_zero] at hexp
    have hsum_nn : 0 ≤ mixedIntQuadGradVec Q c (q + p) ⬝ᵥ u := by
      rw [show u = ∑ z ∈ Z, (mZ z : ℝ) • z from rfl, dotProduct_sum]
      exact Finset.sum_nonneg fun z hz ↦ by
        rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hgrad_nn z hz)
    linarith
  have hlow := quad_add_grad_lower_bound Q (norm_nonneg c) hRq_nn le_rfl hq_norm hp_Q
  have hsq_ge : -(B₁ ^ 2 / (4 * γ)) ≤ γ * ‖p‖ ^ 2 - B₁ * ‖p‖ := by
    have hdiv : 0 ≤ (2 * γ * ‖p‖ - B₁) ^ 2 / (4 * γ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : γ * ‖p‖ ^ 2 - B₁ * ‖p‖ + B₁ ^ 2 / (4 * γ) =
        (2 * γ * ‖p‖ - B₁) ^ 2 / (4 * γ) := by field_simp [hγ_pos.ne']; ring
    linarith
  dsimp only [quadPieceLowerBound]; linarith

private lemma exists_norm_le_of_mixedIntQuadObj_add_le (Q : Matrix ι ι ℝ) {γ Rc Rq : ℝ}
    (hγ : 0 < γ) (hRc : 0 ≤ Rc) (hRq : 0 ≤ Rq) (Ra : ℝ) :
    ∃ R ≥ 0, ∀ (c q p : ι → ℝ), ‖c‖ ≤ Rc → ‖q‖ ≤ Rq → γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) →
      mixedIntQuadObj Q c (q + p) ≤ Ra → ‖q + p‖ ≤ R := by
  let B₀ : ℝ := (∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 + (Fintype.card ι : ℝ) * Rc * Rq
  let B₁ : ℝ := (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + Rc)
  let K : ℝ := max 0 ((Ra + B₀ + B₁ ^ 2 / (2 * γ)) / (γ / 2))
  refine ⟨Rq + Real.sqrt K, add_nonneg hRq (Real.sqrt_nonneg K), fun c q p hc hq hp_Q hle ↦ ?_⟩
  have hlow := quad_add_grad_lower_bound Q hRc hRq hc hq hp_Q
  have hcomp : (γ / 2) * ‖p‖ ^ 2 - B₁ ^ 2 / (2 * γ) ≤ γ * ‖p‖ ^ 2 - B₁ * ‖p‖ := by
    have hsq : 0 ≤ (γ * ‖p‖ - B₁) ^ 2 / (2 * γ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (γ * ‖p‖ ^ 2 - B₁ * ‖p‖) - ((γ / 2) * ‖p‖ ^ 2 - B₁ ^ 2 / (2 * γ)) =
        (γ * ‖p‖ - B₁) ^ 2 / (2 * γ) := by field_simp [hγ.ne']; ring
    linarith
  have hp_sq_le : ‖p‖ ^ 2 ≤ K := ((le_div_iff₀' (half_pos hγ)).mpr (by linarith)).trans
    (le_max_right _ _)
  have hp_le : ‖p‖ ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (norm_nonneg p)]; exact Real.sqrt_le_sqrt hp_sq_le
  exact (norm_add_le q p).trans (add_le_add hq hp_le)

/-- **Uniform bounded-plus-zero-ray sublevel representation (`S = ∅`)** for arbitrary real
matrices `Q` and `A` copositive on `A.halfspacePolyhedron 0`. -/
theorem exists_bounded_add_zero_ray_sum_empty [Fintype κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) :
    ∃ L : List (Finset (ι → ℝ)),
      (∀ Z ∈ L, (∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ {Rc Rη : ℝ}, 0 ≤ Rc → 0 ≤ Rη → ∀ Ra : ℝ,
        ∃ R ≥ 0, ∀ {c : ι → ℝ} {η : κ → ℝ} {a : ℝ},
          (c, η) ∈ mixedIntQuadDom Q A ∅ → ‖c‖ ≤ Rc → ‖η‖ ≤ Rη → a ≤ Ra →
          ∀ x ∈ mixedIntQuadSublevel Q A ∅ c η a,
            ∃ Z ∈ L, ∃ y ∈ A.halfspacePolyhedron η, ∃ mZ : (ι → ℝ) → ℕ,
              ‖y‖ ≤ R ∧ mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x ∧
              x = y + ∑ z ∈ Z, (mZ z : ℝ) • z ∧
              mixedIntQuadObj Q c x = mixedIntQuadObj Q c y +
                ∑ z ∈ Z, (mZ z : ℝ) * (mixedIntQuadGradVec Q c y ⬝ᵥ z) := by
  obtain ⟨γ, L, hγ_pos, hL_good, hL_decomp⟩ :=
    exists_recession_quad_cone_decomp_real (Q := Q) (M := A) hcopos
  obtain ⟨C, hC_pos, hC_decomp⟩ := exists_bounded_add_recession_halfspacePolyhedron A
  refine ⟨L, hL_good, fun {Rc Rη} hRc hRη Ra ↦ ?_⟩
  let Rq : ℝ := C * Rη + maxPieceNormSum L
  obtain ⟨R, hR_nn, hR⟩ := exists_norm_le_of_mixedIntQuadObj_add_le Q hγ_pos hRc
    (add_nonneg (mul_nonneg hC_pos.le hRη) (maxPieceNormSum_nonneg L)) Ra
  refine ⟨R, hR_nn, fun {c η a} hdom hc hη ha x hx ↦ ?_⟩
  have hx_sub := mem_mixedIntQuadSublevel_iff.mp hx
  obtain ⟨p_poly, hp_poly_feas, d, hd_rec, hx_eq, hp_poly_norm⟩ := hC_decomp η x hx_sub.1.1
  obtain ⟨Z, hZ_L, p_coerc, hp_coerc_rec, β, hp_coerc_Q, hβ_nn, hd_eq⟩ := hL_decomp d hd_rec
  obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
  obtain ⟨fVec, mZ, hf_rec, hf_norm, hβ_sum⟩ := exists_fract_add_natCast_zero_ray_sum hZ_mem hβ_nn
  set u : ι → ℝ := ∑ z ∈ Z, (mZ z : ℝ) • z
  let q : ι → ℝ := p_poly + fVec
  let y : ι → ℝ := q + p_coerc
  have hx_yu : x = y + u := by rw [hx_eq, hd_eq, hβ_sum]; dsimp [y, q, u]; abel
  have hu_rec : u ∈ A.halfspacePolyhedron 0 :=
    sum_mem_halfspacePolyhedron_zero A Z fun z hz i ↦ by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ((hZ_mem z hz).1 i)
  have hu_Q : u ⬝ᵥ (Q *ᵥ u) = 0 :=
    quad_sum_eq_zero_of_pairwise_symmHalf_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth
  have hy_feas : y ∈ A.halfspacePolyhedron η := add_mem_halfspacePolyhedron_of_zero
    (add_mem_halfspacePolyhedron_of_zero hp_poly_feas hf_rec) hp_coerc_rec
  have hx_obj_eq : mixedIntQuadObj Q c x =
      mixedIntQuadObj Q c y + ∑ z ∈ Z, (mZ z : ℝ) * (mixedIntQuadGradVec Q c y ⬝ᵥ z) := by
    have hexp := mixedIntQuadObj_add_eq_gradVec Q c y u; rw [hu_Q, add_zero] at hexp
    rw [hx_yu, hexp]; simp only [u, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hy_obj_le : mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x := by
    have hexp := mixedIntQuadObj_add_eq_gradVec Q c y u; rw [hu_Q, add_zero] at hexp
    rw [hx_yu, hexp]
    linarith [dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty hdom hy_feas
      hu_rec hu_Q]
  have hq_norm : ‖q‖ ≤ Rq := (norm_add_le _ _).trans (add_le_add
    (hp_poly_norm.trans (mul_le_mul_of_nonneg_left hη hC_pos.le))
    (hf_norm.trans (sum_norm_le_maxPieceNormSum hZ_L)))
  exact ⟨Z, hZ_L, y, hy_feas, mZ,
    hR c q p_coerc hc hq_norm hp_coerc_Q (hy_obj_le.trans (hx_sub.2.trans ha)), hy_obj_le,
    hx_yu, hx_obj_eq⟩

/-- **Frank–Wolfe continuous indefinite QP attainment (`S = ∅`)**: every
`(c, η) ∈ mixedIntQuadDom Q A ∅` attains its global minimum (`IsLeast`). -/
theorem exists_isLeast_mixedIntQuadObj_empty [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) {c : ι → ℝ} {η : κ → ℝ}
    (hdom : (c, η) ∈ mixedIntQuadDom Q A ∅) :
    ∃ yStar ∈ mixedIntFeasibleSet A ∅ η,
      IsLeast (mixedIntQuadObj Q c '' mixedIntFeasibleSet A ∅ η) (mixedIntQuadObj Q c yStar) := by
  have hne : (A.halfspacePolyhedron η).Nonempty := by
    simpa [mixedIntFeasibleDom_def, mixedIntFeasibleSet_empty] using hdom.1
  have hfun : (fun x ↦ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x) = mixedIntQuadObj Q c :=
    funext fun x ↦ (mixedIntQuadObj_def Q c x).symm
  have hbdd : BddBelow ((fun x ↦ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x) '' A.halfspacePolyhedron η) := by
    rw [hfun, ← mixedIntFeasibleSet_empty]; exact hdom.2
  obtain ⟨yStar, hyStar, hmin⟩ := exists_isMinOn_quad_add_linear_of_bddBelow Q c A η hne hbdd
  have hyFeas : yStar ∈ mixedIntFeasibleSet A ∅ η := by
    simpa [mixedIntFeasibleSet_empty] using hyStar
  refine ⟨yStar, hyFeas, ⟨yStar, hyFeas, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [mixedIntQuadObj_def] using hmin (by simpa [mixedIntFeasibleSet_empty] using hy)

/-- Exact optimal-set nonemptiness equivalence (`S = ∅`). -/
theorem nonempty_mixedIntQuadOptSet_empty_iff [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) {c : ι → ℝ} {η : κ → ℝ} :
    (mixedIntQuadOptSet Q A ∅ c η).Nonempty ↔ (c, η) ∈ mixedIntQuadDom Q A ∅ := by
  refine ⟨fun hne ↦ mem_mixedIntQuadDom_of_epsOptSet_nonempty hne, fun hdom ↦ ?_⟩
  obtain ⟨yStar, hyStar, hleast⟩ := exists_isLeast_mixedIntQuadObj_empty Q A hdom
  exact ⟨yStar, mem_mixedIntQuadOptSet_iff_isLeast.mpr ⟨hyStar, hleast⟩⟩

private lemma mixedIntQuadDom_empty_eq_empty_of_not_copos {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    (hcopos : ¬ ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) :
    mixedIntQuadDom Q A ∅ = ∅ := by
  ext ⟨c, η⟩
  exact ⟨fun hdom ↦ (hcopos fun d hd ↦
    dotProduct_mulVec_nonneg_of_mem_mixedIntQuadDom_empty hdom hd).elim,
    fun h ↦ (Set.notMem_empty _ h).elim⟩

private lemma norm_le_add_one_of_dist_le_one {E : Type*} [SeminormedAddCommGroup E] {x x₀ : E}
    (h : dist x x₀ ≤ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  rw [dist_eq_norm] at h
  have htri := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri; linarith

/-- **Joint upper semicontinuity of `mixedIntQuadVal Q A ∅`** on `mixedIntQuadDom Q A ∅`. -/
theorem upperSemicontinuousOn_mixedIntQuadVal_empty [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    UpperSemicontinuousOn
      (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A ∅ p.1 p.2)
      (mixedIntQuadDom Q A ∅) := by
  cases nonempty_fintype κ
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_hoffman_dist_rhs A
  intro p₀ hp₀; refine upperSemicontinuousWithinAt_iff.mpr fun b hb ↦ ?_
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt (hp₀.1.image _) hb
  have hcont : ContinuousAt (fun p : (ι → ℝ) × (ι → ℝ) ↦ mixedIntQuadObj Q p.1 p.2) (p₀.1, y₀) :=
    (continuous_mixedIntQuadObj_uncurry Q).continuousAt
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds hy₀_lt))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min r (r / C), lt_min hr_pos (div_pos hr_pos hC_pos), fun p hp_dist hp_dom ↦ ?_⟩
  have hc_dist : dist p.1 p₀.1 < r :=
    ((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans_lt (hp_dist.trans_le (min_le_left _ _))
  have hη_dist : dist p.2 p₀.2 < r / C :=
    ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans_lt (hp_dist.trans_le (min_le_right _ _))
  obtain ⟨y, hy, hdy⟩ := hC
    (by simpa [mixedIntFeasibleDom_def, mixedIntFeasibleSet_empty] using hp_dom.1) y₀ hy₀.1
  have hy_dist : dist y y₀ < r := by
    rw [dist_comm]
    have hnorm : ‖p₀.2 - p.2‖ = dist p.2 p₀.2 := by rw [dist_comm, dist_eq_norm]
    calc dist y₀ y ≤ C * ‖p₀.2 - p.2‖ := hdy
      _ = C * dist p.2 p₀.2 := by rw [hnorm]
      _ < C * (r / C) := mul_lt_mul_of_pos_left hη_dist hC_pos
      _ = r := mul_div_cancel₀ _ hC_pos.ne'
  have hpair_dist : dist (p.1, y) (p₀.1, y₀) < r := by
    rw [Prod.dist_eq]; exact max_lt hc_dist hy_dist
  exact (mixedIntQuadVal_le_of_mem hp_dom (by simpa [mixedIntFeasibleSet_empty] using hy)).trans_lt
    (hr_lt hpair_dist)

/-- **Joint lower semicontinuity of `mixedIntQuadVal Q A ∅`** on `mixedIntQuadDom Q A ∅`. -/
theorem lowerSemicontinuousOn_mixedIntQuadVal_empty [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    LowerSemicontinuousOn
      (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A ∅ p.1 p.2)
      (mixedIntQuadDom Q A ∅) := by
  cases nonempty_fintype κ
  by_cases hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)
  · obtain ⟨_, _, hL_ex⟩ := exists_bounded_add_zero_ray_sum_empty (Q := Q) (A := A) hcopos
    intro p₀ hp₀; refine lowerSemicontinuousWithinAt_iff.mpr fun a ha ↦ ?_
    by_contra hnot; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot
    push Not at hnot
    have hex_seq : ∀ k : ℕ, ∃ p ∈ mixedIntQuadDom Q A ∅,
        dist p p₀ < 1 / ((k : ℝ) + 1) ∧ mixedIntQuadVal Q A ∅ p.1 p.2 ≤ a := fun k ↦ by
      obtain ⟨p, hp_dist, hp_dom, hp_le⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨p, hp_dom, hp_dist, hp_le⟩
    choose pk hpk_dom hpk_dist hpk_le using hex_seq
    have hpk_lim : Tendsto pk atTop (𝓝 p₀) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hpk_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨R, _, hR⟩ := hL_ex (by positivity : 0 ≤ ‖p₀.1‖ + 1)
      (by positivity : 0 ≤ ‖p₀.2‖ + 1) (a + 1)
    have hex_y : ∀ k : ℕ, ∃ y ∈ A.halfspacePolyhedron (pk k).2,
        ‖y‖ ≤ R ∧ mixedIntQuadObj Q (pk k).1 y ≤ a + 1 / ((k : ℝ) + 1) := fun k ↦ by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have hle1 : dist (pk k) p₀ ≤ 1 := (hpk_dist k).le.trans h1
      have hc := norm_le_add_one_of_dist_le_one
        (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hle1)
      have hη := norm_le_add_one_of_dist_le_one
        (((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans hle1)
      have hlt : mixedIntQuadVal Q A ∅ (pk k).1 (pk k).2 < a + 1 / ((k : ℝ) + 1) :=
        (hpk_le k).trans_lt (lt_add_of_pos_right a (by positivity))
      obtain ⟨_, ⟨x, hx_feas, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt ((hpk_dom k).1.image _) hlt
      obtain ⟨_, _, y, hy_feas, _, hy_norm, hy_le, _, _⟩ := hR (hpk_dom k) hc hη
        (add_le_add_right h1 a) x ⟨hx_feas, hx_lt.le⟩
      exact ⟨y, hy_feas, hy_norm, hy_le.trans hx_lt.le⟩
    choose yk hyk_feas hyk_norm hyk_obj using hex_y
    obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ :=
      (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq fun k ↦ by
        rw [mem_closedBall_zero_iff]; exact hyk_norm k
    have hc_lim := (continuous_fst.continuousAt.tendsto.comp hpk_lim).comp hφ_mono.tendsto_atTop
    have hη_lim := (continuous_snd.continuousAt.tendsto.comp hpk_lim).comp hφ_mono.tendsto_atTop
    have hyStar_feas : yStar ∈ mixedIntFeasibleSet A ∅ p₀.2 :=
      mem_mixedIntFeasibleSet_iff.mpr ⟨fun i ↦ le_of_tendsto_of_tendsto
        ((continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
          |>.continuousAt.tendsto.comp hy_lim)
        ((continuous_apply i).continuousAt.tendsto.comp hη_lim)
        (Eventually.of_forall fun k ↦ hyk_feas (φ k) i), fun _ h ↦ h.elim⟩
    have hobj_lim : Tendsto (fun k ↦ mixedIntQuadObj Q (pk (φ k)).1 (yk (φ k))) atTop
        (𝓝 (mixedIntQuadObj Q p₀.1 yStar)) :=
      (continuous_mixedIntQuadObj_uncurry Q).continuousAt.tendsto.comp (hc_lim.prodMk_nhds hy_lim)
    have hrhs_lim : Tendsto (fun k ↦ a + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 a) := by
      have h0 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using (tendsto_const_nhds (x := a)).add h0
    have hle_a : mixedIntQuadObj Q p₀.1 yStar ≤ a :=
      le_of_tendsto_of_tendsto hobj_lim hrhs_lim (Eventually.of_forall fun k ↦ hyk_obj (φ k))
    linarith [mixedIntQuadVal_le_of_mem hp₀ hyStar_feas]
  · rw [mixedIntQuadDom_empty_eq_empty_of_not_copos hcopos]
    exact fun _ h ↦ (Set.notMem_empty _ h).elim

/-- **Joint continuity of `mixedIntQuadVal Q A ∅`** on `mixedIntQuadDom Q A ∅`. -/
theorem continuousOn_mixedIntQuadVal_empty [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    ContinuousOn
      (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal Q A ∅ p.1 p.2)
      (mixedIntQuadDom Q A ∅) := fun p hp ↦
  continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr
    ⟨lowerSemicontinuousOn_mixedIntQuadVal_empty Q A p hp,
      upperSemicontinuousOn_mixedIntQuadVal_empty Q A p hp⟩

/-- **Closedness of `mixedIntQuadDom Q A ∅`** for arbitrary real matrices `Q` and `A`. -/
theorem isClosed_mixedIntQuadDom_empty [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    IsClosed (mixedIntQuadDom Q A ∅) := by
  cases nonempty_fintype κ
  by_cases hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)
  · obtain ⟨γ, L, hγ_pos, hL_good, hL_decomp⟩ :=
      exists_recession_quad_cone_decomp_real (Q := Q) (M := A) hcopos
    obtain ⟨U₀, hsub_U₀, hU₀_good⟩ :=
      exists_union_finset_of_pieces L fun Z hZ ↦ (hL_good Z hZ).1
    obtain ⟨C, hC_pos, hC_decomp⟩ := exists_bounded_add_recession_halfspacePolyhedron A
    obtain ⟨Ch, _, hCh⟩ := exists_uniform_hoffman_dist_rhs A
    have hiff (c : ι → ℝ) (η : κ → ℝ) : (c, η) ∈ mixedIntQuadDom Q A ∅ ↔
        η ∈ mixedIntFeasibleDom A ∅ ∧
          ∀ z ∈ U₀, ∀ y ∈ A.halfspacePolyhedron η, 0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ z := by
      refine ⟨fun hdom ↦ ⟨hdom.1, fun z hz y hy ↦
        dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty hdom hy
          (hU₀_good z hz).1 (hU₀_good z hz).2⟩, fun ⟨hη, hgrad⟩ ↦ ⟨hη, ?_⟩⟩
      let Rq : ℝ := C * ‖η‖ + maxPieceNormSum L
      refine ⟨quadPieceLowerBound Q c Rq γ, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p_poly, hp_poly_feas, d, hd_rec, hx_eq, hp_poly_norm⟩ := hC_decomp η x hx.1
      obtain ⟨Z, hZ_L, p_coerc, hp_coerc_rec, β, hp_coerc_Q, hβ_nn, hd_eq⟩ := hL_decomp d hd_rec
      obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
      obtain ⟨fVec, mZ, hf_rec, hf_norm, hβ_sum⟩ :=
        exists_fract_add_natCast_zero_ray_sum hZ_mem hβ_nn
      have hx_yu : x = (p_poly + fVec) + p_coerc + ∑ z ∈ Z, (mZ z : ℝ) • z := by
        rw [hx_eq, hd_eq, hβ_sum]; abel
      have hy_feas : (p_poly + fVec) + p_coerc ∈ A.halfspacePolyhedron η :=
        add_mem_halfspacePolyhedron_of_zero
          (add_mem_halfspacePolyhedron_of_zero hp_poly_feas hf_rec) hp_coerc_rec
      have hq_norm : ‖p_poly + fVec‖ ≤ Rq := (norm_add_le _ _).trans
        (add_le_add hp_poly_norm (hf_norm.trans (sum_norm_le_maxPieceNormSum hZ_L)))
      rw [hx_yu]
      exact quadPieceLowerBound_le_mixedIntQuadObj_add Q c (p_poly + fVec) p_coerc
        (add_nonneg (mul_nonneg hC_pos.le (norm_nonneg η)) (maxPieceNormSum_nonneg L))
        hγ_pos hq_norm hp_coerc_Q hZ_orth mZ fun z hz ↦ hgrad z (hsub_U₀ Z hZ_L hz) _ hy_feas
    rw [← isSeqClosed_iff_isClosed]; intro seq p₀ hmem hlim
    have hη_lim := continuous_snd.continuousAt.tendsto.comp hlim
    have hc_lim := continuous_fst.continuousAt.tendsto.comp hlim
    have hp₀_η : p₀.2 ∈ mixedIntFeasibleDom A ∅ :=
      (isClosed_mixedIntFeasibleDom_empty A).mem_of_tendsto hη_lim
        (Eventually.of_forall fun k ↦ (hmem k).1)
    refine (hiff p₀.1 p₀.2).mpr ⟨hp₀_η, fun z hz y₀ hy₀ ↦ ?_⟩
    have hex_yk : ∀ k : ℕ, ∃ y ∈ A.halfspacePolyhedron (seq k).2,
        dist y₀ y ≤ Ch * ‖p₀.2 - (seq k).2‖ := fun k ↦
      hCh (by simpa [mixedIntFeasibleDom_def, mixedIntFeasibleSet_empty] using (hmem k).1) y₀ hy₀
    choose yk hyk_feas hyk_dist using hex_yk
    have hyk_lim : Tendsto yk atTop (𝓝 y₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hrhs : Tendsto (fun k ↦ Ch * ‖p₀.2 - (seq k).2‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := p₀.2)).sub hη_lim).norm.const_mul Ch
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by rw [dist_comm]; exact hyk_dist k) hrhs
    have hgrad_lim : Tendsto (fun k ↦ mixedIntQuadGradVec Q (seq k).1 (yk k) ⬝ᵥ z) atTop
        (𝓝 (mixedIntQuadGradVec Q p₀.1 y₀ ⬝ᵥ z)) :=
      ((continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const)
        |>.continuousAt.tendsto).comp
        ((continuous_mixedIntQuadGradVec_uncurry Q).continuousAt.tendsto.comp
          (hc_lim.prodMk_nhds hyk_lim))
    exact ge_of_tendsto hgrad_lim (Eventually.of_forall fun k ↦
      ((hiff (seq k).1 (seq k).2).mp (hmem k)).2 z hz (yk k) (hyk_feas k))
  · rw [mixedIntQuadDom_empty_eq_empty_of_not_copos hcopos]; exact isClosed_empty

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have ha_inf : Set.Infinite (f ⁻¹' {a}) := Set.infinite_coe_iff.mp ha
  have hinf : ∀ n : ℕ, ∃ m > n, f m = a := fun n ↦ by
    by_contra hno; push Not at hno
    exact ha_inf ((Set.finite_Iic n).subset fun m hm ↦ by
      by_contra hgt; exact hno m (not_le.mp hgt) hm)
  choose next hnext_gt hnext_eq using hinf; obtain ⟨m₀, hm₀⟩ := ha_inf.nonempty
  let φ : ℕ → ℕ := Nat.rec m₀ fun _ prev ↦ next prev
  refine ⟨a, φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun k ↦ ?_⟩
  cases k with | zero => exact hm₀ | succ k => exact hnext_eq (φ k)

private lemma exists_strictMono_const_on_finset_of_bdd {α : Type*} (Z : Finset α)
    (m : ℕ → α → ℕ) (hbdd : ∀ z ∈ Z, ∃ M : ℕ, ∀ᶠ k in atTop, m k z ≤ M) :
    ∃ (mStar : α → ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, ∀ z ∈ Z, m (φ k) z = mStar z := by
  classical
  choose M hM using fun z : Z ↦ hbdd z.val z.property
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hM)
  let g : ℕ → (z : Z) → Fin (M z + 1) := fun k z ↦
    ⟨m (k + N₀) z.val, Nat.lt_succ_of_le (hN₀ (k + N₀) (Nat.le_add_left N₀ k) z)⟩
  obtain ⟨cStar, ψ, hψ_mono, hcStar⟩ := exists_strictMono_const_of_finite g
  refine ⟨fun z ↦ if hz : z ∈ Z then (cStar ⟨z, hz⟩).val else 0, fun k ↦ ψ k + N₀,
    fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀, fun k z hz ↦ ?_⟩
  simpa [hz, g] using congrArg Fin.val (congrFun (hcStar k) ⟨z, hz⟩)

private lemma exists_mem_sublevel_empty_dist_lt_real {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {c₀ : ι → ℝ} {η₀ : κ → ℝ} {a₀ : ℝ} (hdom₀ : (c₀, η₀) ∈ mixedIntQuadDom Q A ∅)
    {Z : Finset (ι → ℝ)}
    (hZ_mem : ∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ⬝ᵥ (Q *ᵥ z) = 0)
    (hZ_orth : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)
    {ck : ℕ → ι → ℝ} {ηk : ℕ → κ → ℝ} {ak : ℕ → ℝ}
    (hqk_dom : ∀ k, (ck k, ηk k) ∈ mixedIntQuadDom Q A ∅)
    (hc_lim : Tendsto ck atTop (𝓝 c₀)) (hη_lim : Tendsto ηk atTop (𝓝 η₀))
    (ha_lim : Tendsto ak atTop (𝓝 a₀))
    {yk xk : ℕ → ι → ℝ} {yStar : ι → ℝ}
    (hyk_feas : ∀ k, yk k ∈ A.halfspacePolyhedron (ηk k))
    (hy_lim : Tendsto yk atTop (𝓝 yStar))
    {mk : ℕ → (ι → ℝ) → ℕ} (hxk_eq : ∀ k, xk k = yk k + ∑ z ∈ Z, (mk k z : ℝ) • z)
    (hxk_le : ∀ k, mixedIntQuadObj Q (ck k) (xk k) ≤ ak k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₀ : ℕ) (w₀ : ι → ℝ), w₀ ∈ mixedIntQuadSublevel Q A ∅ c₀ η₀ a₀ ∧ dist (xk k₀) w₀ < ε := by
  classical
  have hyStar_feas : yStar ∈ A.halfspacePolyhedron η₀ := fun i ↦ le_of_tendsto_of_tendsto
    ((continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
      |>.continuousAt.tendsto.comp hy_lim)
    ((continuous_apply i).continuousAt.tendsto.comp hη_lim)
    (Eventually.of_forall fun k ↦ hyk_feas k i)
  have hgrad₀_nn : ∀ z ∈ Z, 0 ≤ mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z := fun z hz ↦
    dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty hdom₀ hyStar_feas
      (hZ_mem z hz).1 (hZ_mem z hz).2
  have hobj_y_lim : Tendsto (fun k ↦ mixedIntQuadObj Q (ck k) (yk k)) atTop
      (𝓝 (mixedIntQuadObj Q c₀ yStar)) :=
    (continuous_mixedIntQuadObj_uncurry Q).continuousAt.tendsto.comp (hc_lim.prodMk_nhds hy_lim)
  have hgrad_lim (z : ι → ℝ) : Tendsto (fun k ↦ mixedIntQuadGradVec Q (ck k) (yk k) ⬝ᵥ z) atTop
      (𝓝 (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z)) :=
    (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const)
      |>.continuousAt.tendsto.comp
      ((continuous_mixedIntQuadGradVec_uncurry Q).continuousAt.tendsto.comp
        (hc_lim.prodMk_nhds hy_lim))
  have hadd_obj (c y : ι → ℝ) (mZ : (ι → ℝ) → ℕ) :
      mixedIntQuadObj Q c (y + ∑ z ∈ Z, (mZ z : ℝ) • z) =
        mixedIntQuadObj Q c y + ∑ z ∈ Z, (mZ z : ℝ) * (mixedIntQuadGradVec Q c y ⬝ᵥ z) := by
    rw [mixedIntQuadObj_add_eq_gradVec,
      quad_sum_eq_zero_of_pairwise_symmHalf_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth, add_zero]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  let mkPos : ℕ → (ι → ℝ) → ℕ :=
    fun k z ↦ if 0 < mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z then mk k z else 0
  have hbdd_pos : ∀ z ∈ Z, ∃ M : ℕ, ∀ᶠ k in atTop, mkPos k z ≤ M := fun z hzZ ↦ by
    by_cases hδ_pos : 0 < mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z
    · let δ : ℝ := mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z
      have hev := ((hgrad_lim z).eventually (lt_mem_nhds (half_lt_self hδ_pos))).and
        ((hobj_y_lim.eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))).and
          (ha_lim.eventually (gt_mem_nhds (lt_add_one _))))
      obtain ⟨M, hM⟩ := exists_nat_gt ((a₀ - mixedIntQuadObj Q c₀ yStar + 2) / (δ / 2))
      refine ⟨M, hev.mono fun k ⟨h1, h2, h3⟩ ↦ ?_⟩
      have hterm_nn : ∀ z' ∈ Z,
          0 ≤ (mk k z' : ℝ) * (mixedIntQuadGradVec Q (ck k) (yk k) ⬝ᵥ z') := fun z' hz' ↦
        mul_nonneg (Nat.cast_nonneg _)
          (dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty (hqk_dom k)
            (hyk_feas k) (hZ_mem z' hz').1 (hZ_mem z' hz').2)
      have hsingle : (mk k z : ℝ) * (δ / 2) ≤
          ∑ z' ∈ Z, (mk k z' : ℝ) * (mixedIntQuadGradVec Q (ck k) (yk k) ⬝ᵥ z') :=
        (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)).trans
          (Finset.single_le_sum hterm_nn hzZ)
      have hx_le := hxk_le k; rw [hxk_eq k, hadd_obj] at hx_le
      have hmk_le : mk k z ≤ M :=
        (Nat.cast_lt.mp (((le_div_iff₀ (half_pos hδ_pos)).mpr
          (hsingle.trans (by linarith))).trans_lt hM)).le
      simpa only [mkPos, hδ_pos, ↓reduceIte] using hmk_le
    · exact ⟨0, Eventually.of_forall fun k ↦ by simp [mkPos, hδ_pos]⟩
  obtain ⟨mStar, φ, hφ_mono, hm_const⟩ := exists_strictMono_const_on_finset_of_bdd Z mkPos hbdd_pos
  have hpos_le (k : ℕ) : mixedIntQuadObj Q (ck (φ k)) (yk (φ k)) +
      ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z) ≤ ak (φ k) := by
    have hx_le := hxk_le (φ k); rw [hxk_eq (φ k), hadd_obj] at hx_le
    have hsub : ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z) ≤
        ∑ z ∈ Z, (mk (φ k) z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z) :=
      Finset.sum_le_sum fun z hzZ ↦ mul_le_mul_of_nonneg_right
        (by rw [← hm_const k z hzZ]; dsimp only [mkPos]; split_ifs <;> simp [Nat.cast_nonneg])
        (dotProduct_mixedIntQuadGradVec_nonneg_of_mem_mixedIntQuadDom_empty (hqk_dom (φ k))
          (hyk_feas (φ k)) (hZ_mem z hzZ).1 (hZ_mem z hzZ).2)
    linarith
  have hlhs_lim : Tendsto (fun k ↦ mixedIntQuadObj Q (ck (φ k)) (yk (φ k)) +
      ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q (ck (φ k)) (yk (φ k)) ⬝ᵥ z)) atTop
      (𝓝 (mixedIntQuadObj Q c₀ yStar +
        ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z))) :=
    (hobj_y_lim.comp hφ_mono.tendsto_atTop).add
      (tendsto_finsetSum _ fun z _ ↦ tendsto_const_nhds.mul
        ((hgrad_lim z).comp hφ_mono.tendsto_atTop))
  have hlim_le_a₀ := le_of_tendsto_of_tendsto hlhs_lim (ha_lim.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall hpos_le)
  obtain ⟨j, hj_dist⟩ := (Metric.tendsto_nhds.mp (hy_lim.comp hφ_mono.tendsto_atTop) ε hε).exists
  set u₀ : ι → ℝ := ∑ z ∈ Z, (mk (φ j) z : ℝ) • z
  have hu₀_rec : u₀ ∈ A.halfspacePolyhedron 0 :=
    sum_mem_halfspacePolyhedron_zero A Z fun z hz i ↦ by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ((hZ_mem z hz).1 i)
  refine ⟨φ j, yStar + u₀, mem_mixedIntQuadSublevel_iff.mpr
    ⟨⟨add_mem_halfspacePolyhedron_of_zero hyStar_feas hu₀_rec, fun _ h ↦ h.elim⟩, ?_⟩, ?_⟩
  · have hsum_eq : ∑ z ∈ Z, (mk (φ j) z : ℝ) * (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z) =
        ∑ z ∈ Z, (mStar z : ℝ) * (mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z) :=
      Finset.sum_congr rfl fun z hzZ ↦ by
        by_cases hpos : 0 < mixedIntQuadGradVec Q c₀ yStar ⬝ᵥ z
        · have heq := hm_const j z hzZ; simp only [mkPos, hpos, ↓reduceIte] at heq; rw [heq]
        · rw [le_antisymm (not_lt.mp hpos) (hgrad₀_nn z hzZ), mul_zero, mul_zero]
    rw [show u₀ = ∑ z ∈ Z, (mk (φ j) z : ℝ) • z from rfl, hadd_obj c₀ yStar (mk (φ j)), hsum_eq]
    exact hlim_le_a₀
  · rw [hxk_eq (φ j), show (∑ z ∈ Z, (mk (φ j) z : ℝ) • z) = u₀ from rfl, dist_add_right]
    exact hj_dist

/-- **Pointwise sublevel multifunction upper semicontinuity (`S = ∅`)** at every
`q₀ ∈ mixedIntQuadSublevelDom Q A ∅`. -/
theorem isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_empty [Fintype κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) {q₀ : (ι → ℝ) × (κ → ℝ) × ℝ}
    (hq₀ : q₀ ∈ mixedIntQuadSublevelDom Q A ∅) :
    Dynamics.IsUpperSemicontinuousSetValuedWithinAt
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A ∅ q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A ∅) q₀ := by
  have hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d) :=
    fun d hd ↦ dotProduct_mulVec_nonneg_of_mem_mixedIntQuadDom_empty hq₀.1 hd
  by_contra hnot; rw [Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff] at hnot
  push Not at hnot; obtain ⟨ε, hε, hbad⟩ := hnot
  have hex_seq : ∀ k : ℕ, ∃ q ∈ mixedIntQuadSublevelDom Q A ∅,
      dist q q₀ < 1 / ((k : ℝ) + 1) ∧
      ∃ x ∈ mixedIntQuadSublevel Q A ∅ q.1 q.2.1 q.2.2,
        ∀ w ∈ mixedIntQuadSublevel Q A ∅ q₀.1 q₀.2.1 q₀.2.2, ε ≤ dist x w := fun k ↦ by
    obtain ⟨q, hq_dom, hq_dist, hnsub⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨x, hx_mem, hx_far⟩ := Set.not_subset.mp hnsub
    rw [Metric.mem_thickening_iff] at hx_far; push Not at hx_far
    exact ⟨q, hq_dom, hq_dist, x, hx_mem, hx_far⟩
  choose qk hqk_dom hqk_dist xk hxk_mem hxk_far using hex_seq
  have hqk_lim : Tendsto qk atTop (𝓝 q₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (hqk_dist k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨L, hL_good, hL_ex⟩ := exists_bounded_add_zero_ray_sum_empty (Q := Q) (A := A) hcopos
  obtain ⟨R, _, hR⟩ := hL_ex (by positivity : 0 ≤ ‖q₀.1‖ + 1)
    (by positivity : 0 ≤ ‖q₀.2.1‖ + 1) (q₀.2.2 + 1)
  have hdecomp : ∀ k : ℕ, ∃ Z ∈ L, ∃ y ∈ A.halfspacePolyhedron (qk k).2.1,
      ∃ mZ : (ι → ℝ) → ℕ, ‖y‖ ≤ R ∧ xk k = y + ∑ z ∈ Z, (mZ z : ℝ) • z := fun k ↦ by
    have hle1 : dist (qk k) q₀ ≤ 1 := (hqk_dist k).le.trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    have hsnd : dist (qk k).2 q₀.2 ≤ 1 :=
      ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans hle1
    have hc := norm_le_add_one_of_dist_le_one
      (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hle1)
    have hη := norm_le_add_one_of_dist_le_one
      (((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans hsnd)
    have ha : (qk k).2.2 ≤ q₀.2.2 + 1 := by
      have hd : |(qk k).2.2 - q₀.2.2| ≤ 1 := by
        rw [← Real.dist_eq]; exact ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans hsnd
      linarith [(abs_le.mp hd).2]
    obtain ⟨Z, hZ_L, y, hy_feas, mZ, hy_norm, _, hx_eq, _⟩ :=
      hR (hqk_dom k).1 hc hη ha (xk k) (hxk_mem k)
    exact ⟨Z, hZ_L, y, hy_feas, mZ, hy_norm, hx_eq⟩
  choose Zk hZk_L yk hyk_feas mk hyk_norm hxk_eq using hdecomp
  have : Finite {Z // Z ∈ L} := List.finite_toSet L
  obtain ⟨⟨Z, hZ_L⟩, φ₁, hφ₁_mono, hφ₁_Z⟩ :=
    exists_strictMono_const_of_finite (fun k ↦ (⟨Zk k, hZk_L k⟩ : {Z // Z ∈ L}))
  obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
  obtain ⟨yStar, _, φ₂, hφ₂_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq fun k ↦ by
      rw [mem_closedBall_zero_iff]; exact hyk_norm (φ₁ k)
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hZ_eq (k : ℕ) : Zk (ψ k) = Z := congrArg Subtype.val (hφ₁_Z (φ₂ k))
  have hqψ_lim : Tendsto (fun k ↦ qk (ψ k)) atTop (𝓝 q₀) :=
    hqk_lim.comp (hφ₁_mono.comp hφ₂_mono).tendsto_atTop
  obtain ⟨k₀, w₀, hw₀_mem, hdist_lt⟩ :=
    exists_mem_sublevel_empty_dist_lt_real hq₀.1 hZ_mem hZ_orth
      (ck := fun k ↦ (qk (ψ k)).1) (ηk := fun k ↦ (qk (ψ k)).2.1) (ak := fun k ↦ (qk (ψ k)).2.2)
      (fun k ↦ (hqk_dom (ψ k)).1)
      (continuous_fst.continuousAt.tendsto.comp hqψ_lim)
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hqψ_lim)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hqψ_lim)
      (fun k ↦ hyk_feas (ψ k)) hy_lim (mk := fun k ↦ mk (ψ k))
      (fun k ↦ by simpa only [hZ_eq k] using hxk_eq (ψ k))
      (fun k ↦ (hxk_mem (ψ k)).2) hε
  exact (not_le_of_gt hdist_lt) (hxk_far (ψ k₀) w₀ hw₀_mem)

/-- **Domain-wide sublevel multifunction upper semicontinuity (`S = ∅`)**. -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_empty [Fintype κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun q : (ι → ℝ) × (κ → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A ∅ q.1 q.2.1 q.2.2)
      (mixedIntQuadSublevelDom Q A ∅) :=
  fun _ hq₀ ↦ isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_empty Q A hq₀

/-- **Sequential sublevel upper semicontinuity (`S = ∅`)**. -/
theorem eventually_mixedIntQuadSublevel_empty_subset_thickening [Finite κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    {qSeq : ℕ → (ι → ℝ) × (κ → ℝ) × ℝ} {q₀ : (ι → ℝ) × (κ → ℝ) × ℝ}
    (hseq : ∀ k : ℕ, qSeq k ∈ mixedIntQuadSublevelDom Q A ∅)
    (hq₀ : q₀ ∈ mixedIntQuadSublevelDom Q A ∅)
    (hlim : Tendsto qSeq atTop (𝓝 q₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      mixedIntQuadSublevel Q A ∅ (qSeq k).1 (qSeq k).2.1 (qSeq k).2.2 ⊆
        Metric.thickening ε (mixedIntQuadSublevel Q A ∅ q₀.1 q₀.2.1 q₀.2.2) := by
  cases nonempty_fintype κ
  obtain ⟨δ, hδ, hsub⟩ :=
    isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_empty Q A hq₀ ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  exact Filter.eventually_atTop.mpr ⟨T, fun k hk ↦ hsub (qSeq k) (hseq k) (hT k hk)⟩

/-- **`ε`-optimal solution-set upper semicontinuity (`S = ∅`)** on
`mixedIntQuadDom Q A ∅ ×ˢ Set.Ici 0`. -/
theorem isUpperSemicontinuousSetValuedOn_mixedIntQuadEpsOptSet_empty [Fintype κ]
    (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    Dynamics.IsUpperSemicontinuousSetValuedOn
      (fun w : ((ι → ℝ) × (κ → ℝ)) × ℝ ↦ mixedIntQuadEpsOptSet Q A ∅ w.1.1 w.1.2 w.2)
      (mixedIntQuadDom Q A ∅ ×ˢ Ici 0) := by
  let g : ((ι → ℝ) × (κ → ℝ)) × ℝ → (ι → ℝ) × (κ → ℝ) × ℝ :=
    fun w ↦ (w.1.1, w.1.2, mixedIntQuadVal Q A ∅ w.1.1 w.1.2 + w.2)
  have hmaps : Set.MapsTo g (mixedIntQuadDom Q A ∅ ×ˢ Ici 0) (mixedIntQuadSublevelDom Q A ∅) := by
    rintro ⟨⟨c, η⟩, ε⟩ ⟨hdom, hε⟩
    obtain ⟨yStar, hyStar⟩ := (nonempty_mixedIntQuadOptSet_empty_iff Q A).mpr hdom
    have hopt := (mem_mixedIntQuadOptSet_iff_eq_val hdom).mp hyStar
    exact ⟨hdom, yStar, hopt.1, by linarith [hopt.2, Set.mem_Ici.mp hε]⟩
  intro w₀ hw₀
  have hval_cont : ContinuousWithinAt
      (fun w : ((ι → ℝ) × (κ → ℝ)) × ℝ ↦ mixedIntQuadVal Q A ∅ w.1.1 w.1.2)
      (mixedIntQuadDom Q A ∅ ×ˢ Ici 0) w₀ :=
    (continuousOn_mixedIntQuadVal_empty Q A w₀.1 hw₀.1).comp
      (continuous_fst.continuousWithinAt (s := mixedIntQuadDom Q A ∅ ×ˢ Ici 0) (x := w₀))
      fun _ hw ↦ hw.1
  have hg_cont : ContinuousWithinAt g (mixedIntQuadDom Q A ∅ ×ˢ Ici 0) w₀ :=
    (continuous_fst.comp continuous_fst).continuousWithinAt.prodMk
      ((continuous_snd.comp continuous_fst).continuousWithinAt.prodMk
        (hval_cont.add continuous_snd.continuousWithinAt))
  have hsub_usc := (isUpperSemicontinuousSetValuedWithinAt_mixedIntQuadSublevel_empty Q A
    (hmaps hw₀)).comp_continuousWithinAt hg_cont hmaps
  intro ν hν; obtain ⟨δ, hδ, hM⟩ := hsub_usc ν hν
  refine ⟨δ, hδ, fun w hw hdist ↦ ?_⟩
  change mixedIntQuadEpsOptSet Q A ∅ w.1.1 w.1.2 w.2 ⊆
    Metric.thickening ν (mixedIntQuadEpsOptSet Q A ∅ w₀.1.1 w₀.1.2 w₀.2)
  rw [mixedIntQuadEpsOptSet_eq_sublevel hw.1 w.2, mixedIntQuadEpsOptSet_eq_sublevel hw₀.1 w₀.2]
  exact hM w hw hdist

end ContinuousStability

section Witnesses

/-- `[Nontrivial]` `Fin 2` witness of an **indefinite**, **irrational** continuous quadratic
program (`S = ∅`) achieving attainment, continuity of `mixedIntQuadVal`, and upper
semicontinuity of `mixedIntQuadSublevel` and `mixedIntQuadEpsOptSet`. -/
theorem exists_indefinite_irrational_empty_qp_stability_fin_two :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 4) (Fin 2) ℝ)
      (c : Fin 2 → ℝ) (η : Fin 4 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ ¬ IsRational Q ∧ ¬ IsRational A ∧
        ¬ Q.PosSemidef ∧ ¬ (-Q).PosSemidef ∧ (c, η) ∈ mixedIntQuadDom Q A ∅ ∧
        (∃ yStar ∈ mixedIntFeasibleSet A ∅ η,
          IsLeast (mixedIntQuadObj Q c '' mixedIntFeasibleSet A ∅ η) (mixedIntQuadObj Q c yStar)) ∧
        ContinuousOn (fun p : (Fin 2 → ℝ) × (Fin 4 → ℝ) ↦ mixedIntQuadVal Q A ∅ p.1 p.2)
          (mixedIntQuadDom Q A ∅) ∧
        Dynamics.IsUpperSemicontinuousSetValuedOn
          (fun q : (Fin 2 → ℝ) × (Fin 4 → ℝ) × ℝ ↦ mixedIntQuadSublevel Q A ∅ q.1 q.2.1 q.2.2)
          (mixedIntQuadSublevelDom Q A ∅) ∧
        Dynamics.IsUpperSemicontinuousSetValuedOn
          (fun w : ((Fin 2 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ mixedIntQuadEpsOptSet Q A ∅ w.1.1 w.1.2 w.2)
          (mixedIntQuadDom Q A ∅ ×ˢ Ici 0) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.sqrt 2 else if i = 1 ∧ j = 1 then -Real.sqrt 2 else 0
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i : Fin 4 ↦ fun j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.sqrt 2 else if i = 1 ∧ j = 0 then -Real.sqrt 2
    else if i = 2 ∧ j = 1 then Real.sqrt 2 else if i = 3 ∧ j = 1 then -Real.sqrt 2 else 0
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hnQ : ¬ IsRational Q := fun hQ ↦ by
    obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hQ 0 0
    exact irrational_sqrt_two ⟨q, by simpa [Q] using hq.symm⟩
  have hnA : ¬ IsRational A := fun hA ↦ by
    obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp hA 0 0
    exact irrational_sqrt_two ⟨q, by simpa [A] using hq.symm⟩
  have hnpsd : ¬ Q.PosSemidef := fun hpsd ↦ by
    have h1 := hpsd.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
    simp [Q, mulVec, dotProduct, Fin.sum_univ_two] at h1; linarith
  have hnnpsd : ¬ (-Q).PosSemidef := fun hpsd ↦ by
    have h0 := hpsd.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    simp [Q, mulVec, dotProduct] at h0; linarith
  have hdom : ((0 : Fin 2 → ℝ), (0 : Fin 4 → ℝ)) ∈ mixedIntQuadDom Q A ∅ := by
    refine ⟨zero_mem_mixedIntFeasibleDom A ∅, 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : y = 0 := by
      have h0 := hy.1 0; have h1 := hy.1 1; have h2 := hy.1 2; have h3 := hy.1 3
      simp [A, mulVec, dotProduct] at h0 h1 h2 h3
      ext j; fin_cases j <;> simp <;> nlinarith
    simp [hy0, mixedIntQuadObj_zero]
  exact ⟨Q, A, 0, 0, inferInstance, hnQ, hnA, hnpsd, hnnpsd, hdom,
    exists_isLeast_mixedIntQuadObj_empty Q A hdom, continuousOn_mixedIntQuadVal_empty Q A,
    isUpperSemicontinuousSetValuedOn_mixedIntQuadSublevel_empty Q A,
    isUpperSemicontinuousSetValuedOn_mixedIntQuadEpsOptSet_empty Q A⟩

/-- Sharpness witness on `Fin 2`: when `Q` fails copositivity on `A.halfspacePolyhedron 0`,
`mixedIntQuadDom Q A ∅` is empty. -/
theorem exists_noncopositive_cone_empty_dom_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ),
      (∃ d ∈ A.halfspacePolyhedron 0, d ⬝ᵥ (Q *ᵥ d) < 0) ∧ mixedIntQuadDom Q A ∅ = ∅ := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hd_cone : d ∈ A.halfspacePolyhedron 0 := fun i ↦ by fin_cases i <;> simp [A, d, neg_mulVec]
  have hd_neg : d ⬝ᵥ (Q *ᵥ d) < 0 := by simp [Q, d, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨Q, A, ⟨d, hd_cone, hd_neg⟩,
    mixedIntQuadDom_empty_eq_empty_of_not_copos fun h ↦ by linarith [h d hd_cone]⟩

end Witnesses

end PaperLib.Optimization
