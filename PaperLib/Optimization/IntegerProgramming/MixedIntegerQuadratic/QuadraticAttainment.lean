module

public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.RecessionCone

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.NumberTheory.Real.Irrational

/-!
# Parametric MIQP Global Attainment and Integral-Rational Recession Cone Decomposition

Integral-rational recession cone decompositions, coercive and trivial-recession attainment, and
Bank–Hansel global attainment for parametric mixed-integer quadratic programs (MIQPs):
$$\min_{y \in \mathbb{R}^\iota} \; y^\top Q y + c^\top y
\qquad \text{subject to} \qquad A y \le \eta,\quad y_i \in \mathbb{Z}\ \forall i \in S.$$

## Main declarations

- `PaperLib.Optimization.copositive_halfspacePolyhedron_zero_of_mem_dom_of_isRational`: under
  rational `A`, boundedness below on a nonempty mixed-integer feasible set
  (`(c, η) ∈ mixedIntQuadDom Q A S`) forces `Q` to be copositive on the full continuous
  recession cone `A.halfspacePolyhedron 0`.
- `PaperLib.Optimization.exists_recession_quad_cone_decomp_of_isRational`: under rational
  `(Q, A)` and copositivity of `Q` on `A.halfspacePolyhedron 0`, decomposition of
  `A.halfspacePolyhedron 0` into a `γ`-coercive cone piece plus nonnegative combinations from
  finitely many finite sets `Z` of pairwise `((1 / 2) • (Q + Qᵀ))`-orthogonal integer
  zero-curvature recession rays (`z ∈ intPoints ι`).
- `PaperLib.Optimization.exists_isLeast_mixedIntQuadObj_of_coercive`,
  `PaperLib.Optimization.exists_isLeast_mixedIntQuadObj_of_recession_subset_zero`: global
  attainment under coercive `Q` (arbitrary real `A`) or trivial mixed-integer recession cone under
  rational `A`.
- `PaperLib.Optimization.exists_isLeast_mixedIntQuadObj_of_isRational`,
  `PaperLib.Optimization.nonempty_mixedIntQuadOptSet_iff_mem_dom_of_isRational`,
  `PaperLib.Optimization.mem_mixedIntQuadSublevelDom_val_add_of_isRational`,
  `PaperLib.Optimization.exists_isLeast_mixedIntQuadObj_zero_of_isRational`: Bank–Hansel global
  attainment for rational `(Q, A)` and for MILPs (`Q = 0`) under rational `A` alone.
- `PaperLib.Optimization.exists_con_isRational_not_attained_fin_two`: sharpness counterexample on
  `Fin 2` with irrational PSD `Q` and rational `A` where `(c, η) ∈ mixedIntQuadDom Q A Set.univ`
  yet `mixedIntQuadOptSet Q A Set.univ c η = ∅`.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Metric Set Topology
open scoped Matrix Pointwise

namespace PaperLib.Optimization

open _root_.Optimization
open PaperLib.Matrix

section QuadraticAttainmentHelpers

variable {ι κ : Type*} [Fintype ι]

/-- Adding a mixed-integer recession vector preserves feasibility in `mixedIntFeasibleSet`. -/
lemma add_mem_mixedIntFeasibleSet_of_mem_zero {A : Matrix κ ι ℝ} {S : Set ι}
    {η : κ → ℝ} {y d : ι → ℝ} (hy : y ∈ mixedIntFeasibleSet A S η)
    (hd : d ∈ mixedIntFeasibleSet A S 0) :
    y + d ∈ mixedIntFeasibleSet A S η := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hyi : (A *ᵥ y) i ≤ η i := hy.1 i; have hdi : (A *ᵥ d) i ≤ 0 := hd.1 i
    rw [mulVec_add, Pi.add_apply]; linarith
  · obtain ⟨zy, hzy⟩ := hy.2 i hi; obtain ⟨zd, hzd⟩ := hd.2 i hi
    exact ⟨zy + zd, by simp [hzy, hzd]⟩

/-- Natural-number scaling preserves the mixed-integer recession set `mixedIntFeasibleSet A S 0`. -/
lemma natCast_smul_mem_mixedIntFeasibleSet_zero {A : Matrix κ ι ℝ} {S : Set ι}
    {d : ι → ℝ} (hd : d ∈ mixedIntFeasibleSet A S 0) (k : ℕ) :
    (k : ℝ) • d ∈ mixedIntFeasibleSet A S 0 := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (hd.1 i)
  · obtain ⟨z, hz⟩ := hd.2 i hi; exact ⟨(k : ℤ) * z, by simp [hz]⟩

/-- Finite sums of mixed-integer recession vectors stay in `mixedIntFeasibleSet A S 0`. -/
lemma sum_mem_mixedIntFeasibleSet_zero {α : Type*} {A : Matrix κ ι ℝ} {S : Set ι}
    (s : Finset α) (f : α → ι → ℝ) (hf : ∀ a ∈ s, f a ∈ mixedIntFeasibleSet A S 0) :
    (∑ a ∈ s, f a) ∈ mixedIntFeasibleSet A S 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_mem_mixedIntFeasibleSet_zero A S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_mixedIntFeasibleSet_of_mem_zero (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma dotProduct_add_transpose_comm (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    ((Q + Qᵀ) *ᵥ x) ⬝ᵥ y = x ⬝ᵥ ((Q + Qᵀ) *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_add, transpose_transpose, add_comm,
    dotProduct_comm]

private lemma dotProduct_add_transpose_eq_two_mul_symmHalf (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ ((Q + Qᵀ) *ᵥ y) = 2 * (x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y)) := by
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

private lemma dotProduct_symmHalf_comm (Q : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ y) = y ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) := by
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← dotProduct_add_transpose_comm, dotProduct_comm]

private lemma dotProduct_symmHalf_self (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
  have htr : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, htr]; ring

/-- A linear combination of pairwise `((1 / 2) • (Q + Qᵀ))`-orthogonal vectors has zero quadratic
form under `Q`. -/
lemma quad_sum_eq_zero_of_symmHalf_orth (Q : Matrix ι ι ℝ) (Z : Finset (ι → ℝ))
    (w : (ι → ℝ) → ℝ)
    (hZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0) :
    (∑ z ∈ Z, w z • z) ⬝ᵥ (Q *ᵥ (∑ z ∈ Z, w z • z)) = 0 := by
  rw [← dotProduct_symmHalf_self, mulVec_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun z₁ hz₁ ↦ ?_; rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun z₂ hz₂ ↦ ?_
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hZ z₁ hz₁ z₂ hz₂]; simp

private lemma dotProduct_mulVec_nonneg_of_mem_dom_rec {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {d : ι → ℝ} (hd : d ∈ mixedIntFeasibleSet A S 0) : 0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
  obtain ⟨⟨y, hy⟩, B, hB⟩ := hdom
  by_contra hneg; push Not at hneg
  set qd : ℝ := d ⬝ᵥ (Q *ᵥ d); set ld : ℝ := mixedIntQuadGradVec Q c y ⬝ᵥ d
  have hpos : 0 < -qd := neg_pos.mpr hneg
  obtain ⟨k, hk⟩ := exists_nat_gt ((|ld| + |mixedIntQuadObj Q c y - B| + 1) / (-qd) + 1)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hk
  have hge : B ≤ mixedIntQuadObj Q c (y + (k : ℝ) • d) := hB ⟨_,
    add_mem_mixedIntFeasibleSet_of_mem_zero hy
      (natCast_smul_mem_mixedIntFeasibleSet_zero hd k), rfl⟩
  rw [mixedIntQuadObj_add_eq_gradVec, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hge
  have hmul : |ld| + |mixedIntQuadObj Q c y - B| + 1 < (k : ℝ) * (-qd) :=
    (div_lt_iff₀ hpos).mp (by linarith)
  nlinarith [le_abs_self ld, le_abs_self (mixedIntQuadObj Q c y - B),
    abs_nonneg ld, abs_nonneg (mixedIntQuadObj Q c y - B),
    mul_le_mul_of_nonneg_left (le_abs_self ld) hk_nn]

private lemma gradVec_dot_nonneg_of_mem_dom {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {y : ι → ℝ} (hy : y ∈ mixedIntFeasibleSet A S η)
    {d : ι → ℝ} (hd : d ∈ mixedIntFeasibleSet A S 0) (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0) :
    0 ≤ mixedIntQuadGradVec Q c y ⬝ᵥ d := by
  obtain ⟨B, hB⟩ := hdom.2
  by_contra hneg; push Not at hneg
  set ld : ℝ := mixedIntQuadGradVec Q c y ⬝ᵥ d
  obtain ⟨k, hk⟩ := exists_nat_gt ((mixedIntQuadObj Q c y - B + 1) / (-ld))
  have hge : B ≤ mixedIntQuadObj Q c (y + (k : ℝ) • d) := hB ⟨_,
    add_mem_mixedIntFeasibleSet_of_mem_zero hy
      (natCast_smul_mem_mixedIntFeasibleSet_zero hd k), rfl⟩
  rw [mixedIntQuadObj_add_eq_gradVec, dotProduct_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hdQ, mul_zero, mul_zero,
    add_zero] at hge
  linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hk]

/-- Under rational `A`, membership `(c, η) ∈ mixedIntQuadDom Q A S` forces `Q` to be copositive
on the full real recession cone `A.halfspacePolyhedron 0`. -/
theorem copositive_halfspacePolyhedron_zero_of_mem_dom_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S) :
    ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
  classical
  cases nonempty_fintype κ
  obtain ⟨_, R, _, _, hR_int, _, hrec₀⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron
    hA.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec₀
  have hR_cone (r : ι → ℝ) (hr : r ∈ R) : r ∈ A.halfspacePolyhedron 0 :=
    hrec₀ ▸ PointedCone.subset_hull hr
  have hrat_nn (d : ι → ℝ) (hd : d ∈ A.halfspacePolyhedron 0) (hd_rat : d ∈ ratPoints ι) :
      0 ≤ d ⬝ᵥ (Q *ᵥ d) := by
    choose q hq using hd_rat
    let D : ℕ := ∏ j : ι, (q j).den
    have hD_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (q j).pos)
    have hDd_int : (D : ℝ) • d ∈ intPoints ι := mem_intPoints_iff.mpr fun i ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (q j).den) (Finset.mem_univ i)
      have hk' : (D : ℝ) = ((q i).den : ℝ) * (k : ℝ) := by dsimp [D]; exact_mod_cast hk
      have hq_eq : ((q i : ℚ) : ℝ) = ((q i).num : ℝ) / ((q i).den : ℝ) := by
        exact_mod_cast (Rat.num_div_den (q i)).symm
      refine ⟨(k : ℤ) * (q i).num, ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← hq i, hq_eq, hk', Int.cast_mul, Int.cast_natCast]
      field_simp [Nat.cast_ne_zero.mpr (q i).pos.ne']
    have hnn := dotProduct_mulVec_nonneg_of_mem_dom_rec hdom ⟨fun i ↦ by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos hD_pos.le (hd i),
      fun i _ ↦ mem_intPoints_iff.mp hDd_int i⟩
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnn
    exact nonneg_of_mul_nonneg_right (show 0 ≤ (D : ℝ) ^ 2 * (d ⬝ᵥ (Q *ᵥ d)) by linarith)
      (sq_pos_of_pos hD_pos)
  intro d hd
  have hd_hull : d ∈ PointedCone.hull ℝ (R : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec₀]; exact hd
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hd_hull
  have hμ_eq : ∑ r ∈ R, (μ r : ℝ) • r = d := by simpa only [← Nonneg.coe_smul] using hμ
  let coeff : ℕ → (ι → ℝ) → ℚ := fun k r ↦
    (⌊((k + 1 : ℕ) : ℝ) * (μ r : ℝ)⌋ : ℚ) / (k + 1 : ℚ)
  let dSeq : ℕ → ι → ℝ := fun k ↦ ∑ r ∈ R, (coeff k r : ℝ) • r
  have hcoeff_nn (k : ℕ) (r : ι → ℝ) : (0 : ℝ) ≤ (coeff k r : ℝ) := by
    have hfl : (0 : ℚ) ≤ (⌊((k + 1 : ℕ) : ℝ) * (μ r : ℝ)⌋ : ℚ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (μ r).val_nonneg)
    have hden : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    have hdiv : (0 : ℚ) ≤ coeff k r := div_nonneg hfl (by exact_mod_cast hden)
    exact_mod_cast hdiv
  have hdSeq_rat (k : ℕ) : dSeq k ∈ ratPoints ι := by
    have hsum : ∀ s : Finset (ι → ℝ), (∀ r ∈ s, r ∈ ratPoints ι) →
        (∑ r ∈ s, (coeff k r : ℝ) • r) ∈ ratPoints ι := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert r s hr ih =>
        intro hs; rw [Finset.sum_insert hr]
        exact add_mem_ratPoints (rat_smul_mem_ratPoints (hs r (Finset.mem_insert_self r s)) _)
          (ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw))
    exact hsum R fun r hr ↦ intPoints_subset_ratPoints ι (hR_int hr)
  have hdSeq_cone (k : ℕ) : dSeq k ∈ A.halfspacePolyhedron 0 := fun i ↦ by
    simp only [dSeq, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    exact Finset.sum_nonpos fun r hr ↦
      mul_nonpos_of_nonneg_of_nonpos (hcoeff_nn k r) (hR_cone r hr i)
  have hdSeq_lim : Tendsto dSeq atTop (𝓝 d) := by
    rw [← hμ_eq]
    refine tendsto_finsetSum R fun r _ ↦ Tendsto.smul (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      tendsto_const_nhds
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : (coeff k r : ℝ) - (μ r : ℝ) =
        ((⌊((k : ℝ) + 1) * (μ r : ℝ)⌋ : ℝ) - ((k : ℝ) + 1) * (μ r : ℝ)) / ((k : ℝ) + 1) := by
      dsimp [coeff]; push_cast; field_simp [hk_pos.ne']
    have habs : |(⌊((k : ℝ) + 1) * (μ r : ℝ)⌋ : ℝ) - ((k : ℝ) + 1) * (μ r : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one (((k : ℝ) + 1) * (μ r : ℝ))],
        by linarith [Int.floor_le (((k : ℝ) + 1) * (μ r : ℝ))]⟩
    rw [Real.dist_eq, hcast, abs_div, abs_of_pos hk_pos]
    refine (div_lt_div_of_pos_right habs hk_pos).trans ((div_lt_iff₀ hk_pos).mpr ?_)
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [(div_lt_iff₀ hε).mp hN]
  have hq_cont : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (Q *ᵥ v) := by
    simpa [show (fun v : ι → ℝ ↦ v ⬝ᵥ (Q *ᵥ v)) = mixedIntQuadObj Q 0 by
      ext; simp [mixedIntQuadObj_def]] using continuous_mixedIntQuadObj Q 0
  exact ge_of_tendsto (hq_cont.continuousAt.tendsto.comp hdSeq_lim)
    (Eventually.of_forall fun k ↦ hrat_nn (dSeq k) (hdSeq_cone k) (hdSeq_rat k))

/-- If `Q` is copositive on `A.halfspacePolyhedron 0` and `d` is a zero-curvature ray, then
`v ⬝ᵥ (((1 / 2) • (Q + Qᵀ)) *ᵥ d) ≥ 0` for all `v ∈ A.halfspacePolyhedron 0`. -/
lemma dotProduct_symmHalf_nonneg_of_copositive_halfspace {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {v d : ι → ℝ} (hv : v ∈ A.halfspacePolyhedron 0) (hd : d ∈ A.halfspacePolyhedron 0)
    (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0) :
    0 ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) := by
  by_contra hneg; push Not at hneg
  set b : ℝ := -(v ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d)); have hb : 0 < b := neg_pos.mpr hneg
  let t : ℝ := (|v ⬝ᵥ (Q *ᵥ v)| + 1) / (2 * b)
  have hnn := hcopos (v + t • d) fun i ↦ by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact add_nonpos (hv i) (mul_nonpos_of_nonneg_of_nonpos
      (div_pos (by positivity) (by positivity)).le (hd i))
  have hexp := mixedIntQuadObj_add_eq_gradVec Q 0 v (t • d)
  simp only [mixedIntQuadObj_zero_lin, dotProduct_smul, mulVec_smul, smul_dotProduct,
    smul_eq_mul, hdQ, mul_zero, add_zero, mixedIntQuadGradVec_def] at hexp
  rw [dotProduct_add_transpose_comm, dotProduct_add_transpose_eq_two_mul_symmHalf] at hexp
  have hcancel : t * (2 * (v ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d))) = -(|v ⬝ᵥ (Q *ᵥ v)| + 1) := by
    rw [show v ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = -b by dsimp [b]; ring]
    dsimp [t]; field_simp [hb.ne']
  linarith [le_abs_self (v ⬝ᵥ (Q *ᵥ v))]

/-- Any direction `u` vanishing on all constraints active at a zero-curvature ray `d` of a
copositive quadratic form is `((1 / 2) • (Q + Qᵀ))`-orthogonal to `d`. -/
lemma dotProduct_symmHalf_eq_zero_of_active_halfspace {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    [Finite κ] (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    {d : ι → ℝ} (hd : d ∈ A.halfspacePolyhedron 0) (hdQ : d ⬝ᵥ (Q *ᵥ d) = 0)
    {u : ι → ℝ} (hu : ∀ i, (A *ᵥ d) i = 0 → (A *ᵥ u) i = 0) :
    u ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = 0 := by
  classical
  cases nonempty_fintype κ
  let J : Finset κ := Finset.univ.filter fun i ↦ (A *ᵥ d) i < 0
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ i, (A *ᵥ d) i + δ * |(A *ᵥ u) i| ≤ 0 := by
    by_cases hJ : J.Nonempty
    · let δ : ℝ := J.inf' hJ fun i ↦ (-(A *ᵥ d) i) / (|(A *ᵥ u) i| + 1)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hJ).mpr fun i hi ↦
        div_pos (neg_pos.mpr (Finset.mem_filter.mp hi).2) (by positivity)
      refine ⟨δ, hδ_pos, fun i ↦ ?_⟩
      by_cases hiJ : i ∈ J
      · have hle := (le_div_iff₀ (by positivity : 0 < |(A *ᵥ u) i| + 1)).mp
          (Finset.inf'_le (fun j ↦ (-(A *ᵥ d) j) / (|(A *ᵥ u) j| + 1)) hiJ)
        linarith
      · have hi0 : (A *ᵥ d) i = 0 := le_antisymm (hd i) (not_lt.mp fun hlt ↦
          hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
        rw [hi0, hu i hi0, abs_zero, mul_zero, add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
      have hi0 : (A *ᵥ d) i = 0 := le_antisymm (hd i) (not_lt.mp fun hlt ↦
        Finset.notMem_empty i (hJ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
      rw [hi0, hu i hi0, abs_zero, mul_zero, add_zero]
  have hmem (s : ℝ) (hs : |s| ≤ δ) : d + s • u ∈ A.halfspacePolyhedron 0 := fun i ↦ by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 : s * (A *ᵥ u) i ≤ δ * |(A *ᵥ u) i| :=
      (le_abs_self _).trans ((abs_mul s _).trans_le
        (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
    linarith [hδ i]
  have hpos := dotProduct_symmHalf_nonneg_of_copositive_halfspace hcopos
    (hmem δ (by simp [abs_of_pos hδ_pos])) hd hdQ
  have hneg := dotProduct_symmHalf_nonneg_of_copositive_halfspace hcopos
    (hmem (-δ) (by simp [abs_neg, abs_of_pos hδ_pos])) hd hdQ
  have hdS : d ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ d) = 0 := by rw [dotProduct_symmHalf_self, hdQ]
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hdS, zero_add] at hpos hneg
  exact le_antisymm (by nlinarith) (nonneg_of_mul_nonneg_right hpos hδ_pos)

private lemma abs_apply_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma abs_mulVec_apply_le (M : Matrix κ ι ℝ) (i : κ) (v : ι → ℝ) :
    |(M *ᵥ v) i| ≤ (∑ j : ι, |M i j|) * ‖v‖ := by
  simp only [mulVec, dotProduct]
  calc |∑ j : ι, M i j * v j| ≤ ∑ j : ι, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_norm v j) (abs_nonneg _)
    _ = (∑ j : ι, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

private lemma abs_dotProduct_mulVec_le (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ (∑ i : ι, ∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ (M *ᵥ v)| ≤ ∑ i : ι, |u i * (M *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, (∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        calc |u i| * |(M *ᵥ v) i| ≤ ‖u‖ * ((∑ j : ι, |M i j|) * ‖v‖) :=
              mul_le_mul (abs_apply_le_norm u i) (abs_mulVec_apply_le M i v)
                (abs_nonneg _) (norm_nonneg _)
          _ = (∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := by ring
    _ = (∑ i : ι, ∑ j : ι, |M i j|) * ‖u‖ * ‖v‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma abs_dotProduct_le_card_norm (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
  calc |u ⬝ᵥ v| ≤ ∑ i : ι, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_apply_le_norm u i) (abs_apply_le_norm v i)
          (abs_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

private lemma quad_add_grad_lower_bound (Q : Matrix ι ι ℝ) {c q p : ι → ℝ} {Rc Rq γ : ℝ}
    (hRc : 0 ≤ Rc) (hRq : 0 ≤ Rq) (hc : ‖c‖ ≤ Rc) (hq : ‖q‖ ≤ Rq)
    (hpQ : γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p)) :
    -((∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 + (Fintype.card ι : ℝ) * Rc * Rq) +
      (γ * ‖p‖ ^ 2 -
        (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + Rc) * ‖p‖) ≤
      mixedIntQuadObj Q c (q + p) := by
  let CQ : ℝ := ∑ i : ι, ∑ j : ι, |Q i j|
  let CG : ℝ := ∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|
  have hCQ : 0 ≤ CQ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq_quad : |q ⬝ᵥ (Q *ᵥ q)| ≤ CQ * Rq ^ 2 := by
    have h1 := (abs_dotProduct_mulVec_le Q q q).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hq hCQ) hq (norm_nonneg _) (mul_nonneg hCQ hRq))
    linarith [show CQ * Rq * Rq = CQ * Rq ^ 2 by ring]
  have hq_lin : |c ⬝ᵥ q| ≤ (Fintype.card ι : ℝ) * Rc * Rq :=
    (abs_dotProduct_le_card_norm c q).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hq (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hRc))
  have hgrad_le : ‖mixedIntQuadGradVec Q c q‖ ≤ CG * Rq + Rc :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hCG hRq) hRc)).mpr fun i ↦ by
      rw [mixedIntQuadGradVec_apply, Real.norm_eq_abs]
      have hall : ∑ j : ι, |(Q + Qᵀ) i j| ≤ CG :=
        Finset.single_le_sum (f := fun i' : ι ↦ ∑ j : ι, |(Q + Qᵀ) i' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_mulVec_apply_le (Q + Qᵀ) i q).trans (mul_le_mul hall hq (norm_nonneg _) hCG))
        ((abs_apply_le_norm c i).trans hc))
  have hdot_abs : |mixedIntQuadGradVec Q c q ⬝ᵥ p| ≤
      (Fintype.card ι : ℝ) * (CG * Rq + Rc) * ‖p‖ :=
    (abs_dotProduct_le_card_norm _ p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad_le (Nat.cast_nonneg _)) (norm_nonneg _))
  rw [mixedIntQuadObj_add_eq_gradVec, mixedIntQuadObj_def]
  linarith [neg_abs_le (q ⬝ᵥ (Q *ᵥ q)), neg_abs_le (c ⬝ᵥ q),
    neg_abs_le (mixedIntQuadGradVec Q c q ⬝ᵥ p)]

private lemma exists_norm_le_of_coercive_add {Q : Matrix ι ι ℝ} {γ Rc Rq : ℝ}
    (hγ : 0 < γ) (hRc : 0 ≤ Rc) (hRq : 0 ≤ Rq) (Ra : ℝ) :
    ∃ R ≥ 0, ∀ (c q p : ι → ℝ), ‖c‖ ≤ Rc → ‖q‖ ≤ Rq → γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) →
      mixedIntQuadObj Q c (q + p) ≤ Ra → ‖q + p‖ ≤ R := by
  let B₀ : ℝ := (∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 + (Fintype.card ι : ℝ) * Rc * Rq
  let B₁ : ℝ := (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + Rc)
  let R₀ : ℝ := (B₁ + Real.sqrt (B₁ ^ 2 + 4 * γ * max 0 (Ra + B₀))) / (2 * γ)
  refine ⟨Rq + max 0 R₀, add_nonneg hRq (le_max_left _ _), fun c q p hc hq hpQ hle ↦ ?_⟩
  have hlow := quad_add_grad_lower_bound Q hRc hRq hc hq hpQ
  have hsq : (2 * γ * ‖p‖ - B₁) ^ 2 ≤ B₁ ^ 2 + 4 * γ * max 0 (Ra + B₀) := by
    nlinarith [le_max_right (0 : ℝ) (Ra + B₀)]
  have habs_le : 2 * γ * ‖p‖ - B₁ ≤ Real.sqrt (B₁ ^ 2 + 4 * γ * max 0 (Ra + B₀)) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))
  have hp_le : ‖p‖ ≤ R₀ := by dsimp [R₀]; rw [le_div_iff₀ (by positivity : 0 < 2 * γ)]; linarith
  exact (norm_add_le q p).trans (add_le_add hq (hp_le.trans (le_max_right _ _)))

/-- Uniform lower bound on `mixedIntQuadObj Q c (q + p)` when `‖q‖ ≤ Rq` and `p` satisfies a
positive quadratic coercivity bound `γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p)`. -/
lemma exists_lower_bound_of_coercive_add {Q : Matrix ι ι ℝ} {γ Rq : ℝ}
    (hγ : 0 < γ) (hRq : 0 ≤ Rq) (c : ι → ℝ) :
    ∃ M : ℝ, ∀ (q p : ι → ℝ), ‖q‖ ≤ Rq → γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) →
      M ≤ mixedIntQuadObj Q c (q + p) := by
  let B₀ : ℝ := (∑ i : ι, ∑ j : ι, |Q i j|) * Rq ^ 2 + (Fintype.card ι : ℝ) * ‖c‖ * Rq
  let B₁ : ℝ := (Fintype.card ι : ℝ) * ((∑ i : ι, ∑ j : ι, |(Q + Qᵀ) i j|) * Rq + ‖c‖)
  refine ⟨-B₀ - B₁ ^ 2 / (4 * γ), fun q p hq hpQ ↦ ?_⟩
  have hlow := quad_add_grad_lower_bound Q (norm_nonneg c) hRq le_rfl hq hpQ
  have hdiv : 0 ≤ (2 * γ * ‖p‖ - B₁) ^ 2 / (4 * γ) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : γ * ‖p‖ ^ 2 - B₁ * ‖p‖ + B₁ ^ 2 / (4 * γ) =
      (2 * γ * ‖p‖ - B₁) ^ 2 / (4 * γ) := by field_simp [hγ.ne']; ring
  linarith

/-- Splitting nonnegative recession coefficients into bounded fractional remainders plus natural
number multiples. -/
lemma exists_fract_add_natCast_sum {A : Matrix κ ι ℝ} {Z : Finset (ι → ℝ)}
    (hZ : ∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0) {β : (ι → ℝ) → ℝ} (hβ : ∀ z ∈ Z, 0 ≤ β z) :
    ∃ (fVec : ι → ℝ) (mZ : (ι → ℝ) → ℕ),
      fVec ∈ A.halfspacePolyhedron 0 ∧ ‖fVec‖ ≤ ∑ z ∈ Z, ‖z‖ ∧
      ∑ z ∈ Z, β z • z = fVec + ∑ z ∈ Z, (mZ z : ℝ) • z := by
  let mZ : (ι → ℝ) → ℕ := fun z ↦ ⌊β z⌋.toNat
  refine ⟨∑ z ∈ Z, Int.fract (β z) • z, mZ, fun i ↦ ?_, ?_, ?_⟩
  · simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    exact Finset.sum_nonpos fun z hz ↦
      mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg _) (hZ z hz i)
  · calc ‖∑ z ∈ Z, Int.fract (β z) • z‖ ≤ ∑ z ∈ Z, ‖Int.fract (β z) • z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Z, 1 * ‖z‖ := Finset.sum_le_sum fun z _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
      _ = ∑ z ∈ Z, ‖z‖ := by simp
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hm : ((mZ z : ℕ) : ℝ) = (⌊β z⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hβ z hz))
    rw [← add_smul, hm]; congr 1; linarith [Int.floor_add_fract (β z)]

end QuadraticAttainmentHelpers

/-! ### Integral-Rational Recession Cone Decomposition & Coercive/Trivial Attainment -/

section ConeDecompAndCoerciveAttainment

variable {ι κ : Type*} [Fintype ι]

private lemma exists_int_zero_ray_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} (hQ : IsRational Q) (hB : IsRational B)
    (hcopos : ∀ d ∈ B.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d))
    (hex : ∃ d ∈ B.halfspacePolyhedron 0, d ≠ 0 ∧ d ⬝ᵥ (Q *ᵥ d) = 0) :
    ∃ z₀ ∈ B.halfspacePolyhedron 0, z₀ ∈ intPoints ι ∧ z₀ ≠ 0 ∧ z₀ ⬝ᵥ (Q *ᵥ z₀) = 0 := by
  classical
  cases nonempty_fintype κ
  obtain ⟨d₀, hd₀_B, hd₀_ne, hd₀_Q⟩ := hex
  let I : Finset κ := Finset.univ.filter fun i ↦ (B *ᵥ d₀) i = 0
  let B_W : Matrix (I ⊕ I) ι ℝ := Matrix.of fun | Sum.inl i => B i.val | Sum.inr i => -B i.val
  have hB_W_rat : IsRational B_W := isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
    rcases idx with i | i
    · exact isRational_iff_forall_exists_rat.mp hB i.val j
    · obtain ⟨q, hq⟩ := isRational_iff_forall_exists_rat.mp hB i.val j
      exact ⟨-q, by simp [B_W, hq]⟩
  have hB_W_iff (u : ι → ℝ) : u ∈ B_W.halfspacePolyhedron 0 ↔ ∀ i ∈ I, (B *ᵥ u) i = 0 := by
    rw [mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Sum.forall, Subtype.forall, B_W, mulVec, of_apply, Pi.zero_apply, neg_dotProduct]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ le_antisymm (h1 i hi) (by linarith [h2 i hi]),
      fun h ↦ ⟨fun i hi ↦ (h i hi).le, fun i hi ↦ by linarith [h i hi]⟩⟩
  obtain ⟨_, R_W, _, _, hR_W_int, _, hrec_W⟩ := exists_finset_conv_add_cone_of_isRationalPolyhedron
    hB_W_rat.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec_W
  have hR_W_mem (r : ι → ℝ) (hr : r ∈ R_W) : ∀ i ∈ I, (B *ᵥ r) i = 0 :=
    (hB_W_iff r).mp (hrec_W ▸ PointedCone.subset_hull hr)
  let Qs : Matrix ι ι ℝ := (1 / 2 : ℝ) • (Q + Qᵀ)
  have hQs_rat : IsRational Qs := by
    rw [show Qs = ((1 / 2 : ℚ) : ℝ) • (Q + Qᵀ) by dsimp [Qs]; norm_num]
    exact (hQ.add hQ.transpose).smul_ratCast (1 / 2)
  have hQs_mulVec_rat (r : ι → ℝ) (hr : r ∈ R_W) (j : ι) : ∃ q : ℚ, (Qs *ᵥ r) j = (q : ℝ) := by
    obtain ⟨S_q, hS_q⟩ := hQs_rat; obtain ⟨z_r, hz_r⟩ := hR_W_int hr
    refine ⟨(S_q *ᵥ fun k ↦ (z_r k : ℚ)) j, ?_⟩
    simp only [hS_q, ← hz_r, mulVec, dotProduct, map_apply, AddMonoidHom.compLeft_apply,
      Int.coe_castAddHom]
    push_cast; rfl
  let B_FN : Matrix (κ ⊕ I ⊕ R_W ⊕ R_W) ι ℝ := Matrix.of fun
    | Sum.inl i => B i | Sum.inr (Sum.inl i) => -B i.val
    | Sum.inr (Sum.inr (Sum.inl r)) => Qs *ᵥ r.val
    | Sum.inr (Sum.inr (Sum.inr r)) => -(Qs *ᵥ r.val)
  have hB_FN_rat : IsRational B_FN := isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
    rcases idx with i | i | r | r
    · exact isRational_iff_forall_exists_rat.mp hB i j
    · obtain ⟨q, hq⟩ := isRational_iff_forall_exists_rat.mp hB i.val j
      exact ⟨-q, by simp [B_FN, hq]⟩
    · exact hQs_mulVec_rat r.val r.property j
    · obtain ⟨q, hq⟩ := hQs_mulVec_rat r.val r.property j; exact ⟨-q, by simp [B_FN, hq]⟩
  have hB_FN_iff (v : ι → ℝ) : v ∈ B_FN.halfspacePolyhedron 0 ↔
      v ∈ B.halfspacePolyhedron 0 ∧ (∀ i ∈ I, (B *ᵥ v) i = 0) ∧
        ∀ r ∈ R_W, (Qs *ᵥ r) ⬝ᵥ v = 0 := by
    rw [mem_halfspacePolyhedron_iff, mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def]
    simp only [Sum.forall, Subtype.forall, B_FN, mulVec, of_apply, Pi.zero_apply, neg_dotProduct]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun i hi ↦ le_antisymm (h1 i) (by linarith [h2 i hi]),
      fun r hr ↦ le_antisymm (h3 r hr) (by linarith [h4 r hr])⟩, fun ⟨h1, h2, h3⟩ ↦
      ⟨h1, fun i hi ↦ by linarith [h2 i hi], fun r hr ↦ (h3 r hr).le,
        fun r hr ↦ by linarith [h3 r hr]⟩⟩
  have hd₀_FN : d₀ ∈ B_FN.halfspacePolyhedron 0 := (hB_FN_iff d₀).mpr ⟨hd₀_B,
    fun i hi ↦ (Finset.mem_filter.mp hi).2, fun r hr ↦ by
      rw [dotProduct_comm, dotProduct_symmHalf_comm]
      exact dotProduct_symmHalf_eq_zero_of_active_halfspace hcopos hd₀_B hd₀_Q fun i hi0 ↦
        hR_W_mem r hr i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)⟩
  obtain ⟨_, R_FN, _, _, hR_FN_int, _, hrec_FN⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron
      hB_FN_rat.isRationalPolyhedron_halfspacePolyhedron_zero ⟨0, by simp⟩
  rw [recessionCone_halfspacePolyhedron ⟨0, by simp⟩] at hrec_FN
  have hd₀_hull : d₀ ∈ PointedCone.hull ℝ (R_FN : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec_FN]; exact hd₀_FN
  obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hd₀_hull
  have hμ_eq : ∑ r ∈ R_FN, (μ r : ℝ) • r = d₀ := by simpa only [← Nonneg.coe_smul] using hμ
  obtain ⟨z₀, hz₀_R, hz₀_ne⟩ : ∃ z₀ ∈ R_FN, z₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact hd₀_ne (hμ_eq ▸ Finset.sum_eq_zero fun r hr ↦ by rw [hzero r hr, smul_zero])
  obtain ⟨hz₀_B, hz₀_I, hz₀_orth⟩ :=
    (hB_FN_iff z₀).mp (hrec_FN ▸ PointedCone.subset_hull hz₀_R)
  have hz₀_hull : z₀ ∈ PointedCone.hull ℝ (R_W : Set (ι → ℝ)) := by
    rw [← SetLike.mem_coe, ← hrec_W]; exact (hB_W_iff z₀).mpr hz₀_I
  obtain ⟨ν, -, hν⟩ := Submodule.mem_span_finset.mp hz₀_hull
  have hν_eq : ∑ r ∈ R_W, (ν r : ℝ) • r = z₀ := by simpa only [← Nonneg.coe_smul] using hν
  refine ⟨z₀, hz₀_B, hR_FN_int hz₀_R, hz₀_ne, ?_⟩
  rw [← dotProduct_symmHalf_self]; nth_rw 1 [← hν_eq]; rw [sum_dotProduct]
  exact Finset.sum_eq_zero fun r hr ↦ by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_symmHalf_comm, dotProduct_comm,
      hz₀_orth r hr, mul_zero]

/-- **Integral-rational polyhedral recession-cone quadratic decomposition**: if `IsRational Q`,
`IsRational A`, and `Q` is copositive on `A.halfspacePolyhedron 0`, there exist `γ > 0` and a
finite list `L` of finite sets `Z` of pairwise `((1 / 2) • (Q + Qᵀ))`-orthogonal **integer**
zero-curvature recession rays (`z ∈ intPoints ι`) decomposing every `d ∈ A.halfspacePolyhedron 0`
as `p + ∑ z ∈ Z, β z • z` with `p ∈ A.halfspacePolyhedron 0`, `γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p)`,
and `β ≥ 0` on `Z`. -/
theorem exists_recession_quad_cone_decomp_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    (hcopos : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ d ⬝ᵥ (Q *ᵥ d)) :
    ∃ (γ : ℝ) (L : List (Finset (ι → ℝ))),
      0 < γ ∧
      (∀ Z ∈ L, (∀ z ∈ Z, z ∈ A.halfspacePolyhedron 0 ∧ z ∈ intPoints ι ∧ z ⬝ᵥ (Q *ᵥ z) = 0) ∧
        (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ z₂) = 0)) ∧
      ∀ d ∈ A.halfspacePolyhedron 0,
        ∃ Z ∈ L, ∃ p ∈ A.halfspacePolyhedron 0, ∃ β : (ι → ℝ) → ℝ,
          γ * ‖p‖ ^ 2 ≤ p ⬝ᵥ (Q *ᵥ p) ∧ (∀ z ∈ Z, 0 ≤ β z) ∧
          d = p + ∑ z ∈ Z, β z • z := by
  classical
  obtain ⟨k, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  let A' : Matrix (Fin k) ι ℝ := A.submatrix eκ.symm id
  have hA'_eq : A'.halfspacePolyhedron 0 = A.halfspacePolyhedron 0 := by
    ext d; simp only [mem_halfspacePolyhedron_iff, Pi.le_def, Pi.zero_apply, A', mulVec, dotProduct,
      submatrix_apply, id_eq]
    exact ⟨fun h i ↦ by simpa using h (eκ i), fun h i ↦ h (eκ.symm i)⟩
  obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ :=
    exists_cone_decomp_of_step (Q := Q) (VecAdm := fun v ↦ v ∈ intPoints ι) (fun B ↦ IsRational B)
      (fun B v hB hv ↦ isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
        rcases idx with i | b
        · exact isRational_iff_forall_exists_rat.mp hB i j
        · obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hv j
          cases b with
          | true => exact ⟨(z : ℚ), by simp [hz]⟩
          | false => exact ⟨-(z : ℚ), by simp [hz]⟩)
      (fun B i hB ↦ isRational_iff_forall_exists_rat.mpr fun idx j ↦ by
        rcases idx with j₀ | ⟨⟩
        · exact isRational_iff_forall_exists_rat.mp hB j₀ j
        · obtain ⟨q, hq⟩ := isRational_iff_forall_exists_rat.mp hB i j; exact ⟨-q, by simp [hq]⟩)
      (fun B hB hcop hex ↦ exists_int_zero_ray_of_isRational hQ hB hcop hex)
      (fun _ hv ↦ neg_mem_intPoints hv)
      (Module.finrank ℝ (Submodule.span ℝ (A'.halfspacePolyhedron 0))) A'
      (hA.submatrix eκ.symm id) le_rfl (by simpa [hA'_eq] using hcopos)
  refine ⟨γ, L, hγ, fun Z hZ ↦ ⟨fun z hz ↦ ?_, (hL_good Z hZ).2⟩, fun d hd ↦ ?_⟩
  · have h := (hL_good Z hZ).1 z hz; exact ⟨hA'_eq ▸ h.1, h.2⟩
  · obtain ⟨Z, hZ, p, hp, β, hpQ, hβ, heq⟩ := hL_decomp d (hA'_eq.symm ▸ hd)
    exact ⟨Z, hZ, p, hA'_eq ▸ hp, β, hpQ, hβ, heq⟩

/-- **Global attainment for coercive MIQPs**: if `Q` is coercive (`∃ μ > 0, ∀ y, μ * ‖y‖ ^ 2 ≤
y ⬝ᵥ (Q *ᵥ y)`), then for arbitrary real `A`, any `S : Set ι`, and any
`η ∈ mixedIntFeasibleDom A S`, `mixedIntQuadObj Q c` attains its global minimum (`IsLeast`) on
`mixedIntFeasibleSet A S η`. -/
theorem exists_isLeast_mixedIntQuadObj_of_coercive
    {Q : Matrix ι ι ℝ} (hcoerc : ∃ μ > 0, ∀ y : ι → ℝ, μ * ‖y‖ ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y))
    (A : Matrix κ ι ℝ) (S : Set ι) (c : ι → ℝ) {η : κ → ℝ} (hη : η ∈ mixedIntFeasibleDom A S) :
    ∃ yStar ∈ mixedIntFeasibleSet A S η,
      IsLeast (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) (mixedIntQuadObj Q c yStar) := by
  obtain ⟨y₀, hy₀⟩ := hη; obtain ⟨μ, hμ_pos, hμ⟩ := hcoerc
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_coercive_add (Q := Q) hμ_pos (norm_nonneg c) le_rfl
    (mixedIntQuadObj Q c y₀)
  have hK : IsCompact (mixedIntFeasibleSet A S η ∩
      {y | mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c y₀}) :=
    (isCompact_closedBall 0 R).of_isClosed_subset
      ((isClosed_mixedIntFeasibleSet A S η).inter
        (isClosed_le (continuous_mixedIntQuadObj Q c) continuous_const))
      fun y ⟨_, hle⟩ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa using hR c 0 y le_rfl (by simp) (hμ y) (by simpa using hle)
  obtain ⟨yStar, hyStar, hmin⟩ :=
    hK.exists_isMinOn ⟨y₀, hy₀, le_rfl (a := mixedIntQuadObj Q c y₀)⟩
      (continuous_mixedIntQuadObj Q c).continuousOn
  refine ⟨yStar, hyStar.1, ⟨yStar, hyStar.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hle : mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c y₀
  · exact hmin ⟨hy, hle⟩
  · exact hyStar.2.trans (not_le.mp hle).le

/-- **Global attainment under trivial mixed-integer recession cone and rational `A`**: if
`IsRational A` and `mixedIntFeasibleSet A S 0 ⊆ {0}`, then for arbitrary real `Q`, any `c`, and
any `η ∈ mixedIntFeasibleDom A S`, `mixedIntFeasibleSet A S η` is compact and `mixedIntQuadObj Q c`
attains its global minimum (`IsLeast`). -/
theorem exists_isLeast_mixedIntQuadObj_of_recession_subset_zero [Finite κ]
    (Q : Matrix ι ι ℝ) {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι}
    (hrec : mixedIntFeasibleSet A S 0 ⊆ {0}) (c : ι → ℝ) {η : κ → ℝ}
    (hη : η ∈ mixedIntFeasibleDom A S) :
    ∃ yStar ∈ mixedIntFeasibleSet A S η,
      IsLeast (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) (mixedIntQuadObj Q c yStar) := by
  classical
  cases nonempty_fintype κ
  obtain ⟨C₀, C₁, _, _, hdecomp⟩ := exists_bounded_add_zero_of_isRational hA S
  have hK : IsCompact (mixedIntFeasibleSet A S η) :=
    (isCompact_closedBall 0 (C₀ + C₁ * ‖η‖)).of_isClosed_subset
      (isClosed_mixedIntFeasibleSet A S η) fun y hy ↦ by
        obtain ⟨k, _, d, hd, rfl, hk_norm⟩ := hdecomp η y hy
        rw [hrec hd, add_zero, Metric.mem_closedBall, dist_zero_right]; exact hk_norm
  obtain ⟨yStar, hyStar, hmin⟩ :=
    hK.exists_isMinOn hη (continuous_mixedIntQuadObj Q c).continuousOn
  exact ⟨yStar, hyStar, ⟨yStar, hyStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

end ConeDecompAndCoerciveAttainment

/-! ### Bank–Hansel Global Attainment under Rational `Q` and `A` -/

section RationalAttainment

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
  | cons _ _ ih =>
    rcases List.mem_cons.mp hZ with rfl | hl
    · exact le_max_left _ _
    · exact (ih hl).trans (le_max_right _ _)

/-- **Bank–Hansel Global Attainment for Rational MIQPs**: if `IsRational Q` and `IsRational A`,
then for any integer-constrained coordinate set `S : Set ι` and any
`(c, η) ∈ mixedIntQuadDom Q A S`, `mixedIntQuadObj Q c` attains its global minimum (`IsLeast`) at
some feasible point `yStar ∈ mixedIntFeasibleSet A S η`. -/
theorem exists_isLeast_mixedIntQuadObj_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S) :
    ∃ yStar ∈ mixedIntFeasibleSet A S η,
      IsLeast (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) (mixedIntQuadObj Q c yStar) := by
  classical
  cases nonempty_fintype κ
  obtain ⟨γ, L, hγ, hL_good, hL_decomp⟩ := exists_recession_quad_cone_decomp_of_isRational hQ hA
    (copositive_halfspacePolyhedron_zero_of_mem_dom_of_isRational hA hdom)
  obtain ⟨C_poly, hC_poly_pos, hpoly_decomp⟩ := exists_bounded_add_recession_halfspacePolyhedron A
  let Rq : ℝ := C_poly * ‖η‖ + maxPieceNormSum L
  obtain ⟨y₀, hy₀⟩ := hdom.1
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_coercive_add (Q := Q) hγ (norm_nonneg c)
    (add_nonneg (mul_nonneg hC_poly_pos.le (norm_nonneg η)) (maxPieceNormSum_nonneg L))
    (mixedIntQuadObj Q c y₀)
  let K : Set (ι → ℝ) := mixedIntFeasibleSet A S η ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ι → ℝ) R).inter_left (isClosed_mixedIntFeasibleSet A S η)
  have hreduce : ∀ x ∈ mixedIntFeasibleSet A S η,
      mixedIntQuadObj Q c x ≤ mixedIntQuadObj Q c y₀ →
        ∃ y ∈ K, mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x := by
    intro x hx hx_le
    obtain ⟨p_poly, hp_poly, d, hd_rec, hx_pd, hp_norm⟩ := hpoly_decomp η x hx.1
    obtain ⟨Z, hZ_L, p_coerc, hp_coerc, β, hp_coerc_Q, hβ_nn, hd_eq⟩ := hL_decomp d hd_rec
    obtain ⟨hZ_mem, hZ_orth⟩ := hL_good Z hZ_L
    obtain ⟨fVec, mZ, hf_rec, hf_norm, hβ_sum⟩ :=
      exists_fract_add_natCast_sum (fun z hz ↦ (hZ_mem z hz).1) hβ_nn
    let q : ι → ℝ := p_poly + fVec
    let u : ι → ℝ := ∑ z ∈ Z, (mZ z : ℝ) • z
    let y : ι → ℝ := q + p_coerc
    have hx_eq : x = y + u := by rw [hx_pd, hd_eq, hβ_sum]; dsimp [y, q, u]; abel
    have hu_feas : u ∈ mixedIntFeasibleSet A S 0 :=
      sum_mem_mixedIntFeasibleSet_zero Z _ fun z hz ↦ natCast_smul_mem_mixedIntFeasibleSet_zero
        ⟨(hZ_mem z hz).1, fun i _ ↦ mem_intPoints_iff.mp (hZ_mem z hz).2.1 i⟩ (mZ z)
    have hy_feas : y ∈ mixedIntFeasibleSet A S η := by
      refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [y, q, mulVec_add, Pi.add_apply]
        linarith [show (A *ᵥ p_poly) i ≤ η i from hp_poly i,
          show (A *ᵥ fVec) i ≤ 0 from hf_rec i, show (A *ᵥ p_coerc) i ≤ 0 from hp_coerc i]
      · obtain ⟨zx, hzx⟩ := hx.2 i hi; obtain ⟨zu, hzu⟩ := hu_feas.2 i hi
        exact ⟨zx - zu, by rw [Int.cast_sub, hzx, hzu, hx_eq]; simp⟩
    have hu_Q : u ⬝ᵥ (Q *ᵥ u) = 0 :=
      quad_sum_eq_zero_of_symmHalf_orth Q Z (fun z ↦ (mZ z : ℝ)) hZ_orth
    have hy_le_x : mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c x := by
      have hexp := mixedIntQuadObj_add_eq_gradVec Q c y u
      rw [← hx_eq, hu_Q, add_zero] at hexp
      linarith [gradVec_dot_nonneg_of_mem_dom hdom hy_feas hu_feas hu_Q]
    have hq_norm : ‖q‖ ≤ Rq := (norm_add_le _ _).trans
      (add_le_add hp_norm (hf_norm.trans (sum_norm_le_maxPieceNormSum hZ_L)))
    exact ⟨y, ⟨hy_feas, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR c q p_coerc le_rfl hq_norm hp_coerc_Q (hy_le_x.trans hx_le)⟩, hy_le_x⟩
  obtain ⟨y₀', hy₀'_K, hy₀'_le⟩ := hreduce y₀ hy₀ le_rfl
  obtain ⟨yStar, hyStar_K, hmin⟩ :=
    hK_comp.exists_isMinOn ⟨y₀', hy₀'_K⟩ (continuous_mixedIntQuadObj Q c).continuousOn
  refine ⟨yStar, hyStar_K.1, ⟨yStar, hyStar_K.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hx_le : mixedIntQuadObj Q c x ≤ mixedIntQuadObj Q c y₀
  · obtain ⟨y, hy_K, hy_le⟩ := hreduce x hx hx_le; exact (hmin hy_K).trans hy_le
  · exact ((hmin hy₀'_K).trans hy₀'_le).trans (not_le.mp hx_le).le

/-- Under rational `Q` and `A`, `(mixedIntQuadOptSet Q A S c η).Nonempty` is equivalent to
`(c, η) ∈ mixedIntQuadDom Q A S`. -/
theorem nonempty_mixedIntQuadOptSet_iff_mem_dom_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} :
    (mixedIntQuadOptSet Q A S c η).Nonempty ↔ (c, η) ∈ mixedIntQuadDom Q A S := by
  refine ⟨mem_mixedIntQuadDom_of_epsOptSet_nonempty, fun hdom ↦ ?_⟩
  obtain ⟨yStar, hyStar, hleast⟩ := exists_isLeast_mixedIntQuadObj_of_isRational hQ hA hdom
  exact ⟨yStar, mem_mixedIntQuadOptSet_iff_isLeast.mpr ⟨hyStar, hleast⟩⟩

/-- Under rational `Q` and `A`, for every `(c, η) ∈ mixedIntQuadDom Q A S` and every `ε ≥ 0`,
`(c, η, mixedIntQuadVal Q A S c η + ε) ∈ mixedIntQuadSublevelDom Q A S`. -/
theorem mem_mixedIntQuadSublevelDom_val_add_of_isRational [Finite κ]
    {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} (hQ : IsRational Q) (hA : IsRational A)
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (c, η, mixedIntQuadVal Q A S c η + ε) ∈ mixedIntQuadSublevelDom Q A S := by
  obtain ⟨yStar, hyStar⟩ :=
    (nonempty_mixedIntQuadOptSet_iff_mem_dom_of_isRational hQ hA).mpr hdom
  obtain ⟨_, hyFeas, hyLe⟩ := mem_mixedIntQuadOptSet_iff.mp hyStar
  exact ⟨hdom, ⟨yStar, hyFeas, by linarith⟩⟩

/-- **MILP Global Attainment (`Q = 0`)**: if `IsRational A`, then for any `S : Set ι` and any
`(c, η) ∈ mixedIntQuadDom 0 A S`, the linear objective `mixedIntQuadObj 0 c` attains its global
minimum (`IsLeast`) on `mixedIntFeasibleSet A S η`. -/
theorem exists_isLeast_mixedIntQuadObj_zero_of_isRational [Finite κ]
    {A : Matrix κ ι ℝ} (hA : IsRational A) {S : Set ι} {c : ι → ℝ} {η : κ → ℝ}
    (hdom : (c, η) ∈ mixedIntQuadDom 0 A S) :
    ∃ yStar ∈ mixedIntFeasibleSet A S η,
      IsLeast (mixedIntQuadObj 0 c '' mixedIntFeasibleSet A S η) (mixedIntQuadObj 0 c yStar) :=
  exists_isLeast_mixedIntQuadObj_of_isRational isRational_zero hA hdom

end RationalAttainment

/-! ### Sharpness Counterexample (`Fin 2`) -/

section AttainmentWitness

private noncomputable def irrationalSlopeQuadMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => -Real.sqrt 2 | 1, 0 => -Real.sqrt 2 | 1, 1 => 2

private lemma mixedIntQuadObj_irrationalSlopeQuadMat_zero (y : Fin 2 → ℝ) :
    mixedIntQuadObj irrationalSlopeQuadMat 0 y = (y 0 - Real.sqrt 2 * y 1) ^ 2 := by
  simp only [mixedIntQuadObj_zero_lin, irrationalSlopeQuadMat, dotProduct, mulVec, of_apply,
    Fin.sum_univ_two]
  rw [show y 0 * (1 * y 0 + -Real.sqrt 2 * y 1) + y 1 * (-Real.sqrt 2 * y 0 + 2 * y 1) =
    (y 0 - Real.sqrt 2 * y 1) ^ 2 + (2 - Real.sqrt 2 ^ 2) * y 1 ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]; ring

/-- **Sharpness of `IsRational Q` for Global MIQP Attainment**: on `Fin 2` with positive
semidefinite irrational $Q = \begin{pmatrix} 1 & -\sqrt{2} \\ -\sqrt{2} & 2 \end{pmatrix}$,
rational constraint matrix $A = -I_2$, $S = \mathrm{univ}$, $c = 0$, and $\eta = (-1, -1)$,
$(c, \eta) \in E_{Q, A, \mathrm{univ}}$ has infimum $0$, yet no feasible point attains the minimum
(`mixedIntQuadOptSet Q A Set.univ c η = ∅`). -/
theorem exists_con_isRational_not_attained_fin_two :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c η : Fin 2 → ℝ),
      Q.PosSemidef ∧ IsRational A ∧ ¬ IsRational Q ∧
        (c, η) ∈ mixedIntQuadDom Q A Set.univ ∧
        mixedIntQuadOptSet Q A Set.univ c η = ∅ := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := irrationalSlopeQuadMat
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let η : Fin 2 → ℝ := fun _ ↦ -1
  have hpsd : Q.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, irrationalSlopeQuadMat]) fun y ↦ by
      have h := mixedIntQuadObj_irrationalSlopeQuadMat_zero y
      simp only [mixedIntQuadObj_zero_lin] at h
      simpa [Q, h] using sq_nonneg (y 0 - Real.sqrt 2 * y 1)
  have hnot_rat : ¬ IsRational Q := fun h ↦ by
    obtain ⟨q, hq⟩ := isRational_iff_forall_exists_rat.mp h 0 1
    rw [show Q 0 1 = -Real.sqrt 2 from rfl] at hq
    exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩
  have hfeas_iff (y : Fin 2 → ℝ) :
      y ∈ mixedIntFeasibleSet A Set.univ η ↔
        1 ≤ y 0 ∧ 1 ≤ y 1 ∧ ∀ i : Fin 2, ∃ z : ℤ, (z : ℝ) = y i := by
    simp only [mem_mixedIntFeasibleSet_iff, Pi.le_def, Fin.forall_fin_two, A, η, neg_mulVec,
      one_mulVec, Pi.neg_apply, neg_le_neg_iff, Set.mem_univ, forall_true_left, and_assoc]
  have hdom : ((0 : Fin 2 → ℝ), η) ∈ mixedIntQuadDom Q A Set.univ :=
    ⟨⟨fun _ ↦ 1, (hfeas_iff _).mpr ⟨le_rfl, le_rfl, fun _ ↦ ⟨1, by simp⟩⟩⟩, 0, by
      rintro _ ⟨y, _, rfl⟩; rw [mixedIntQuadObj_irrationalSlopeQuadMat_zero]; exact sq_nonneg _⟩
  let pell : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (1, 1) (fun _ pq ↦ (pq.1 + 2 * pq.2, pq.1 + pq.2)) k
  have hpell : ∀ k : ℕ, 1 ≤ (pell k).1 ∧ k + 1 ≤ (pell k).2 ∧
      (((pell k).1 : ℝ) ^ 2 - 2 * ((pell k).2 : ℝ) ^ 2) ^ 2 = 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, le_rfl, by norm_num [pell]⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      change 1 ≤ (pell k).1 + 2 * (pell k).2 ∧ k + 2 ≤ (pell k).1 + (pell k).2 ∧ _
      refine ⟨by omega, by omega, ?_⟩
      have hsq : (((pell k).1 + 2 * (pell k).2 : ℕ) : ℝ) ^ 2 -
          2 * (((pell k).1 + (pell k).2 : ℕ) : ℝ) ^ 2 =
          -((((pell k).1 : ℝ) ^ 2 - 2 * ((pell k).2 : ℝ) ^ 2)) := by push_cast; ring
      rw [hsq, neg_sq]; exact h3
  have hval0 : mixedIntQuadVal Q A Set.univ 0 η = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_mixedIntQuadVal_of_forall hdom fun y _ ↦ by
        rw [mixedIntQuadObj_irrationalSlopeQuadMat_zero]; exact sq_nonneg _)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    obtain ⟨hp1, hq_ge, hunit⟩ := hpell k
    let p : ℝ := (pell k).1; let q : ℝ := (pell k).2
    let yk : Fin 2 → ℝ := fun i ↦ if i = 0 then p else q
    have hyk0 : yk 0 = p := rfl
    have hyk1 : yk 1 = q := rfl
    have hyk_feas : yk ∈ mixedIntFeasibleSet A Set.univ η := (hfeas_iff yk).mpr
      ⟨hyk0.symm ▸ Nat.one_le_cast.mpr hp1,
       hyk1.symm ▸ Nat.one_le_cast.mpr ((Nat.le_add_left 1 k).trans hq_ge), fun i ↦ by
         fin_cases i
         · exact ⟨(pell k).1, by simp [hyk0, p]⟩
         · exact ⟨(pell k).2, by simp [hyk1, q]⟩⟩
    have hval_le := mixedIntQuadVal_le_of_mem hdom hyk_feas
    rw [mixedIntQuadObj_irrationalSlopeQuadMat_zero, hyk0, hyk1] at hval_le
    have hsum_ge : (k : ℝ) + 1 ≤ p + Real.sqrt 2 * q := by
      have hq_r : (k : ℝ) + 1 ≤ q := by dsimp [q]; exact_mod_cast hq_ge
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [show (0 : ℝ) ≤ p by positivity]
    have hsum_pos : 0 < p + Real.sqrt 2 * q := by positivity
    have hdiff_eq : (p - Real.sqrt 2 * q) ^ 2 = 1 / (p + Real.sqrt 2 * q) ^ 2 := by
      rw [eq_div_iff (sq_pos_of_pos hsum_pos).ne']
      calc (p - Real.sqrt 2 * q) ^ 2 * (p + Real.sqrt 2 * q) ^ 2
          = (p ^ 2 - Real.sqrt 2 ^ 2 * q ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; exact hunit
    have hlt_eps : 1 / (p + Real.sqrt 2 * q) ^ 2 ≤ ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by nlinarith : (k : ℝ) + 1 ≤ (p + Real.sqrt 2 * q) ^ 2)).trans
        ((div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
          (by nlinarith [(div_lt_iff₀ hε).mp hk]))
    linarith
  refine ⟨Q, A, 0, η, hpsd, isRational_one.neg, hnot_rat, hdom, ?_⟩
  ext y; simp only [mem_mixedIntQuadOptSet_iff, hval0, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hy_feas, hy_le0⟩
  rw [mixedIntQuadObj_irrationalSlopeQuadMat_zero] at hy_le0
  have hdiff0 := sq_eq_zero_iff.mp (le_antisymm hy_le0 (sq_nonneg _))
  obtain ⟨_, hy1_ge1, hint⟩ := (hfeas_iff y).mp hy_feas
  obtain ⟨z₀, hz₀⟩ := hint 0; obtain ⟨z₁, hz₁⟩ := hint 1
  exact irrational_sqrt_two ⟨(z₀ : ℚ) / (z₁ : ℚ), by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff (by linarith : (z₁ : ℝ) ≠ 0),
      hz₀, hz₁]; linarith⟩

end AttainmentWitness

end PaperLib.Optimization
