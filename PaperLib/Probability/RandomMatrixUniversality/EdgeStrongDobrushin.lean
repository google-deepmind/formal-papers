module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongSchur

/-!
# Fluctuation-Averaged Dobrushin Stability for the Strong Edge Local Law

This file proves the deterministic fluctuation-averaged Dobrushin stability step:
1. `norm_avg_blockResolvent_B_sub_le`: sharp `O(N^(-2/3 - min ε 1 / 24))` bound on the
   averaged trace difference `(N : ℂ)⁻¹ * ∑ k, (blockResolvent E.B z k k - m_sc(z))`.
2. `strong_dobrushin_step`: combines the block-Schur residuals, the non-block `rowFluct` split,
   and the fluctuation-averaging bound for `rowFluct` into a purely quadratic self-consistent
   inequality `‖vbar * (vbar + a)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B_strong` and sharp entrywise
   bounds on every two-step-adjacent pair.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-- Sharp averaged trace difference between `blockResolvent E.B z` and `m_sc(z)`:
`‖(N : ℂ)⁻¹ * ∑ k, (blockResolvent E.B z k k - m_sc(z))‖ ≤ (7 / 3) * C_B * N^(-2/3 - min ε 1 / 24)`.
-/
theorem norm_avg_blockResolvent_B_sub_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_op : ‖E.B‖ ≤ 1 / 4) {z : ℂ} (hz : 0 < z.im) :
    ‖(N : ℂ)⁻¹ * ∑ k : Fin N,
        (blockResolvent E.B z k k - resolventTransform (semicircleReal 0 1) z)‖ ≤
      (7 / 3) * C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set M := blockResolvent E.B z
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  have hMop : ‖M‖ ≤ 4 / 3 := l2_opNorm_blockResolvent_le E.hB_herm hB_op hz
  have h1st : M - m • 1 = -(m • (M * E.B)) := blockResolvent_sub_smul_one_eq E.hB_herm hz
  have h2nd : M - m • 1 = -(m ^ 2 • E.B) + m ^ 2 • (M * (E.B * E.B)) := by
    have hmul : (M - m • 1) * E.B = -(m • (M * E.B)) * E.B := congrArg (· * E.B) h1st
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.mul_assoc] at hmul
    have hMB : M * E.B = m • E.B - m • (M * (E.B * E.B)) := by
      ext a b; have hab := congrFun (congrFun hmul a) b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hab ⊢
      linear_combination hab
    rw [h1st, hMB]; ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hMBB_sum : ∑ k : Fin N, ‖(M * (E.B * E.B)) k k‖ ≤
      (4 / 3) * ∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2 := by
    have hpt (k : Fin N) : ‖(M * (E.B * E.B)) k k‖ ≤
        ∑ l : Fin N, ‖(M * E.B) k l‖ * ‖E.B l k‖ := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
    have hcol (l : Fin N) : ∑ k : Fin N, ‖(M * E.B) k l‖ ^ 2 ≤
        (4 / 3) ^ 2 * ∑ k : Fin N, ‖E.B k l‖ ^ 2 := by
      let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun k ↦ E.B k l)
      have hMv : ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) M v‖ ^ 2 ≤
          ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
        have h1 := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) M).le_opNorm v
        rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hMv
      have hMv' : ∑ k : Fin N, ‖(M * E.B) k l‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ k : Fin N, ‖E.B k l‖ ^ 2 := by
        simpa [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hMv
      exact hMv'.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hMop 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun p ↦ ‖(M * E.B) p.1 p.2‖) (fun p ↦ ‖E.B p.2 p.1‖)
    have h1 : ∑ k : Fin N, ‖(M * (E.B * E.B)) k k‖ ≤
        ∑ p : Fin N × Fin N, ‖(M * E.B) p.1 p.2‖ * ‖E.B p.2 p.1‖ :=
      (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq
        (Fintype.sum_prod_type (fun p : Fin N × Fin N ↦ ‖(M * E.B) p.1 p.2‖ * ‖E.B p.2 p.1‖)).symm
    have hs1 : ∑ p : Fin N × Fin N, ‖(M * E.B) p.1 p.2‖ ^ 2 ≤
        (4 / 3) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ l : Fin N, ∑ k : Fin N, ‖(M * E.B) k l‖ ^ 2
          ≤ ∑ l : Fin N, (4 / 3) ^ 2 * ∑ k : Fin N, ‖E.B k l‖ ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ hcol l
        _ = (4 / 3) ^ 2 * ∑ l : Fin N, ∑ k : Fin N, ‖E.B k l‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (4 / 3) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2 := by rw [Finset.sum_comm]
    have hs2 : ∑ p : Fin N × Fin N, ‖E.B p.2 p.1‖ ^ 2 =
        ∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _))).mp ?_
    calc (∑ k : Fin N, ‖(M * (E.B * E.B)) k k‖) ^ 2
        ≤ (∑ p : Fin N × Fin N, ‖(M * E.B) p.1 p.2‖ * ‖E.B p.2 p.1‖) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1 2
      _ ≤ (∑ p : Fin N × Fin N, ‖(M * E.B) p.1 p.2‖ ^ 2) *
            (∑ p : Fin N × Fin N, ‖E.B p.2 p.1‖ ^ 2) := hcs
      _ ≤ ((4 / 3) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2) *
            (∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2) := by
          rw [hs2]; exact mul_le_mul_of_nonneg_right hs1
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ((4 / 3) * ∑ k : Fin N, ∑ l : Fin N, ‖E.B k l‖ ^ 2) ^ 2 := by ring
  have hpt (k : Fin N) : ‖M k k - m‖ ≤ ‖E.B k k‖ + ‖(M * (E.B * E.B)) k k‖ := by
    have hk := congrFun (congrFun h2nd k) k
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.add_apply,
      Matrix.neg_apply, smul_eq_mul, mul_one] at hk
    rw [hk]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hm1)
        (norm_nonneg _)).trans_eq (one_mul _)
    · rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hm1)
        (norm_nonneg _)).trans_eq (one_mul _)
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  calc ‖∑ k : Fin N, (M k k - m)‖ / (N : ℝ)
      ≤ (∑ k : Fin N, (‖E.B k k‖ + ‖(M * (E.B * E.B)) k k‖)) / (N : ℝ) :=
        div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hpt k))
          hNpos.le
    _ = (∑ k : Fin N, ‖E.B k k‖) / (N : ℝ) + (∑ k : Fin N, ‖(M * (E.B * E.B)) k k‖) / (N : ℝ) := by
        rw [Finset.sum_add_distrib, add_div]
    _ ≤ C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
          (4 / 3) * (C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)) :=
        add_le_add E.hB_diag ((div_le_div_of_nonneg_right hMBB_sum hNpos.le).trans
          (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left E.hB_frob (by norm_num)))
    _ = (7 / 3) * C_B * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by ring

/-- Core fluctuation-averaged Dobrushin bound valid for ALL `3 / 2 ≤ z.re`, `0 < z.im ≤ 2`:
bounds the cubic residual `q = vbar - m² vbar - m vbar²` by `(18 / 50000) * ‖vbar‖² + B₀`
and gives the sharp entrywise bound on every two-step-adjacent pair `(a, b)`. -/
theorem strong_dobrushin_q_bound {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {z : ℂ} (hz : 0 < z.im)
    {ε_R ε_det ε_F ε_avg : ℝ} (hεR_nn : 0 ≤ ε_R) (hεdet_nn : 0 ≤ ε_det)
    (hεF_nn : 0 ≤ ε_F)
    (hΛ_ap : ∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000)
    (hschur_all : ∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      let MC := (blockResolvent E.B z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      ∀ a b : {x // x ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.val k : ℂ) *
            (E.res g z k k - blockResolvent E.B z k k) else 0)‖ ≤ ε_R)
    (hfluct_pt : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_F)
    (hdet_pt : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖((E.res g z i i)⁻¹ - (blockResolvent E.B z i i)⁻¹) +
        (∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_det)
    (hfluct_avg : ‖(N : ℂ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ,
      rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_avg) :
    let c₀ : ℝ := min c₁ (1 / 2)
    let M := blockResolvent E.B z
    let m := resolventTransform (semicircleReal 0 1) z
    let vbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - M k k)
    let S : ℝ := ε_F + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) + 3 * c₃ / N
    let B₀ : ℝ :=
      ε_avg + 2 * ε_det + 12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
        112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2
    ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ ≤ (18 / 50000) * ‖vbar‖ ^ 2 + B₀ ∧
    ∀ a b : Fin N, twoStepAdj E.T a b →
      ‖E.res g z a b - M a b‖ ≤ 17 * ‖vbar‖ + (12288 / c₀ + 24) * ε_R := by
  intro c₀ M m vbar S B₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp E.hN)
  have hc₀_pos : 0 < c₀ := lt_min E.hc₁ (by norm_num)
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_right _ _
  have hB_le8 : ‖E.B‖ ≤ 1 / 8 := hB_op.trans (min_le_right _ _)
  have hB_lec : ‖E.B‖ ≤ c₀ / 10 ^ 7 := hB_op.trans (min_le_left _ _)
  have hc3_le100 : c₃ / N ≤ 1 / 100 := hc3N.trans (min_le_right _ _)
  have hc3_lec : c₃ / N ≤ c₀ / 10 ^ 7 := hc3N.trans (min_le_left _ _)
  have heq_rel := equivalence_twoStepAdj_of_goodGraph E.hT
  set B_op := ‖E.B‖
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  have hM_sub_op : ‖M - m • 1‖ ≤ (4 / 3) * B_op :=
    l2_opNorm_blockResolvent_sub_le E.hB_herm (by linarith) hz
  have hM_pt_sub (a b : Fin N) : ‖M a b - (if a = b then m else 0)‖ ≤ 2 * B_op := by
    have h1 := (Matrix.norm_apply_le_l2_opNorm (M - m • 1) a b).trans hM_sub_op
    have heq : (M - m • 1) a b = M a b - if a = b then m else 0 := by
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [heq] at h1; linarith [norm_nonneg E.B]
  have hM_pt (a b : Fin N) : ‖M a b‖ ≤ 4 / 3 := by
    have h1 := hM_pt_sub a b
    have h2 : ‖if a = b then m else 0‖ ≤ 1 := by split_ifs <;> simp [hm1]
    have htri := norm_add_le (M a b - if a = b then m else 0) (if a = b then m else 0)
    rw [sub_add_cancel] at htri; linarith
  have hG_pt (a b : Fin N) : ‖E.res g z a b‖ ≤ 2 := by
    have htri := norm_add_le (E.res g z a b - M a b) (M a b)
    rw [sub_add_cancel] at htri; linarith [hΛ_ap a b, hM_pt a b]
  let v (k : Fin N) : ℂ := E.res g z k k - M k k
  let w (k : Fin N) : ℂ := v k - vbar
  set U : ℝ := Finset.univ.sup' hneN fun k ↦ ‖w k‖
  have hU_le (k : Fin N) : ‖w k‖ ≤ U := Finset.le_sup' (f := fun k ↦ ‖w k‖) (Finset.mem_univ k)
  have hU_nn : 0 ≤ U := (norm_nonneg (w ⟨0, E.hN⟩)).trans (hU_le ⟨0, E.hN⟩)
  have hv_le (k : Fin N) : ‖v k‖ ≤ ‖vbar‖ + U := by
    have h1 : v k = vbar + w k := by dsimp only [w]; ring
    rw [h1]; exact (norm_add_le _ _).trans (add_le_add le_rfl (hU_le k))
  have hvbar_ap : ‖vbar‖ ≤ c₀ / 10000 := by
    dsimp only [vbar]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, v k‖
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (c₀ / 10000) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hΛ_ap k k)) (by positivity)
      _ = c₀ / 10000 := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hU_ap : U ≤ 2 * (c₀ / 10000) := Finset.sup'_le hneN _ fun k _ ↦
    (norm_sub_le (v k) vbar).trans (by linarith only [hΛ_ap k k, hvbar_ap])
  have hsum_s_le (a : Fin N) : ∑ j : Fin N, E.s a j ≤ 2 := by
    linarith [(le_abs_self _).trans (E.hs_row a)]
  have hd_diff (a : Fin N) :
      ‖(∑ k : Fin N, (E.s a k : ℂ) * v k) - vbar‖ ≤ (c₃ / N) * ‖vbar‖ + 2 * U := by
    have heq : (∑ k : Fin N, (E.s a k : ℂ) * v k) - vbar =
        (((∑ k : Fin N, E.s a k) - 1 : ℝ) : ℂ) * vbar + ∑ k : Fin N, (E.s a k : ℂ) * w k := by
      have h1 : ∑ k : Fin N, (E.s a k : ℂ) * v k =
          (∑ k : Fin N, (E.s a k : ℂ)) * vbar + ∑ k : Fin N, (E.s a k : ℂ) * w k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
      rw [h1]; push_cast; ring
    rw [heq]
    have h1 : ‖(((∑ k : Fin N, E.s a k) - 1 : ℝ) : ℂ) * vbar‖ ≤ (c₃ / N) * ‖vbar‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (E.hs_row a) (norm_nonneg _)
    have h2 : ‖∑ k : Fin N, (E.s a k : ℂ) * w k‖ ≤ 2 * U := by
      calc ‖∑ k : Fin N, (E.s a k : ℂ) * w k‖
          ≤ ∑ k : Fin N, E.s a k * U := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
              exact mul_le_mul_of_nonneg_left (hU_le k) (E.hs_nonneg _ _))
        _ = (∑ k : Fin N, E.s a k) * U := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * U := mul_le_mul_of_nonneg_right (hsum_s_le a) hU_nn
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hd_norm (a : Fin N) : ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖ ≤ 2 * (‖vbar‖ + U) := by
    calc ‖∑ k : Fin N, (E.s a k : ℂ) * v k‖
        ≤ ∑ k : Fin N, E.s a k * (‖vbar‖ + U) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (E.hs_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left (hv_le k) (E.hs_nonneg _ _))
      _ = (∑ k : Fin N, E.s a k) * (‖vbar‖ + U) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (‖vbar‖ + U) := mul_le_mul_of_nonneg_right (hsum_s_le a) (by positivity)
  have hblk_exp (i : Fin N) :
      let C := comp E.T i
      ∀ a b : {x // x ∈ C},
        ‖(E.res g z a.val b.val - M a.val b.val) -
          ∑ c : {x // x ∈ C}, M a.val c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) *
            E.res g z c.val b.val‖ ≤ 24 * ε_R := by
    intro C a b
    let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
      (Subtype.val : {x // x ∈ C} → Fin N)
    let MC := M.submatrix (Subtype.val : {x // x ∈ C} → Fin N)
      (Subtype.val : {x // x ∈ C} → Fin N)
    have hschur := hschur_all i
    have hres_blk := congrFun (congrFun (block_res_B_sub_eq E g hz i) a) b
    have hcardC : (Fintype.card {x // x ∈ C} : ℝ) ≤ 3 := by
      rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT i
    let RC (c d : {x // x ∈ C}) : ℂ :=
      (GC⁻¹ - MC⁻¹) c d + if c = d then ∑ k : Fin N, (E.s c.val k : ℂ) * v k else 0
    have hdiff : (E.res g z a.val b.val - M a.val b.val) -
        ∑ c : {x // x ∈ C}, M a.val c.val * (∑ k : Fin N,
            (E.s c.val k : ℂ) * v k) * E.res g z c.val b.val =
        - ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
            M a.val c.val * RC c d * E.res g z d.val b.val := by
      have h1 : E.res g z a.val b.val - M a.val b.val =
          - ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
              M a.val c.val * (GC⁻¹ - MC⁻¹) c d * E.res g z d.val b.val := by
        have h' := hres_blk
        simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.neg_apply,
          Matrix.mul_apply, Finset.mul_sum] at h'
        rw [h']; congr 1
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
          rw [Matrix.sub_apply]; dsimp only [GC, MC, M]; ring
      have h2 : ∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C},
            M a.val c.val * (if c = d then ∑ k : Fin N, (E.s c.val k : ℂ) * v k else 0) *
              E.res g z d.val b.val =
          ∑ c : {x // x ∈ C}, M a.val c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) *
            E.res g z c.val b.val := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single c (fun d _ hdc ↦ by simp [hdc.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      rw [h1, ← h2]
      have hcomb (c d : {x // x ∈ C}) :
          M a.val c.val * RC c d * E.res g z d.val b.val =
          M a.val c.val * (GC⁻¹ - MC⁻¹) c d * E.res g z d.val b.val +
          M a.val c.val * (if c = d then ∑ k : Fin N, (E.s c.val k : ℂ) * v k else 0) *
            E.res g z d.val b.val := by dsimp only [RC]; ring
      simp_rw [hcomb, Finset.sum_add_distrib]; ring
    rw [hdiff, norm_neg]
    calc ‖∑ c : {x // x ∈ C}, ∑ d : {x // x ∈ C}, M a.val c.val * RC c d * E.res g z d.val b.val‖
        ≤ ∑ _c : {x // x ∈ C}, ∑ _d : {x // x ∈ C}, (4 / 3) * ε_R * 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ by
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul (hM_pt a.val c.val) (hschur c d) (norm_nonneg _)
                (by positivity)) (hG_pt d.val b.val) (norm_nonneg _) (by positivity)))
      _ = (Fintype.card {x // x ∈ C} : ℝ) ^ 2 * ((4 / 3) * ε_R * 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 ^ 2 * ((4 / 3) * ε_R * 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardC 2) (by positivity)
      _ = 24 * ε_R := by ring
  let r' (i : Fin N) : ℂ :=
    v i - m ^ 2 * (∑ k : Fin N, (E.s i k : ℂ) * v k) - m * vbar ^ 2
  have hr'_core (i : Fin N) :
      let di := ∑ k : Fin N, (E.s i k : ℂ) * v k
      ‖m * (di * v i - vbar ^ 2)‖ ≤ (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
    intro di
    have hc₃ := E.hc₃
    have hdecomp : di * v i - vbar ^ 2 = (di - vbar) * v i + vbar * w i := by
      dsimp only [w]; ring
    have hnorm1 : ‖di * v i - vbar ^ 2‖ ≤
        ((c₃ / N) * ‖vbar‖ + 2 * U) * (‖vbar‖ + U) + ‖vbar‖ * U := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul (hd_diff i) (hv_le i) (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hU_le i) (norm_nonneg _)
    have hvu_le2 : ‖vbar‖ + U ≤ 2 := by linarith only [hvbar_ap, hU_ap, hc₀_le]
    calc ‖m * (di * v i - vbar ^ 2)‖ = ‖m‖ * ‖di * v i - vbar ^ 2‖ := norm_mul _ _
      _ ≤ 1 * ‖di * v i - vbar ^ 2‖ := mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
      _ = ‖di * v i - vbar ^ 2‖ := one_mul _
      _ ≤ ((c₃ / N) * ‖vbar‖ + 2 * U) * (‖vbar‖ + U) + ‖vbar‖ * U := hnorm1
      _ ≤ (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
          have hvu : (c₃ / N) * ‖vbar‖ * (‖vbar‖ + U) ≤ (2 * c₃ / N) * ‖vbar‖ := by
            have h2c : (2 * c₃ / N) * ‖vbar‖ = 2 * ((c₃ / N) * ‖vbar‖) := by ring
            have hnn : 0 ≤ (c₃ / N) * ‖vbar‖ := by positivity
            nlinarith only [hvu_le2, hnn, h2c]
          nlinarith only [hvu, hU_nn, norm_nonneg vbar]
  have hr'_all (i : Fin N) :
      ‖r' i‖ ≤ 28 * B_op * (‖vbar‖ + U) + (2 * c₃ / N) * ‖vbar‖ +
        3 * (‖vbar‖ + U) * U + 24 * ε_R := by
    let C := comp E.T i
    have hiC : i ∈ C := by
      change i ∈ comp E.T i; rw [comp_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_rel.refl i⟩
    have h1 := hblk_exp i ⟨i, hiC⟩ ⟨i, hiC⟩
    let di := ∑ k : Fin N, (E.s i k : ℂ) * v k
    have hsplit_sum : ∑ c : {x // x ∈ C}, M i c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) *
          E.res g z c.val i =
        M i i * di * E.res g z i i +
        ∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
          M i c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) * E.res g z c.val i :=
      (Finset.add_sum_erase Finset.univ
        (fun c : {x // x ∈ C} ↦ M i c.val * (∑ k : Fin N,
            (E.s c.val k : ℂ) * v k) * E.res g z c.val i)
        (Finset.mem_univ ⟨i, hiC⟩)).symm
    have hoff_sum : ‖∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
        M i c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) * E.res g z c.val i‖ ≤
        16 * B_op * (‖vbar‖ + U) := by
      have hcard_er : ((Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C})).card : ℝ) ≤ 2 := by
        have h1 : (Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C})).card = C.card - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
        have h2 : C.card ≤ 3 := card_comp_le_three_of_goodGraph E.hT i
        rw [h1]; exact_mod_cast (show C.card - 1 ≤ 2 by omega)
      calc ‖∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
              M i c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) * E.res g z c.val i‖
          ≤ ∑ _c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
              (2 * B_op) * (2 * (‖vbar‖ + U)) * 2 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦ by
              have hne : i ≠ c.val := fun heq ↦ (Finset.ne_of_mem_erase hc) (Subtype.ext heq.symm)
              have hMic : ‖M i c.val‖ ≤ 2 * B_op := by simpa [hne] using hM_pt_sub i c.val
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul hMic (hd_norm c.val) (norm_nonneg _) (by positivity))
                (hG_pt c.val i) (norm_nonneg _) (by positivity))
        _ = ((Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C})).card : ℝ) *
              ((2 * B_op) * (2 * (‖vbar‖ + U)) * 2) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((2 * B_op) * (2 * (‖vbar‖ + U)) * 2) :=
            mul_le_mul_of_nonneg_right hcard_er (by positivity)
        _ = 16 * B_op * (‖vbar‖ + U) := by ring
    have hdiag_diff : ‖M i i * di * E.res g z i i - m ^ 2 * di - m * vbar ^ 2‖ ≤
        12 * B_op * (‖vbar‖ + U) + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
      have hid : M i i * di * E.res g z i i - m ^ 2 * di - m * vbar ^ 2 =
          (M i i - m) * di * E.res g z i i + m * di * (M i i - m) + m * (di * v i - vbar ^ 2) := by
        have hG : E.res g z i i = M i i + v i := by dsimp only [v]; ring
        rw [hG]; ring
      rw [hid]
      have hMii : ‖M i i - m‖ ≤ 2 * B_op := by simpa using hM_pt_sub i i
      have hterm1 : ‖(M i i - m) * di * E.res g z i i‖ ≤ 8 * B_op * (‖vbar‖ + U) := by
        rw [norm_mul, norm_mul]
        calc ‖M i i - m‖ * ‖di‖ * ‖E.res g z i i‖
            ≤ (2 * B_op) * (2 * (‖vbar‖ + U)) * 2 :=
              mul_le_mul (mul_le_mul hMii (hd_norm i) (norm_nonneg _) (by positivity)) (hG_pt i i)
                (norm_nonneg _) (by positivity)
          _ = 8 * B_op * (‖vbar‖ + U) := by ring
      have hterm2 : ‖m * di * (M i i - m)‖ ≤ 4 * B_op * (‖vbar‖ + U) := by
        rw [norm_mul, norm_mul]
        calc ‖m‖ * ‖di‖ * ‖M i i - m‖
            ≤ 1 * (2 * (‖vbar‖ + U)) * (2 * B_op) :=
              mul_le_mul (mul_le_mul hm1 (hd_norm i) (norm_nonneg _) zero_le_one) hMii
                (norm_nonneg _) (by positivity)
          _ = 4 * B_op * (‖vbar‖ + U) := by ring
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hterm1 hterm2)) (hr'_core i))).trans (by linarith)
    have hrew : r' i =
        (v i - ∑ c : {x // x ∈ C}, M i c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) *
          E.res g z c.val i) +
        (M i i * di * E.res g z i i - m ^ 2 * di - m * vbar ^ 2) +
        ∑ c ∈ Finset.univ.erase (⟨i, hiC⟩ : {x // x ∈ C}),
          M i c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) * E.res g z c.val i := by
      dsimp only [r']; rw [hsplit_sum]; ring
    rw [hrew]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 hdiag_diff)) hoff_sum)).trans (by linarith)
  let q : ℂ := vbar - m ^ 2 * vbar - m * vbar ^ 2
  have hq_eq : q = (N : ℂ)⁻¹ * ∑ i : Fin N, r' i +
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j) := by
    have hsum_r : ∑ i : Fin N, r' i =
        (∑ i : Fin N, v i) - m ^ 2 * (∑ i : Fin N, ∑ k : Fin N, (E.s i k : ℂ) * v k) -
          (N : ℂ) * (m * vbar ^ 2) := by
      simp only [r', Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have hswap : ∑ i : Fin N, ∑ k : Fin N, (E.s i k : ℂ) * v k =
        (∑ j : Fin N, v j) + ∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]; push_cast; ring
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
    have hv_sum : (N : ℂ) * vbar = ∑ i : Fin N, v i := by
      dsimp only [vbar, v]; field_simp [hNne]
    dsimp only [q]; rw [hsum_r, hswap, ← hv_sum]; field_simp [hNne]; ring
  have hcol_err :
      ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j)‖ ≤
      (c₃ / N) * (‖vbar‖ + U) := by
    have hc₃ := E.hc₃
    have hcol (j : Fin N) : |∑ i : Fin N, E.s i j - 1| ≤ c₃ / N := by
      simpa only [E.hs_symm] using E.hs_row j
    rw [norm_mul, norm_pow, norm_mul, norm_inv, Complex.norm_natCast]
    calc ‖m‖ ^ 2 * ((N : ℝ)⁻¹ * ‖∑ j : Fin N, (((∑ i : Fin N, E.s i j) - 1 : ℝ) : ℂ) * v j‖)
        ≤ 1 ^ 2 * ((N : ℝ)⁻¹ * ∑ _j : Fin N, ((c₃ / N) * (‖vbar‖ + U))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm1 2) (mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hcol j) (hv_le j) (norm_nonneg _) (by positivity)))
            (by positivity)) (by positivity) (by norm_num)
      _ = (c₃ / N) * (‖vbar‖ + U) := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  let R_all : ℝ :=
    28 * B_op * (‖vbar‖ + U) + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U + 24 * ε_R
  have hq_all : ‖q‖ ≤ R_all + (c₃ / N) * (‖vbar‖ + U) := by
    rw [hq_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ hcol_err)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, r' i‖
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, R_all := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hr'_all i)) (by positivity)
      _ = R_all := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
  have hw_avg : (N : ℂ)⁻¹ * ∑ j : Fin N, w j = 0 := by
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.hN.ne'
    have hv_sum : (N : ℂ) * vbar = ∑ i : Fin N, v i := by
      dsimp only [vbar, v]; field_simp [hNne]
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hv_sum, sub_self, mul_zero]
  have hw_res (k : Fin N) :
      ‖w k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * w j‖ ≤
        2 * R_all + (c₃ / N) * (‖vbar‖ + U) + (c₃ / N) * ‖vbar‖ := by
    have hid : w k - m ^ 2 * ∑ j : Fin N, (E.s k j : ℂ) * w j =
        r' k - q + m ^ 2 * (((∑ j : Fin N, E.s k j) - 1 : ℝ) : ℂ) * vbar := by
      have h1 : ∑ j : Fin N, (E.s k j : ℂ) * w j =
          (∑ j : Fin N, (E.s k j : ℂ) * v j) - (∑ j : Fin N, (E.s k j : ℂ)) * vbar := by
        simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      dsimp only [r', q, w]; rw [h1, ← Complex.ofReal_sum]; push_cast; ring
    rw [hid]
    have hrow_vbar :
        ‖m ^ 2 * (((∑ j : Fin N, E.s k j) - 1 : ℝ) : ℂ) * vbar‖ ≤ (c₃ / N) * ‖vbar‖ := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖m‖ ^ 2 * |∑ j : Fin N, E.s k j - 1| * ‖vbar‖
          ≤ 1 ^ 2 * (c₃ / N) * ‖vbar‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm1 2) (E.hs_row k) (abs_nonneg _)
              (by norm_num)) (norm_nonneg _)
        _ = (c₃ / N) * ‖vbar‖ := by ring
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hr'_all k) hq_all)) hrow_vbar)).trans (by linarith)
  have hU_dob : U ≤ (8 / c₀) * (2 * R_all + (c₃ / N) * (‖vbar‖ + U) + (c₃ / N) * ‖vbar‖) :=
    Finset.sup'_le hneN _ fun k _ ↦ by
      have h1 := dobrushin_inf_sub_avg_le E hN_dob hm1 hw_res k
      rw [hw_avg, sub_zero, norm_zero, mul_zero, add_zero] at h1; exact h1
  have hU_le_tight : U ≤ (1 / 10000) * ‖vbar‖ + (768 / c₀) * ε_R := by
    have hvu_ap : ‖vbar‖ + U ≤ 3 * c₀ / 10000 := by linarith only [hvbar_ap, hU_ap]
    have hc3_nn : 0 ≤ c₃ / N := div_nonneg E.hc₃ hNpos.le
    have hB_nn : 0 ≤ B_op := norm_nonneg _
    have hcoeff_v : (8 / c₀) * (56 * B_op + 6 * (c₃ / N)) ≤ 1 / 20000 := by
      have h1 : 56 * B_op + 6 * (c₃ / N) ≤ 62 * (c₀ / 10 ^ 7) := by linarith only [hB_lec, hc3_lec]
      calc (8 / c₀) * (56 * B_op + 6 * (c₃ / N))
          ≤ (8 / c₀) * (62 * (c₀ / 10 ^ 7)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 496 / 10 ^ 7 := by field_simp [hc₀_pos.ne']; ring
        _ ≤ 1 / 20000 := by norm_num
    have hcoeff_U : (8 / c₀) * (56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U)) ≤ 1 / 2 := by
      have h1 : 56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U) ≤
          57 * (c₀ / 10 ^ 7) + 18 * (c₀ / 10000) := by linarith only [hB_lec, hc3_lec, hvu_ap]
      calc (8 / c₀) * (56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U))
          ≤ (8 / c₀) * (57 * (c₀ / 10 ^ 7) + 18 * (c₀ / 10000)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 456 / 10 ^ 7 + 144 / 10000 := by field_simp [hc₀_pos.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    have hexp : (8 / c₀) * (2 * R_all + (c₃ / N) * (‖vbar‖ + U) + (c₃ / N) * ‖vbar‖) =
        ((8 / c₀) * (56 * B_op + 6 * (c₃ / N))) * ‖vbar‖ +
        ((8 / c₀) * (56 * B_op + (c₃ / N) + 6 * (‖vbar‖ + U))) * U + (384 / c₀) * ε_R := by
      dsimp only [R_all]; ring
    have h1 := mul_le_mul_of_nonneg_right hcoeff_v (norm_nonneg vbar)
    have h2 := mul_le_mul_of_nonneg_right hcoeff_U hU_nn
    have h384 : 2 * ((384 / c₀) * ε_R) = (768 / c₀) * ε_R := by ring
    rw [hexp] at hU_dob; linarith only [hU_dob, h1, h2, h384]
  have hr'_fluct_split (i : Fin N) (hi : i ∉ blockVerts E.T) :
      ‖r' i + m ^ 2 * rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤
        (‖vbar‖ + U) * ε_F + 2 * ε_det + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U := by
    set F_i := rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g
    set di := ∑ k : Fin N, (E.s i k : ℂ) * v k
    set D_i := ((E.res g z i i)⁻¹ - (M i i)⁻¹) + di - F_i
    have hMii : M i i = m := blockResolvent_B_diag_eq_of_notMem E hz hi
    have hm_ne : m ≠ 0 := by
      have him : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
      intro h0; rw [h0] at him; simp at him
    have hG_ne : E.res g z i i ≠ 0 := by
      have him : 0 < (E.res g z i i).im := by
        rw [E.res_def]
        exact (E.isHermitian_mat g).im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
      intro h0; rw [h0] at him; simp at him
    have hG_eq : E.res g z i i = m + v i := by dsimp only [v]; rw [hMii]; ring
    have hmul_id : v i - m * di * (m + v i) = -m * (m + v i) * (F_i + D_i) := by
      have hFD : F_i + D_i = ((E.res g z i i)⁻¹ - m⁻¹) + di := by dsimp only [D_i]; rw [hMii]; ring
      rw [hFD, ← hG_eq]
      have hinv : -m * E.res g z i i * ((E.res g z i i)⁻¹ - m⁻¹) = v i := by
        rw [mul_sub, mul_assoc, mul_inv_cancel₀ hG_ne, mul_one, mul_comm (-m), mul_assoc,
          neg_mul, mul_inv_cancel₀ hm_ne, hG_eq]; ring
      linear_combination -hinv
    have hrew : r' i + m ^ 2 * F_i =
        -(m * v i * F_i) - m * (m + v i) * D_i + m * (di * v i - vbar ^ 2) := by
      dsimp only [r', di]; linear_combination hmul_id
    rw [hrew]
    have ht1 : ‖-(m * v i * F_i)‖ ≤ (‖vbar‖ + U) * ε_F := by
      rw [norm_neg, norm_mul, norm_mul]
      calc ‖m‖ * ‖v i‖ * ‖F_i‖ ≤ 1 * (‖vbar‖ + U) * ε_F :=
            mul_le_mul (mul_le_mul hm1 (hv_le i) (norm_nonneg _) zero_le_one)
              (hfluct_pt i hi) (norm_nonneg _) (by positivity)
        _ = (‖vbar‖ + U) * ε_F := by ring
    have ht2 : ‖m * (m + v i) * D_i‖ ≤ 2 * ε_det := by
      rw [norm_mul, norm_mul, ← hG_eq]
      calc ‖m‖ * ‖E.res g z i i‖ * ‖D_i‖ ≤ 1 * 2 * ε_det :=
            mul_le_mul (mul_le_mul hm1 (hG_pt i i) (norm_nonneg _) zero_le_one)
              (hdet_pt i hi) (norm_nonneg _) (by norm_num)
        _ = 2 * ε_det := by ring
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ht1 ht2)) (hr'_core i))).trans (by linarith)
  have hq_sharp : ‖q‖ ≤ ε_avg + 2 * ε_det + S * (‖vbar‖ + U) + 3 * (‖vbar‖ + U) * U +
      12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) := by
    let F_ext (i : Fin N) : ℂ :=
      if i ∈ blockVerts E.T then 0 else rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g
    have hsum_F : ∑ i : Fin N, F_ext i =
        ∑ i ∈ (blockVerts E.T)ᶜ, rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g := by
      rw [← Finset.sum_add_sum_compl (blockVerts E.T),
        Finset.sum_eq_zero (fun i hi ↦ by simp [F_ext, hi]), zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [F_ext, Finset.mem_compl.mp hi]
    have hsplit_r : (N : ℂ)⁻¹ * ∑ i : Fin N, r' i =
        -(m ^ 2 * ((N : ℂ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ,
          rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g)) +
        (N : ℂ)⁻¹ * ∑ i : Fin N, (r' i + m ^ 2 * F_ext i) := by
      rw [← hsum_F, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hfavg_bd : ‖-(m ^ 2 * ((N : ℂ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g))‖ ≤ ε_avg := by
      rw [norm_neg, norm_mul, norm_pow]
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hm1) hfluct_avg (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have hpt_bd (i : Fin N) : ‖r' i + m ^ 2 * F_ext i‖ ≤
        ((‖vbar‖ + U) * ε_F + 2 * ε_det + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U) +
        if i ∈ blockVerts E.T then 4 * (‖vbar‖ + U) + 24 * ε_R else 0 := by
      by_cases hi : i ∈ blockVerts E.T
      · simp only [F_ext, hi, ↓reduceIte, mul_zero, add_zero]
        have h28 : 28 * B_op * (‖vbar‖ + U) ≤ 4 * (‖vbar‖ + U) :=
          mul_le_mul_of_nonneg_right (by linarith only [hB_le8]) (by positivity)
        have hnn1 : 0 ≤ (‖vbar‖ + U) * ε_F := by positivity
        linarith only [hr'_all i, h28, hnn1, hεdet_nn]
      · simp only [F_ext, hi, ↓reduceIte, add_zero]
        exact hr'_fluct_split i hi
    have hbv : ((blockVerts E.T).card : ℝ) / (N : ℝ) ≤
        14 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
      have hcard := card_blockVerts_le E.hN E.hε E.hT
      calc ((blockVerts E.T).card : ℝ) / (N : ℝ)
          ≤ (14 * (N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hcard hNpos.le
        _ = 14 * ((N : ℝ) ^ ((2 : ℝ) / 3 - min ε 1 / 8) / (N : ℝ)) := by ring
        _ = 14 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
            congr 2; ring
    have havg_bd : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (r' i + m ^ 2 * F_ext i)‖ ≤
        ((‖vbar‖ + U) * ε_F + 2 * ε_det + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U) +
        (14 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) * (4 * (‖vbar‖ + U) + 24 * ε_R) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (r' i + m ^ 2 * F_ext i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
              (((‖vbar‖ + U) * ε_F + 2 * ε_det + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U) +
                if i ∈ blockVerts E.T then 4 * (‖vbar‖ + U) + 24 * ε_R else 0) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun i _ ↦ hpt_bd i)) (by positivity)
        _ = ((‖vbar‖ + U) * ε_F + 2 * ε_det + (2 * c₃ / N) * ‖vbar‖ + 3 * (‖vbar‖ + U) * U) +
              (((blockVerts E.T).card : ℝ) / (N : ℝ)) * (4 * (‖vbar‖ + U) + 24 * ε_R) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, ← mul_assoc, inv_mul_eq_div]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hbv (by positivity))
    have h24_amgm : (14 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)) * (24 * ε_R) ≤
        12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) := by
      set β : ℝ := 14 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8)
      have hβ2 : 12 * β ^ 2 = 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) := by
        dsimp only [β]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
        have : (-(1 : ℝ) / 3 - min ε 1 / 8) * (2 : ℕ) = -(2 : ℝ) / 3 - min ε 1 / 4 := by
          push_cast; ring
        rw [this]; ring
      nlinarith only [sq_nonneg (β - ε_R), hβ2]
    have hc3_v : (2 * c₃ / N) * ‖vbar‖ + (c₃ / N) * (‖vbar‖ + U) ≤
        (3 * c₃ / N) * (‖vbar‖ + U) := by
      have hc3_nn : 0 ≤ c₃ / N := div_nonneg E.hc₃ hNpos.le
      rw [show 2 * c₃ / (N : ℝ) = 2 * (c₃ / N) by ring,
        show 3 * c₃ / (N : ℝ) = 3 * (c₃ / N) by ring]
      nlinarith only [hU_nn, hc3_nn]
    rw [hq_eq, hsplit_r]
    have htri := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hfavg_bd havg_bd)) hcol_err)
    dsimp only [S]
    linarith only [htri, h24_amgm, hc3_v]
  have hq_quad : ‖q‖ ≤ (18 / 50000) * ‖vbar‖ ^ 2 + B₀ := by
    set α : ℝ := (768 / c₀) * ε_R
    have hS_nn : 0 ≤ S := by
      have hc₃ := E.hc₃; dsimp only [S]; positivity
    have hU_sq : 3 * (‖vbar‖ + U) * U ≤
        (17 / 50000) * ‖vbar‖ ^ 2 + 112506 * α ^ 2 := by
      have h1 : 3 * ‖vbar‖ * U ≤ (3 / 10000) * ‖vbar‖ ^ 2 + 3 * ‖vbar‖ * α := by
        nlinarith only [hU_le_tight, norm_nonneg vbar]
      have h_amgm : 3 * ‖vbar‖ * α ≤ (1 / 50000) * ‖vbar‖ ^ 2 + 112500 * α ^ 2 := by
        nlinarith only [sq_nonneg (‖vbar‖ - 75000 * α)]
      have h2 : 3 * U ^ 2 ≤ 6 * ((1 / 10000) * ‖vbar‖) ^ 2 + 6 * α ^ 2 := by
        have hsq : U ^ 2 ≤ ((1 / 10000) * ‖vbar‖ + α) ^ 2 :=
          pow_le_pow_left₀ hU_nn hU_le_tight 2
        nlinarith only [hsq, sq_nonneg ((1 / 10000) * ‖vbar‖ - α)]
      nlinarith only [h1, h_amgm, h2, sq_nonneg ‖vbar‖]
    have hS_lin : S * (‖vbar‖ + U) ≤ (1 / 50000) * ‖vbar‖ ^ 2 + 50001 * S ^ 2 + α ^ 2 := by
      have h1 : S * (‖vbar‖ + U) ≤ 2 * S * ‖vbar‖ + S * α := by
        nlinarith only [hU_le_tight, hS_nn, norm_nonneg vbar]
      have h2 : 2 * S * ‖vbar‖ ≤ (1 / 50000) * ‖vbar‖ ^ 2 + 50000 * S ^ 2 := by
        nlinarith only [sq_nonneg (‖vbar‖ - 50000 * S)]
      have h3 : S * α ≤ S ^ 2 + α ^ 2 := by
        nlinarith only [sq_nonneg (S - α), sq_nonneg S, sq_nonneg α]
      linarith only [h1, h2, h3]
    have hα_sq : α ^ 2 = (768 / c₀) ^ 2 * ε_R ^ 2 := by dsimp only [α]; ring
    dsimp only [B₀]
    nlinarith only [hq_sharp, hU_sq, hS_lin, hα_sq, sq_nonneg ‖vbar‖]
  refine ⟨hq_quad, fun a b hab ↦ ?_⟩
  let C := comp E.T a
  have haC : a ∈ C := by
    change a ∈ comp E.T a; rw [comp_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, heq_rel.refl a⟩
  have hbC : b ∈ C := by
    change b ∈ comp E.T a; rw [comp_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hab⟩
  have hcardC : (Fintype.card {x // x ∈ C} : ℝ) ≤ 3 := by
    rw [Fintype.card_coe]; exact_mod_cast card_comp_le_three_of_goodGraph E.hT a
  have h1 := hblk_exp a ⟨a, haC⟩ ⟨b, hbC⟩
  have hsum_bd : ‖∑ c : {x // x ∈ C}, M a c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) *
      E.res g z c.val b‖ ≤ 16 * (‖vbar‖ + U) := by
    calc ‖∑ c : {x // x ∈ C}, M a c.val * (∑ k : Fin N,
        (E.s c.val k : ℂ) * v k) * E.res g z c.val b‖
        ≤ ∑ _c : {x // x ∈ C}, ((4 / 3) * (2 * (‖vbar‖ + U)) * 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul (hM_pt a c.val) (hd_norm c.val) (norm_nonneg _)
              (by positivity)) (hG_pt c.val b) (norm_nonneg _) (by positivity))
      _ = (Fintype.card {x // x ∈ C} : ℝ) * ((4 / 3) * (2 * (‖vbar‖ + U)) * 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * ((4 / 3) * (2 * (‖vbar‖ + U)) * 2) :=
          mul_le_mul_of_nonneg_right hcardC (by positivity)
      _ = 16 * (‖vbar‖ + U) := by ring
  have htri := norm_add_le
    ((E.res g z a b - M a b) - ∑ c : {x // x ∈ C}, M a c.val *
      (∑ k : Fin N, (E.s c.val k : ℂ) * v k) * E.res g z c.val b)
    (∑ c : {x // x ∈ C}, M a c.val * (∑ k : Fin N, (E.s c.val k : ℂ) * v k) * E.res g z c.val b)
  rw [sub_add_cancel] at htri
  have h16 : 16 * ((768 / c₀) * ε_R) + 24 * ε_R = (12288 / c₀ + 24) * ε_R := by ring
  linarith only [htri, h1, hsum_bd, hU_le_tight, norm_nonneg vbar, h16]

/-- Fluctuation-averaged Dobrushin stability step for `3 / 2 ≤ z.re ≤ 16`, `0 < z.im ≤ 2`:
derives `‖vbar * (vbar + a)‖ ≤ (1 / 100) * ‖vbar‖² + 19 * B₀` and the sharp two-step-adjacent
entrywise bound. -/
theorem strong_dobrushin_step {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre16 : z.re ≤ 16) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {ε_R ε_det ε_F ε_avg : ℝ} (hεR_nn : 0 ≤ ε_R) (hεdet_nn : 0 ≤ ε_det) (hεF_nn : 0 ≤ ε_F)
    (hΛ_ap : ∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000)
    (hschur_all : ∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      let MC := (blockResolvent E.B z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      ∀ a b : {x // x ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.val k : ℂ) *
            (E.res g z k k - blockResolvent E.B z k k) else 0)‖ ≤ ε_R)
    (hfluct_pt : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_F)
    (hdet_pt : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖((E.res g z i i)⁻¹ - (blockResolvent E.B z i i)⁻¹) +
        (∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_det)
    (hfluct_avg : ‖(N : ℂ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ,
      rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_avg) :
    let c₀ : ℝ := min c₁ (1 / 2)
    let M := blockResolvent E.B z
    let vbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - M k k)
    let S : ℝ := ε_F + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) + 3 * c₃ / N
    let B_strong : ℝ :=
      19 * (ε_avg + 2 * ε_det + 12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
        112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2)
    ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤ (1 / 100) * ‖vbar‖ ^ 2 + B_strong ∧
    ∀ a b : Fin N, twoStepAdj E.T a b →
      ‖E.res g z a b - M a b‖ ≤ 17 * ‖vbar‖ + (12288 / c₀ + 24) * ε_R := by
  intro c₀ M vbar S B_strong
  have hcore := strong_dobrushin_q_bound E hB_op hc3N hN_dob hz hεR_nn hεdet_nn hεF_nn hΛ_ap
    hschur_all hfluct_pt hdet_pt hfluct_avg
  refine ⟨?_, hcore.2⟩
  set m := resolventTransform (semicircleReal 0 1) z
  have hm1 : ‖m‖ ≤ 1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz).le
  have hq_sc := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hq_sc
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq_sc
  have hm_low : (1 : ℝ) ≤ 19 * ‖m‖ := by
    have hmz : m * (m + z) = -1 := by linear_combination hq_sc
    have hz_le : ‖z‖ ≤ z.re + z.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      rwa [abs_of_pos (by linarith : 0 < z.re), abs_of_pos hz] at h1
    have hmz_le : ‖m + z‖ ≤ 19 :=
      (norm_add_le _ _).trans (by linarith only [hm1, hz_le, hre16, hz2])
    have h1 : (1 : ℝ) = ‖m * (m + z)‖ := by rw [hmz, norm_neg, norm_one]
    rw [norm_mul] at h1; nlinarith only [h1, hmz_le, norm_nonneg m]
  have hq_fac : vbar - m ^ 2 * vbar - m * vbar ^ 2 =
      -m * (vbar * (vbar + semicircleStabilityDenom 0 1 z)) := by
    rw [semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero]
    linear_combination vbar * hq_sc
  have hmul_q : ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ ≤
      19 * ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ := by
    have h1 : ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ =
        ‖m‖ * ‖vbar * (vbar + semicircleStabilityDenom 0 1 z)‖ := by
      rw [hq_fac, norm_mul, norm_neg]
    nlinarith only [h1, hm_low, norm_nonneg (vbar * (vbar + semicircleStabilityDenom 0 1 z))]
  have hcore1 : ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ ≤ (18 / 50000) * ‖vbar‖ ^ 2 +
      (ε_avg + 2 * ε_det + 12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
        112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2) := hcore.1
  dsimp only [B_strong]
  nlinarith only [hmul_q, hcore1, sq_nonneg ‖vbar‖]

/-- Direct linear bound on `‖vbar‖` for all `4 ≤ z.re`, `0 < z.im` (no upper bound on `z.re`):
since `‖m_sc(z)‖ ≤ 3 / z.re ≤ 3 / 4`, the factor `1 - m² - m vbar` is bounded below by `1 / 3`,
giving `‖vbar‖ ≤ 4 * B₀`. -/
theorem strong_dobrushin_step_large_re {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hB_op : ‖E.B‖ ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 8))
    (hc3N : c₃ / N ≤ min (min c₁ (1 / 2) / 10 ^ 7) (1 / 100))
    (hN_dob : 4 * (c₃ + min c₁ (1 / 2)) ≤ min c₁ (1 / 2) * N)
    {z : ℂ} (hre4 : 4 ≤ z.re) (hz : 0 < z.im)
    {ε_R ε_det ε_F ε_avg : ℝ} (hεR_nn : 0 ≤ ε_R) (hεdet_nn : 0 ≤ ε_det) (hεF_nn : 0 ≤ ε_F)
    (hΛ_ap : ∀ a b : Fin N, ‖E.res g z a b - blockResolvent E.B z a b‖ ≤ min c₁ (1 / 2) / 10000)
    (hschur_all : ∀ i : Fin N,
      let C := comp E.T i
      let GC := (E.res g z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      let MC := (blockResolvent E.B z).submatrix (Subtype.val : {x // x ∈ C} → Fin N)
        (Subtype.val : {x // x ∈ C} → Fin N)
      ∀ a b : {x // x ∈ C},
        ‖(GC⁻¹ - MC⁻¹) a b +
          (if a = b then ∑ k : Fin N, (E.s a.val k : ℂ) *
            (E.res g z k k - blockResolvent E.B z k k) else 0)‖ ≤ ε_R)
    (hfluct_pt : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_F)
    (hdet_pt : ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖((E.res g z i i)⁻¹ - (blockResolvent E.B z i i)⁻¹) +
        (∑ k : Fin N, (E.s i k : ℂ) * (E.res g z k k - blockResolvent E.B z k k)) -
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_det)
    (hfluct_avg : ‖(N : ℂ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ,
      rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ ε_avg) :
    let c₀ : ℝ := min c₁ (1 / 2)
    let M := blockResolvent E.B z
    let vbar : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, (E.res g z k k - M k k)
    let S : ℝ := ε_F + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) + 3 * c₃ / N
    let B₀ : ℝ :=
      ε_avg + 2 * ε_det + 12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
        112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2
    ‖vbar‖ ≤ 4 * B₀ := by
  intro c₀ M vbar S B₀
  have hcore := (strong_dobrushin_q_bound E hB_op hc3N hN_dob hz hεR_nn hεdet_nn hεF_nn hΛ_ap
    hschur_all hfluct_pt hdet_pt hfluct_avg).1
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 3 / 4 :=
    (norm_resolventTransform_le_div_re (by linarith) hz).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hre4)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_right _ _
  have hvbar_ap : ‖vbar‖ ≤ 1 / 20000 := by
    dsimp only [vbar]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (E.res g z k k - M k k)‖
        ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, (c₀ / 10000) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hΛ_ap k k)) (by positivity)
      _ = c₀ / 10000 := by simp [Finset.sum_const, nsmul_eq_mul, hNpos.ne']
      _ ≤ 1 / 20000 := by linarith
  have hfac : vbar - m ^ 2 * vbar - m * vbar ^ 2 = vbar * (1 - (m ^ 2 + m * vbar)) := by ring
  have hsmall : ‖m ^ 2 + m * vbar‖ ≤ 57 / 100 := by
    have h1 : ‖m ^ 2‖ ≤ 9 / 16 := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hm_le 2).trans (by norm_num)
    have h2 : ‖m * vbar‖ ≤ 1 / 1000 := by
      rw [norm_mul]; nlinarith [hm_le, hvbar_ap, norm_nonneg m, norm_nonneg vbar]
    exact (norm_add_le _ _).trans (by linarith)
  have hden : (43 / 100 : ℝ) ≤ ‖(1 : ℂ) - (m ^ 2 + m * vbar)‖ := by
    have htri := norm_add_le ((1 : ℂ) - (m ^ 2 + m * vbar)) (m ^ 2 + m * vbar)
    rw [sub_add_cancel, norm_one] at htri; linarith
  have hlow : (43 / 100) * ‖vbar‖ ≤ ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ := by
    rw [hfac]
    calc (43 / 100) * ‖vbar‖ ≤ ‖(1 : ℂ) - (m ^ 2 + m * vbar)‖ * ‖vbar‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg vbar)
      _ = ‖vbar * ((1 : ℂ) - (m ^ 2 + m * vbar))‖ := by
          rw [norm_mul vbar ((1 : ℂ) - (m ^ 2 + m * vbar)), mul_comm]
  have hv2 : (18 / 50000) * ‖vbar‖ ^ 2 ≤ (1 / 100) * ‖vbar‖ := by
    nlinarith [hvbar_ap, norm_nonneg vbar]
  have hcore1 : ‖vbar - m ^ 2 * vbar - m * vbar ^ 2‖ ≤ (18 / 50000) * ‖vbar‖ ^ 2 + B₀ := hcore
  linarith only [hlow, hcore1, hv2, norm_nonneg vbar]

end

end ProbabilityTheory
