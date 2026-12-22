module

public import PaperLib.Optimization.BurerMonteiro.RiemannianCriticality

import Mathlib.Algebra.Order.Star.Real

/-!
# Dual-Slack Optimality Bounds and Rank-Deficient Global Optimality

Maximal feasible trace, constant-trace Slater condition, quantitative dual-slack optimality gap
bounds, curvature transfer under column rank deficiency, and global optimality of rank-deficient
second-order critical points:

- `Optimization.sdpMaxTrace`, `Optimization.sdpOptVal`, and
  `Optimization.one_mem_range_sdpAdjoint_of_const_trace_slater`.
- `Optimization.sdp_optimality_gap_of_dualSlack` and
  `Optimization.sdp_optimality_gap_of_dualSlack_one_mem_range`.
- `Optimization.bmDualSlack_ge_of_colRankDeficient`,
  `Optimization.isGlobalMin_of_colRankDeficient_secondOrderCritical`, and
  `Optimization.isGlobalMin_of_card_gt_secondOrderCritical`.

## Main declarations

- `Optimization.sdpMaxTrace`, `Optimization.sdpOptVal`,
  `Optimization.one_mem_range_sdpAdjoint_of_const_trace_slater`.
- `Optimization.sdp_optimality_gap_of_dualSlack`,
  `Optimization.sdp_optimality_gap_of_dualSlack_one_mem_range`.
- `Optimization.bmDualSlack_ge_of_colRankDeficient`,
  `Optimization.isGlobalMin_of_colRankDeficient_secondOrderCritical`,
  `Optimization.isGlobalMin_of_card_gt_secondOrderCritical`.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Optimization

section FrobeniusHelpers

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_real_inner_smul_left (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r A B

private lemma frobenius_real_inner_smul_right (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

end FrobeniusHelpers

section TraceBoundAndOptVal

variable {ι κ τ : Type*} [Fintype ι]

/-- Maximal trace $R = \sup_{X \in \mathcal{C}} \mathrm{tr}(X)$ over `sdpFeasible A b`. -/
noncomputable def sdpMaxTrace (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) : ℝ :=
  sSup (Matrix.trace '' sdpFeasible A b)

theorem sdpMaxTrace_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) :
    sdpMaxTrace A b = sSup (Matrix.trace '' sdpFeasible A b) := rfl

/-- Optimal primal SDP value $f^\star = \inf_{X \in \mathcal{C}} \mathrm{sdpObj}\;C\;X$. -/
noncomputable def sdpOptVal (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  sInf (sdpObj C '' sdpFeasible A b)

theorem sdpOptVal_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (C : Matrix ι ι ℝ) :
    sdpOptVal A b C = sInf (sdpObj C '' sdpFeasible A b) := rfl

/-- Attainment and nonnegativity of `sdpMaxTrace A b` on nonempty compact `sdpFeasible A b`. -/
theorem sdpMaxTrace_nonneg_and_attained {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    (hcomp : IsCompact (sdpFeasible A b)) (hne : (sdpFeasible A b).Nonempty) :
    0 ≤ sdpMaxTrace A b ∧
      (∀ X ∈ sdpFeasible A b, X.trace ≤ sdpMaxTrace A b) ∧
      (∃ Xmax ∈ sdpFeasible A b, Xmax.trace = sdpMaxTrace A b) := by
  have himg_comp : IsCompact (Matrix.trace '' sdpFeasible A b) :=
    hcomp.image (Continuous.matrix_trace continuous_id)
  have himg_ne : (Matrix.trace '' sdpFeasible A b).Nonempty := hne.image Matrix.trace
  have hmem : sdpMaxTrace A b ∈ Matrix.trace '' sdpFeasible A b :=
    himg_comp.sSup_mem himg_ne
  obtain ⟨Xmax, hXmax, htr_eq⟩ := hmem
  have hle : ∀ X ∈ sdpFeasible A b, X.trace ≤ sdpMaxTrace A b := fun X hX ↦
    le_csSup himg_comp.bddAbove ⟨X, hX, rfl⟩
  exact ⟨htr_eq ▸ hXmax.1.trace_nonneg, hle, Xmax, hXmax, htr_eq⟩

/-- Attainment and lower-bound properties of `sdpOptVal A b C` on nonempty compact
`sdpFeasible A b`. -/
theorem sdpOptVal_attained_and_le {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} (C : Matrix ι ι ℝ)
    (hcomp : IsCompact (sdpFeasible A b)) (hne : (sdpFeasible A b).Nonempty) :
    (∀ X ∈ sdpFeasible A b, sdpOptVal A b C ≤ sdpObj C X) ∧
      ∃ Xstar ∈ sdpFeasible A b,
        sdpObj C Xstar = sdpOptVal A b C ∧ IsMinOn (sdpObj C) (sdpFeasible A b) Xstar := by
  have himg_comp : IsCompact (sdpObj C '' sdpFeasible A b) :=
    hcomp.image (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))
  have himg_ne : (sdpObj C '' sdpFeasible A b).Nonempty := hne.image (sdpObj C)
  have hmem : sdpOptVal A b C ∈ sdpObj C '' sdpFeasible A b :=
    himg_comp.sInf_mem himg_ne
  obtain ⟨Xstar, hXs, hval_eq⟩ := hmem
  have hle : ∀ X ∈ sdpFeasible A b, sdpOptVal A b C ≤ sdpObj C X := fun X hX ↦
    csInf_le himg_comp.bddBelow ⟨X, hX, rfl⟩
  refine ⟨hle, Xstar, hXs, hval_eq, fun X hX ↦ ?_⟩
  change sdpObj C Xstar ≤ sdpObj C X; linarith [hle X hX]

end TraceBoundAndOptVal

section SlaterConstantTrace

private lemma posDef_add_smul_posSemidef {ι : Type*} [Finite ι] {X₀ M : Matrix ι ι ℝ}
    (hX₀ : X₀.PosDef) (hM : M.IsSymm) :
    ∃ ε : ℝ, 0 < ε ∧ (X₀ + ε • M).PosSemidef := by
  classical
  cases nonempty_fintype ι
  by_cases hι : Nonempty ι
  · have hH : X₀.IsHermitian := hX₀.isHermitian
    have hev_pos : ∀ i : ι, 0 < hH.eigenvalues i := fun i ↦ hX₀.eigenvalues_pos i
    let lam0 : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hlam0_pos : 0 < lam0 := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hev_pos i
    have hlam0_le : ∀ i : ι, lam0 ≤ hH.eigenvalues i := fun i ↦
      Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    have hquad_X₀ : ∀ x : ι → ℝ, lam0 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X₀ *ᵥ x) := fun x ↦ by
      let V : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
      have hV_mem : V ∈ Matrix.orthogonalGroup ι ℝ := hH.eigenvectorUnitary.prop
      have hVT_V : Vᵀ * V = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
      have hV_VT : V * Vᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
      have hspec : X₀ = V * diagonal hH.eigenvalues * Vᵀ := by
        simpa only [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
          Matrix.mul_assoc] using hH.spectral_theorem
      let y : ι → ℝ := Vᵀ *ᵥ x
      have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
        dsimp [y]
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV_VT, one_mulVec]
      let ev : ι → ℝ := hH.eigenvalues
      have hx_quad : x ⬝ᵥ (X₀ *ᵥ x) = ∑ i : ι, ev i * (y i * y i) := by
        have hspec' : X₀ = V * diagonal ev * Vᵀ := hspec
        rw [hspec', Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← transpose_transpose V, vecMul_transpose]
        change y ⬝ᵥ (diagonal ev *ᵥ y) = _
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← hy_norm, hx_quad, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlam0_le i) (mul_self_nonneg _)
    let ε : ℝ := lam0 / (‖M‖ + 1)
    have hε_pos : 0 < ε := div_pos hlam0_pos (by linarith [norm_nonneg M])
    refine ⟨ε, hε_pos, ?_⟩
    have hHM : (X₀ + ε • M).IsHermitian := by
      rw [isHermitian_iff_isSymm]
      exact (isHermitian_iff_isSymm.mp hH).add (hM.smul ε)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHM fun x ↦ ?_
    simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    have hcs : |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * (x ⬝ᵥ x) := by
      have hin : x ⬝ᵥ (M *ᵥ x) = ⟪M, vecMulVec x x⟫_ℝ := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]
        simp [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, mul_left_comm]
      have hvn : ‖vecMulVec x x‖ = x ⬝ᵥ x := by
        have hsq : ‖vecMulVec x x‖ ^ 2 = (x ⬝ᵥ x) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp only [vecMulVec_apply, dotProduct]
          calc (∑ i : ι, ∑ j : ι, x i * x j * (x i * x j))
              = ∑ i : ι, ∑ j : ι, (x i * x i) * (x j * x j) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ i : ι, x i * x i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
        have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        nlinarith [norm_nonneg (vecMulVec x x)]
      rw [hin]
      exact (abs_real_inner_le_norm M (vecMulVec x x)).trans_eq (by rw [hvn])
    have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hεM : ε * ‖M‖ ≤ lam0 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [norm_nonneg M])]; linarith
    have h1 : -(‖M‖ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x) := (abs_le.mp hcs).1
    have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
    have h3 := mul_le_mul_of_nonneg_right hεM hx_nn
    rw [smul_eq_mul]
    linarith [hquad_X₀ x]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, zero_lt_one, ?_⟩
    have h0 : X₀ + (1 : ℝ) • M = 0 := Subsingleton.elim _ _
    rw [h0]; exact PosSemidef.zero

/-- **Constant-trace Slater condition implies $I \in \mathrm{range}(\mathcal{A}^*)$**: if all
constraint matrices $A_k$ are symmetric, every $X \in \mathrm{sdpFeasible}\;A\;b$ has constant trace
$c$, and there exists a positive definite Slater point $X_0 \in \mathrm{sdpFeasible}\;A\;b$, then
the identity matrix $(1 : \mathrm{Matrix}\;\iota\;\iota\;\mathbb{R})$ lies in
`Set.range (sdpAdjoint A)`. -/
theorem one_mem_range_sdpAdjoint_of_const_trace_slater {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} (hA : ∀ k, (A k).IsSymm)
    {c : ℝ} (hconst : ∀ X ∈ sdpFeasible A b, X.trace = c)
    {X₀ : Matrix ι ι ℝ} (hX₀_mem : X₀ ∈ sdpFeasible A b) (hX₀_pd : X₀.PosDef) :
    (1 : Matrix ι ι ℝ) ∈ Set.range (sdpAdjoint A) := by
  classical
  obtain ⟨κ', a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ A
  have : Finite κ' := Finite.of_injective a ha_inj
  cases nonempty_fintype κ'
  let A' : κ' → Matrix ι ι ℝ := A ∘ a
  have hA' : ∀ k', (A' k').IsSymm := fun k' ↦ hA (a k')
  have hreg1 : IsRegularBMPoint A' (1 : Matrix ι ι ℝ) := by
    rw [isRegularBMPoint_iff, Fintype.linearIndependent_iff]
    intro g hg
    exact Fintype.linearIndependent_iff.mp hli g (by simpa [A'] using hg)
  let M : Matrix ι ι ℝ := bmTangentProj A' (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)
  let w : κ' → ℝ :=
    (bmGramMatrix A' (1 : Matrix ι ι ℝ))⁻¹ *ᵥ sdpLinearMap A' ((1 : Matrix ι ι ℝ) * 1ᵀ)
  have hM_eq : M = 1 - sdpAdjoint A' w := by
    change bmTangentProj A' 1 1 = 1 - sdpAdjoint A' w
    rw [bmTangentProj_apply, bmNormalMap_apply, Matrix.mul_one]
  have hM_symm : M.IsSymm := hM_eq ▸ isSymm_one.sub (isSymm_sdpAdjoint hA' w)
  have hM_tan : M ∈ bmLinearizedTangent A' (1 : Matrix ι ι ℝ) :=
    (bmTangentProj_mem_and_self_adjoint hA' hreg1).1 1
  have hM_orth_A' : ∀ k' : κ', ⟪A' k', M⟫_ℝ = 0 := fun k' ↦ by
    simpa using (mem_bmLinearizedTangent_iff_normal_orth hA' 1 M).2.1.mp hM_tan k'
  have hM_orth_span : ∀ B ∈ Submodule.span ℝ (Set.range A), ⟪B, M⟫_ℝ = 0 := by
    rw [← hspan]
    intro B hB
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [frobenius_real_inner_smul_left, hx, mul_zero]) hB
    obtain ⟨k', rfl⟩ := hx
    exact hM_orth_A' k'
  have hM_ker : sdpLinearMap A M = 0 := by
    ext k
    rw [sdpLinearMap_apply, Pi.zero_apply]
    have hin : (A k * M).trace = ⟪A k, M⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, (hA k).eq]
    rw [hin]
    exact hM_orth_span (A k) (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨ε, hε_pos, hpsd⟩ := posDef_add_smul_posSemidef hX₀_pd hM_symm
  have hpert_mem : X₀ + ε • M ∈ sdpFeasible A b := by
    refine ⟨hpsd, ?_⟩
    rw [sdpLinearMap_add, sdpLinearMap_smul, hX₀_mem.2, hM_ker, smul_zero, add_zero]
  have htr_M : M.trace = 0 := by
    have h1 := hconst X₀ hX₀_mem
    have h2 := hconst (X₀ + ε • M) hpert_mem
    rw [trace_add, trace_smul, smul_eq_mul, h1] at h2
    have h3 : ε * M.trace = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hε_pos.ne'
  have hM_zero : M = 0 := by
    have hP_mem : sdpAdjoint A' w ∈ Submodule.span ℝ (Set.range A) := by
      rw [← hspan, sdpAdjoint_def]
      exact Submodule.sum_mem _ fun k' _ ↦
        Submodule.smul_mem _ (w k') (Submodule.subset_span ⟨k', rfl⟩)
    have hinner1 : ⟪(1 : Matrix ι ι ℝ), M⟫_ℝ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, transpose_one, one_mul, htr_M]
    have hnorm0 : ‖M‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪M, M⟫_ℝ = ⟪(1 : Matrix ι ι ℝ) - sdpAdjoint A' w, M⟫_ℝ := by rw [← hM_eq]
        _ = ⟪(1 : Matrix ι ι ℝ), M⟫_ℝ - ⟪sdpAdjoint A' w, M⟫_ℝ := inner_sub_left _ _ _
        _ = 0 := by rw [hinner1, hM_orth_span _ hP_mem, sub_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have h1_eq : (1 : Matrix ι ι ℝ) = sdpAdjoint A' w := sub_eq_zero.mp (hM_eq ▸ hM_zero)
  refine ⟨fun k ↦ ∑ k' : κ', if a k' = k then w k' else 0, ?_⟩
  rw [h1_eq, sdpAdjoint_def, sdpAdjoint_def]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_eq_single (a k')]
  · simp [A']
  · intro k _ hk; simp [hk.symm]
  · intro habs; exact False.elim (habs (Finset.mem_univ (a k')))

end SlaterConstantTrace

section DualSlackGapAndRankDeficiency

/-- **Dual-slack optimality gap bound**: on compact
`sdpFeasible A b` with symmetric $A_k, C$, if $Y \in \mathrm{bmManifold}\;A\;b\;\tau$ satisfies
$\|\mathrm{grad}\,f(Y)\|_F \le \varepsilon_g$ and $S(Y) + (\varepsilon_H / 2) I \succeq 0$, then
$0 \le 2 (f(Y) - f^\star) \le \max(0, \varepsilon_H) R + \varepsilon_g \sqrt{R}$ (which equals
$\varepsilon_H R + \varepsilon_g \sqrt{R}$ whenever $0 \le \varepsilon_H$). -/
theorem sdp_optimality_gap_of_dualSlack {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) (hcomp : IsCompact (sdpFeasible A b))
    {Y : Matrix ι τ ℝ} (hY : Y ∈ bmManifold A b τ) {ε_g ε_H : ℝ}
    (hgrad : ‖bmGrad A C Y‖ ≤ ε_g)
    (hS_psd : (bmDualSlack A C Y + (ε_H / 2) • (1 : Matrix ι ι ℝ)).PosSemidef) :
    0 ≤ 2 * (bmObj C Y - sdpOptVal A b C) ∧
      2 * (bmObj C Y - sdpOptVal A b C) ≤
        max 0 ε_H * sdpMaxTrace A b + ε_g * Real.sqrt (sdpMaxTrace A b) := by
  have hfeas_Y : Y * Yᵀ ∈ sdpFeasible A b := (mul_transpose_mem_sdpFeasible hY).1
  have hne : (sdpFeasible A b).Nonempty := ⟨Y * Yᵀ, hfeas_Y⟩
  obtain ⟨hR_nn, hR_ub, _⟩ := sdpMaxTrace_nonneg_and_attained hcomp hne
  obtain ⟨hopt_lb, Xstar, hXs_mem, hXs_val, _⟩ := sdpOptVal_attained_and_le C hcomp hne
  have hgap_nn : 0 ≤ 2 * (bmObj C Y - sdpOptVal A b C) := by
    rw [bmObj_eq_sdpObj_mul_transpose hC Y]
    linarith [hopt_lb (Y * Yᵀ) hfeas_Y]
  refine ⟨hgap_nn, ?_⟩
  have htr_psd : 0 ≤ ((bmDualSlack A C Y + (ε_H / 2) • (1 : Matrix ι ι ℝ)) * Xstar).trace :=
    hS_psd.trace_mul_nonneg hXs_mem.1
  have hS_Xs : (bmDualSlack A C Y * Xstar).trace =
      sdpOptVal A b C - bmMultipliers A C Y ⬝ᵥ b := by
    rw [bmDualSlack_def, Matrix.sub_mul, trace_sub, ← sdpObj_of_isSymm hC, hXs_val,
      trace_sdpAdjoint_mul, hXs_mem.2]
  have hmu_b : bmMultipliers A C Y ⬝ᵥ b =
      bmObj C Y - (1 / 2 : ℝ) * ⟪bmGrad A C Y, Y⟫_ℝ := by
    have h1 : bmMultipliers A C Y ⬝ᵥ b =
        (sdpAdjoint A (bmMultipliers A C Y) * (Y * Yᵀ)).trace := by
      rw [trace_sdpAdjoint_mul, hY]
    have h2 : sdpAdjoint A (bmMultipliers A C Y) = C - bmDualSlack A C Y := by
      rw [bmDualSlack_def]; abel
    rw [h1, h2, Matrix.sub_mul, trace_sub, ← sdpObj_of_isSymm hC,
      ← bmObj_eq_sdpObj_mul_transpose hC Y, (inner_and_norm_sq_bmGrad hA hC Y).1]
    ring
  rw [Matrix.add_mul, trace_add, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
    hS_Xs, hmu_b] at htr_psd
  have hpartial : 2 * (bmObj C Y - sdpOptVal A b C) ≤
      ε_H * Xstar.trace + ⟪bmGrad A C Y, Y⟫_ℝ := by linarith
  have htr_Xs_nn : 0 ≤ Xstar.trace := hXs_mem.1.trace_nonneg
  have htr_Xs_le : Xstar.trace ≤ sdpMaxTrace A b := hR_ub Xstar hXs_mem
  have hεR : ε_H * Xstar.trace ≤ max 0 ε_H * sdpMaxTrace A b := by
    calc ε_H * Xstar.trace
        ≤ max 0 ε_H * Xstar.trace := mul_le_mul_of_nonneg_right (le_max_right 0 ε_H) htr_Xs_nn
      _ ≤ max 0 ε_H * sdpMaxTrace A b :=
          mul_le_mul_of_nonneg_left htr_Xs_le (le_max_left 0 ε_H)
  have hY_norm : ‖Y‖ ≤ Real.sqrt (sdpMaxTrace A b) := by
    have hsq : ‖Y‖ ^ 2 ≤ sdpMaxTrace A b := by
      rw [(mul_transpose_mem_sdpFeasible hY).2.1]
      exact hR_ub (Y * Yᵀ) hfeas_Y
    exact Real.le_sqrt_of_sq_le hsq
  have hcs : ⟪bmGrad A C Y, Y⟫_ℝ ≤ ε_g * Real.sqrt (sdpMaxTrace A b) := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (bmGrad A C Y) Y)
    have h2 := mul_le_mul hgrad hY_norm (norm_nonneg Y) ((norm_nonneg _).trans hgrad)
    exact h1.trans h2
  linarith

/-- **Constant-trace dual-slack optimality gap bound**: if
$(1 : \mathrm{Matrix}\;\iota\;\iota\;\mathbb{R}) \in \mathrm{Set.range}(\mathrm{sdpAdjoint}\;A)$ and
$Y \in \mathrm{bmManifold}\;A\;b\;\tau$ is regular (`IsRegularBMPoint A Y`), then for *every* real
$\varepsilon_H \in \mathbb{R}$ (including negative $\varepsilon_H$),
$(S(Y) + (\varepsilon_H / 2) I)\succeq 0 \implies 0 \le 2(f(Y) - f^\star) \le \varepsilon_H R$. -/
theorem sdp_optimality_gap_of_dualSlack_one_mem_range {ι κ τ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    {C : Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm)
    (hcomp : IsCompact (sdpFeasible A b))
    (hone : (1 : Matrix ι ι ℝ) ∈ Set.range (sdpAdjoint A))
    {Y : Matrix ι τ ℝ} (hY : Y ∈ bmManifold A b τ) (hreg : IsRegularBMPoint A Y)
    {ε_H : ℝ} (hS_psd : (bmDualSlack A C Y + (ε_H / 2) • (1 : Matrix ι ι ℝ)).PosSemidef) :
    0 ≤ 2 * (bmObj C Y - sdpOptVal A b C) ∧
      2 * (bmObj C Y - sdpOptVal A b C) ≤ ε_H * sdpMaxTrace A b := by
  obtain ⟨ν, hν⟩ := hone
  have hconst_tr : ∀ X ∈ sdpFeasible A b, X.trace = ν ⬝ᵥ b := fun X hX ↦ by
    calc X.trace = ((1 : Matrix ι ι ℝ) * X).trace := by rw [one_mul]
      _ = (sdpAdjoint A ν * X).trace := by rw [hν]
      _ = ν ⬝ᵥ b := by rw [trace_sdpAdjoint_mul, hX.2]
  have hfeas_Y : Y * Yᵀ ∈ sdpFeasible A b := (mul_transpose_mem_sdpFeasible hY).1
  have hne : (sdpFeasible A b).Nonempty := ⟨Y * Yᵀ, hfeas_Y⟩
  obtain ⟨_, _, Xmax, hXm_mem, hXm_eq⟩ := sdpMaxTrace_nonneg_and_attained hcomp hne
  obtain ⟨hopt_lb, Xstar, hXs_mem, hXs_val, _⟩ := sdpOptVal_attained_and_le C hcomp hne
  have hXs_tr : Xstar.trace = sdpMaxTrace A b := by
    rw [hconst_tr Xstar hXs_mem, ← hXm_eq, hconst_tr Xmax hXm_mem]
  have hgrad_orth : ⟪bmGrad A C Y, Y⟫_ℝ = 0 := by
    have hg_tan := bmGrad_mem_bmLinearizedTangent hA C hreg
    have hY_norm : Y ∈ bmNormalSpace A Y := ⟨ν, by rw [bmNormalMap_apply, hν, Matrix.one_mul]⟩
    rw [real_inner_comm]
    exact (mem_bmLinearizedTangent_iff_normal_orth hA Y _).2.2.mp hg_tan Y hY_norm
  have hgap_nn : 0 ≤ 2 * (bmObj C Y - sdpOptVal A b C) := by
    rw [bmObj_eq_sdpObj_mul_transpose hC Y]; linarith [hopt_lb (Y * Yᵀ) hfeas_Y]
  have htr_psd : 0 ≤ ((bmDualSlack A C Y + (ε_H / 2) • (1 : Matrix ι ι ℝ)) * Xstar).trace :=
    hS_psd.trace_mul_nonneg hXs_mem.1
  have hS_Xs : (bmDualSlack A C Y * Xstar).trace =
      sdpOptVal A b C - bmMultipliers A C Y ⬝ᵥ b := by
    rw [bmDualSlack_def, Matrix.sub_mul, trace_sub, ← sdpObj_of_isSymm hC, hXs_val,
      trace_sdpAdjoint_mul, hXs_mem.2]
  have hmu_b : bmMultipliers A C Y ⬝ᵥ b = bmObj C Y := by
    have h1 : bmMultipliers A C Y ⬝ᵥ b =
        (sdpAdjoint A (bmMultipliers A C Y) * (Y * Yᵀ)).trace := by
      rw [trace_sdpAdjoint_mul, hY]
    have h2 : sdpAdjoint A (bmMultipliers A C Y) = C - bmDualSlack A C Y := by
      rw [bmDualSlack_def]; abel
    have hSY0 : (bmDualSlack A C Y * (Y * Yᵀ)).trace = 0 := by
      have h := (inner_and_norm_sq_bmGrad hA hC Y).1
      linarith
    rw [h1, h2, Matrix.sub_mul, trace_sub, ← sdpObj_of_isSymm hC,
      ← bmObj_eq_sdpObj_mul_transpose hC Y, hSY0, sub_zero]
  rw [Matrix.add_mul, trace_add, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
    hS_Xs, hmu_b, hXs_tr] at htr_psd
  exact ⟨hgap_nn, by linarith⟩

/-- **Column-rank-deficient Hessian-to-dual-slack transfer**:
if $Y \in \mathbb{R}^{\iota \times \tau}$
is regular (`IsRegularBMPoint A Y`) and column rank deficient ($\mathrm{rank}(Y) < |\tau|$), and
$\langle V, \mathrm{Hess}\,f(Y)[V] \rangle_F \ge -\varepsilon_H \|V\|_F^2$ for all
$V \in \mathrm{bmLinearizedTangent}\;A\;Y$, then $S(Y) + (\varepsilon_H / 2) I \succeq 0$. -/
theorem bmDualSlack_ge_of_colRankDeficient {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype τ] {A : κ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) {Y : Matrix ι τ ℝ}
    (hreg : IsRegularBMPoint A Y) (hrank : Y.rank < Fintype.card τ) {ε_H : ℝ}
    (hhess : ∀ V ∈ bmLinearizedTangent A Y, -ε_H * ‖V‖ ^ 2 ≤ ⟪V, bmHess A C Y V⟫_ℝ) :
    (bmDualSlack A C Y + (ε_H / 2) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  classical
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Y.mulVecLin) := by
    have hadd := Y.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hadd
    have hr_eq : Y.rank = Module.finrank ℝ (LinearMap.range Y.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin Y).symm
    omega
  have hker_ne_bot : LinearMap.ker Y.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  rw [Submodule.ne_bot_iff] at hker_ne_bot
  obtain ⟨z, hz_ker, hz_ne⟩ := hker_ne_bot
  have hYz : Y *ᵥ z = 0 := hz_ker
  have hz_sq_pos : 0 < z ⬝ᵥ z := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun s _ ↦ mul_self_nonneg (z s))
      ⟨t, Finset.mem_univ t, mul_self_pos.mpr ht⟩
  let u : τ → ℝ := (Real.sqrt (z ⬝ᵥ z))⁻¹ • z
  have hu_unit : u ⬝ᵥ u = 1 := by
    dsimp [u]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq : Real.sqrt (z ⬝ᵥ z) * Real.sqrt (z ⬝ᵥ z) = z ⬝ᵥ z :=
      Real.mul_self_sqrt hz_sq_pos.le
    have hne_s : Real.sqrt (z ⬝ᵥ z) ≠ 0 := (Real.sqrt_pos.mpr hz_sq_pos).ne'
    calc (Real.sqrt (z ⬝ᵥ z))⁻¹ * ((Real.sqrt (z ⬝ᵥ z))⁻¹ * (z ⬝ᵥ z))
        = (Real.sqrt (z ⬝ᵥ z))⁻¹ * ((Real.sqrt (z ⬝ᵥ z))⁻¹ *
            (Real.sqrt (z ⬝ᵥ z) * Real.sqrt (z ⬝ᵥ z))) := by rw [hsq]
      _ = 1 := by field_simp
  have hYu : Y *ᵥ u = 0 := by dsimp [u]; rw [mulVec_smul, hYz, smul_zero]
  let S := bmDualSlack A C Y
  have hHS : (S + (ε_H / 2) • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    exact (isSymm_bmDualSlack hA hC Y).add (isSymm_one.smul _)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHS fun x ↦ ?_
  let V : Matrix ι τ ℝ := vecMulVec x u
  have hVYt : V * Yᵀ = 0 := by
    ext i j
    simp only [V, Matrix.mul_apply, vecMulVec_apply, transpose_apply]
    calc (∑ t : τ, x i * u t * Y j t) = x i * ∑ t : τ, Y j t * u t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = x i * (Y *ᵥ u) j := rfl
      _ = 0 := by rw [hYu, Pi.zero_apply, mul_zero]
  have hV_tan : V ∈ bmLinearizedTangent A Y := by
    rw [mem_bmLinearizedTangent_iff]
    have hYVt : Y * Vᵀ = 0 := by
      have ht : (V * Yᵀ)ᵀ = Y * Vᵀ := by rw [transpose_mul, transpose_transpose]
      rw [← ht, hVYt, transpose_zero]
    rw [hVYt, hYVt, add_zero, sdpLinearMap_zero]
  have hV_norm : ‖V‖ ^ 2 = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [V, vecMulVec_apply, dotProduct]
    calc (∑ i : ι, ∑ t : τ, x i * u t * (x i * u t))
        = (∑ i : ι, x i * x i) * ∑ t : τ, u t * u t := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ i : ι, x i * x i := by
          have hu1 : (∑ t : τ, u t * u t) = 1 := hu_unit
          rw [hu1, mul_one]
  have hV_quad : (Vᵀ * (S * V)).trace = x ⬝ᵥ (S *ᵥ x) := by
    simp only [V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      vecMulVec_apply, dotProduct, mulVec]
    calc (∑ t : τ, ∑ i : ι, x i * u t * ∑ j : ι, S i j * (x j * u t))
        = (∑ t : τ, u t * u t) * ∑ i : ι, x i * ∑ j : ι, S i j * x j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : ι, x i * ∑ j : ι, S i j * x j := by
          have hu1 : (∑ t : τ, u t * u t) = 1 := hu_unit
          rw [hu1, one_mul]
  have hstep := hhess V hV_tan
  rw [((bmHess_self_adjoint_and_quad hA hC hreg).2 V hV_tan).2, hV_norm, hV_quad] at hstep
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linarith

/-- **Global optimality of rank-deficient second-order critical points**: if $Y$ is a regular
column-rank-deficient ($\mathrm{rank}(Y) < |\tau|$) second-order critical point of `bmObj C` on
`bmManifold A b τ`, then $\mu(Y) \in \mathrm{dualSDPFeasible}\;A\;C$, $Y Y^\top$ globally minimizes
`sdpObj C` over `sdpFeasible A b` with zero primal-dual gap, and $Y$ globally minimizes `bmObj C`
over `bmManifold A b τ`. -/
theorem isGlobalMin_of_colRankDeficient_secondOrderCritical {ι κ τ : Type*} [Fintype ι]
    [Fintype κ] [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) {Y : Matrix ι τ ℝ}
    (hreg : IsRegularBMPoint A Y) (hrank : Y.rank < Fintype.card τ)
    (hsocp : IsSecondOrderCritical A b C Y) :
    bmMultipliers A C Y ∈ dualSDPFeasible A C ∧
      b ⬝ᵥ bmMultipliers A C Y = bmObj C Y ∧
      IsMinOn (sdpObj C) (sdpFeasible A b) (Y * Yᵀ) ∧
      IsMinOn (bmObj C) (bmManifold A b τ) Y := by
  classical
  have hpsd0 : (bmDualSlack A C Y + ((0 : ℝ) / 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    bmDualSlack_ge_of_colRankDeficient hA hC hreg hrank fun V hV ↦ by
      simpa using hsocp.2 V hV
  have hS_psd : (bmDualSlack A C Y).PosSemidef := by simpa using hpsd0
  have hdual : bmMultipliers A C Y ∈ dualSDPFeasible A C := hS_psd
  have hSY0 : bmDualSlack A C Y * Y = 0 :=
    (isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero.mp hsocp.1).2
  have hcomp_slack : ((C - sdpAdjoint A (bmMultipliers A C Y)) * (Y * Yᵀ)).trace = 0 := by
    rw [← bmDualSlack_def, ← Matrix.mul_assoc, hSY0, Matrix.zero_mul, trace_zero]
  have hfeas_Y : Y * Yᵀ ∈ sdpFeasible A b := (mul_transpose_mem_sdpFeasible hsocp.1.1).1
  have hgap0 := (dual_le_primal_sdpObj hC hfeas_Y hdual).2
  rw [hcomp_slack, ← bmObj_eq_sdpObj_mul_transpose hC Y] at hgap0
  have hval_eq : b ⬝ᵥ bmMultipliers A C Y = bmObj C Y := by linarith
  have hsdp_min : IsMinOn (sdpObj C) (sdpFeasible A b) (Y * Yᵀ) := fun X hX ↦ by
    change sdpObj C (Y * Yᵀ) ≤ sdpObj C X
    rw [← bmObj_eq_sdpObj_mul_transpose hC Y, ← hval_eq]
    exact (dual_le_primal_sdpObj hC hX hdual).1
  have hbm_min : IsMinOn (bmObj C) (bmManifold A b τ) Y := fun Y' hY' ↦ by
    change bmObj C Y ≤ bmObj C Y'
    rw [bmObj_eq_sdpObj_mul_transpose hC Y, bmObj_eq_sdpObj_mul_transpose hC Y']
    exact hsdp_min (mul_transpose_mem_sdpFeasible hY').1
  exact ⟨hdual, hval_eq, hsdp_min, hbm_min⟩

/-- When $|\iota| < |\tau|$ ($p > n$), every regular second-order critical point on
`bmManifold A b τ` is globally optimal for both `bmObj C` and `sdpObj C`. -/
theorem isGlobalMin_of_card_gt_secondOrderCritical {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) (hcard : Fintype.card ι < Fintype.card τ)
    {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y)
    (hsocp : IsSecondOrderCritical A b C Y) :
    IsMinOn (sdpObj C) (sdpFeasible A b) (Y * Yᵀ) ∧
      IsMinOn (bmObj C) (bmManifold A b τ) Y := by
  have hrank : Y.rank < Fintype.card τ := (rank_le_card_height Y).trans_lt hcard
  have h := isGlobalMin_of_colRankDeficient_secondOrderCritical hA hC hreg hrank hsocp
  exact ⟨h.2.2.1, h.2.2.2⟩

end DualSlackGapAndRankDeficiency

section Fin2Witness

/-- Concrete `Fin 2` witness on $p = n = 2$ illustrating rank-deficient second-order global
optimality alongside a rank-deficient first-order saddle point that fails second-order criticality
and global optimality. -/
theorem exists_colRankDeficient_globalMin_fin2 :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let Ymin : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let Ysad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    IsRegularBMPoint A Ymin ∧ Ymin.rank < Fintype.card (Fin 2) ∧
      IsSecondOrderCritical A b C Ymin ∧ IsMinOn (bmObj C) (bmManifold A b (Fin 2)) Ymin ∧
      IsRegularBMPoint A Ysad ∧ Ysad.rank < Fintype.card (Fin 2) ∧
      IsFirstOrderCritical A b C Ysad ∧ ¬ IsSecondOrderCritical A b C Ysad ∧
      ¬ IsMinOn (bmObj C) (bmManifold A b (Fin 2)) Ysad := by
  dsimp only
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let Ymin : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let Ysad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
  have hA : ∀ k, (A k).IsSymm := fun _ ↦ isSymm_one
  have hC : C.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hYmin_mem : Ymin ∈ bmManifold A b (Fin 2) := by
    rw [mem_bmManifold_iff]
    ext k; fin_cases k
    simp [sdpLinearMap_apply, A, b, Ymin, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Function.swap, vecHead]
  have hYsad_mem : Ysad ∈ bmManifold A b (Fin 2) := by
    rw [mem_bmManifold_iff]
    ext k; fin_cases k
    simp [sdpLinearMap_apply, A, b, Ysad, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Function.swap, vecHead]
  have hreg_of_mem : ∀ {Y : Matrix (Fin 2) (Fin 2) ℝ}, Y ∈ bmManifold A b (Fin 2) →
      IsRegularBMPoint A Y := fun {Y} hY ↦ by
    rw [isRegularBMPoint_iff]
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    intro k; fin_cases k
    have h0 : g 0 • (1 * Y) = 0 := by simpa [A] using hg
    have h1 := congr_arg (fun M ↦ (M * Yᵀ).trace) h0
    rw [Matrix.one_mul, Matrix.smul_mul, Matrix.zero_mul, trace_smul, trace_zero, smul_eq_mul] at h1
    have htr1 : (Y * Yᵀ).trace = 1 := by
      have hm := congr_fun (mem_bmManifold_iff.mp hY) 0
      simpa [sdpLinearMap_apply, A, b] using hm
    rw [htr1, mul_one] at h1
    exact h1
  have hYmin_reg : IsRegularBMPoint A Ymin := hreg_of_mem hYmin_mem
  have hYsad_reg : IsRegularBMPoint A Ysad := hreg_of_mem hYsad_mem
  have hYmin_rk : Ymin.rank < Fintype.card (Fin 2) := by
    have hsub : LinearMap.range Ymin.mulVecLin ≤
        Submodule.span ℝ {![1, 0]} := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [Ymin, mulVec, dotProduct, Fin.sum_univ_two]
    have hne10 : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦
      one_ne_zero (α := ℝ) (congr_fun h 0)
    have hle : Ymin.rank ≤ 1 := by
      rw [← Matrix.finrank_range_mulVecLin Ymin]
      exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton hne10).le
    simpa using Nat.lt_of_le_of_lt hle (by decide : 1 < 2)
  have hYsad_rk : Ysad.rank < Fintype.card (Fin 2) := by
    have hsub : LinearMap.range Ysad.mulVecLin ≤
        Submodule.span ℝ {![0, 1]} := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [Ysad, mulVec, dotProduct, Fin.sum_univ_two]
    have hne01 : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
      one_ne_zero (α := ℝ) (congr_fun h 1)
    have hle : Ysad.rank ≤ 1 := by
      rw [← Matrix.finrank_range_mulVecLin Ysad]
      exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton hne01).le
    simpa using Nat.lt_of_le_of_lt hle (by decide : 1 < 2)
  have hYmin_min : IsMinOn (bmObj C) (bmManifold A b (Fin 2)) Ymin := fun Y hY ↦ by
    have h0 := congr_fun (mem_bmManifold_iff.mp hY) 0
    simp only [sdpLinearMap_apply, A, b, Matrix.one_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, transpose_apply] at h0
    change bmObj C Ymin ≤ bmObj C Y
    simp only [bmObj_def, C, Ymin, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, transpose_apply, of_apply, cons_val_zero, cons_val_one, Fin.isValue]
    nlinarith [sq_nonneg (Y 1 0), sq_nonneg (Y 1 1)]
  have hYmin_socp : IsSecondOrderCritical A b C Ymin :=
    isSecondOrderCritical_of_isMinOn hA hC hYmin_mem hYmin_reg hYmin_min
  have hG_sad : bmGramMatrix A Ysad = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [bmGramMatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [A, Ysad, Fin.sum_univ_two]
  have hmu_sad : bmMultipliers A C Ysad = fun _ ↦ 2 := by
    ext k; fin_cases k
    have hm : bmMultipliers A C Ysad =
        (bmGramMatrix A Ysad)⁻¹ *ᵥ sdpLinearMap A (C * (Ysad * Ysadᵀ)) :=
      bmMultipliers_def A C Ysad
    rw [hm, hG_sad, inv_one, one_mulVec]
    simp [sdpLinearMap_apply, A, C, Ysad, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Function.swap, vecHead]
  have hS_sad : bmDualSlack A C Ysad = Matrix.of ![![-1, 0], ![0, 0]] := by
    rw [bmDualSlack_def, hmu_sad]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, sdpAdjoint_def, A]; norm_num
  have hYsad_foc : IsFirstOrderCritical A b C Ysad := by
    rw [isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero]
    refine ⟨hYsad_mem, ?_⟩
    rw [hS_sad]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ysad, Matrix.mul_apply]
  have hYsad_not_min : ¬ IsMinOn (bmObj C) (bmManifold A b (Fin 2)) Ysad := by
    intro hmin
    have hle : bmObj C Ysad ≤ bmObj C Ymin := hmin hYmin_mem
    simp [bmObj_def, C, Ysad, Ymin, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply] at hle
  have hYsad_not_socp : ¬ IsSecondOrderCritical A b C Ysad := fun hsocp ↦
    hYsad_not_min (isGlobalMin_of_colRankDeficient_secondOrderCritical hA hC hYsad_reg hYsad_rk
      hsocp).2.2.2
  exact ⟨hYmin_reg, hYmin_rk, hYmin_socp, hYmin_min, hYsad_reg, hYsad_rk, hYsad_foc,
    hYsad_not_socp, hYsad_not_min⟩

end Fin2Witness

end Optimization
