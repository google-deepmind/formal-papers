module

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spectral Splitting, Group Inverses, and Boundary-Layer Decay for Strictly Stable GLMs

Spectral projector and group-inverse decomposition of the stage propagation matrix $B$ of a
strictly stable $r$-stage general linear time-integration method, geometric decay of complementary
stage powers $(I_r - P) B^n$, Banach-space solvability of inhomogeneous stage boundary-layer
recurrences $\eta(n + 1) - (B \otimes I_E)\eta(n) = R(n)$ with geometric forcing, polynomial-times-
geometric rate absorption, away-from-initial $O(h^M)$ step-power bounds, and worked examples on
scalar $1$-stage and damped $2$-stage methods.

## Main declarations

- `NumericalAnalysis.poly_geometric_le_geometric`: absorbs any polynomial factor $(n + 1)^d$ into a
  strictly larger geometric base $r_1 \in (r_0, 1)$ when $r_0 \in (0, 1)$.
- `NumericalAnalysis.geometric_le_step_pow_of_away`: bounds geometric transients $r_0^N$ by
  $C_\delta h^M$ of arbitrary step order $M \in \mathbb{N}$ uniformly on away-from-initial grid
  points $\delta \le N h$.
- `NumericalAnalysis.GeneralLinearMethod.IsStrictlyStable.exists_spectral_split`: constructs the
  principal spectral projector $P$, complementary group inverse $S$ of $I_r - B$, and geometric
  decay bound $\|(I_r - P) B^n\|_\infty \le C_{\mathrm{dec}} \rho^n$ ($\rho \in (0, 1)$) for any
  strictly stable general linear method with $r \ge 1$.
- `NumericalAnalysis.exists_decaying_stage_recurrence`: solves the Banach-space stage difference
  equation $\eta(n + 1) - (B \otimes I_E)\eta(n) = R(n)$ for a geometrically decaying sequence
  $\eta$ with prescribed complementary initial projection $(I_r - P)\eta(0) = (I_r - P)w_0$ and
  principal initial condition $P\eta(0) = -\sum_{m=0}^\infty P R(m)$.
- `NumericalAnalysis.forwardEulerLinearGLM_spectral_split`,
  `NumericalAnalysis.dampedTwoStageGLM`, `NumericalAnalysis.isStrictlyStable_dampedTwoStageGLM`,
  `NumericalAnalysis.dampedTwoStageGLM_joint_boundary_layer_decay`: worked examples for the
  $1$-stage forward Euler method and a damped $2$-stage method.

## References

* Imre Fekete, Lajos Lóczi, *Linear multistep methods with repeated global Richardson
  extrapolation*, arXiv:2307.01345 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace NumericalAnalysis

open Polynomial

/-! ### Polynomial-times-geometric absorption and away-from-initial step-power bounds -/

private lemma bernoulli_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    1 + (n : ℝ) * α ≤ (1 + α) ^ n := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have hkα : 0 ≤ (k : ℝ) * α ^ 2 := by positivity
    calc
      1 + ((k + 1 : ℕ) : ℝ) * α
          ≤ (1 + (k : ℝ) * α) * (1 + α) := by
            push_cast
            linarith
      _ ≤ (1 + α) ^ k * (1 + α) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + α) ^ (k + 1) := (pow_succ (1 + α) k).symm

private lemma linear_geometric_le_geometric {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C₁ ≥ (1 : ℝ), ∀ n : ℕ, ((n : ℝ) + 1) * a ^ n ≤ C₁ * b ^ n := by
  let α : ℝ := (b - a) / a
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hab) ha
  have ha_mul : (1 + α) * a = b := by
    dsimp [α]
    field_simp [ha.ne']
    ring
  have h1α_ge : (1 : ℝ) ≤ 1 + 1 / α := by linarith [one_div_pos.mpr hα_pos]
  refine ⟨1 + 1 / α, h1α_ge, fun n ↦ ?_⟩
  have hbern := bernoulli_nonneg hα_pos.le n
  have hinv_mul : (1 / α) * α = 1 := one_div_mul_cancel hα_pos.ne'
  have hlin : (n : ℝ) + 1 ≤ (1 + 1 / α) * (1 + (n : ℝ) * α) := by
    have hprod : (1 + 1 / α) * (1 + (n : ℝ) * α) =
        ((n : ℝ) + 1) + (1 / α + (n : ℝ) * α) := by
      calc
        (1 + 1 / α) * (1 + (n : ℝ) * α)
            = 1 + (n : ℝ) * α + 1 / α + (n : ℝ) * ((1 / α) * α) := by ring
        _ = ((n : ℝ) + 1) + (1 / α + (n : ℝ) * α) := by
            rw [hinv_mul]
            ring
    have hrem : 0 ≤ 1 / α + (n : ℝ) * α := by positivity
    linarith
  calc
    ((n : ℝ) + 1) * a ^ n
        ≤ ((1 + 1 / α) * (1 + (n : ℝ) * α)) * a ^ n :=
          mul_le_mul_of_nonneg_right hlin (pow_nonneg ha.le n)
    _ ≤ ((1 + 1 / α) * (1 + α) ^ n) * a ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha.le n)
        exact mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = (1 + 1 / α) * (((1 + α) * a) ^ n) := by
        rw [mul_pow]
        ring
    _ = (1 + 1 / α) * b ^ n := by rw [ha_mul]

/-- For every geometric decay factor $r_0 \in (0, 1)$ and polynomial degree $d \in \mathbb{N}$,
there exist $C_{\mathrm{poly}} \ge 1$ and $r_1 \in (r_0, 1)$ such that
$(n + 1)^d r_0^n \le C_{\mathrm{poly}} r_1^n$ holds for all $n \in \mathbb{N}$. -/
theorem poly_geometric_le_geometric
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) :
    ∃ C_poly ≥ (1 : ℝ), ∃ r₁ ∈ Set.Ioo r₀ 1,
      ∀ n : ℕ, (((n : ℝ) + 1) ^ d) * r₀ ^ n ≤ C_poly * r₁ ^ n := by
  induction d with
  | zero =>
    refine ⟨1, le_rfl, (r₀ + 1) / 2, ⟨by linarith [hr₀.2], by linarith [hr₀.2]⟩, fun n ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact pow_le_pow_left₀ hr₀.1.le (by linarith [hr₀.2]) n
  | succ d ih =>
    obtain ⟨Cd, hCd, s, hs, ih_bound⟩ := ih
    have hs_pos : 0 < s := lt_trans hr₀.1 hs.1
    let r₁ : ℝ := (s + 1) / 2
    have hsr₁ : s < r₁ := by
      dsimp [r₁]
      linarith [hs.2]
    have hr₁_lt : r₁ < 1 := by
      dsimp [r₁]
      linarith [hs.2]
    obtain ⟨C₁, hC₁, hstep⟩ := linear_geometric_le_geometric hs_pos hsr₁
    refine ⟨Cd * C₁, one_le_mul_of_one_le_of_one_le hCd hC₁, r₁,
      ⟨lt_trans hs.1 hsr₁, hr₁_lt⟩, fun n ↦ ?_⟩
    calc
      (((n : ℝ) + 1) ^ (d + 1)) * r₀ ^ n
          = ((n : ℝ) + 1) * ((((n : ℝ) + 1) ^ d) * r₀ ^ n) := by
            rw [pow_succ']
            ring
      _ ≤ ((n : ℝ) + 1) * (Cd * s ^ n) :=
            mul_le_mul_of_nonneg_left (ih_bound n) (by positivity)
      _ = Cd * (((n : ℝ) + 1) * s ^ n) := by ring
      _ ≤ Cd * (C₁ * r₁ ^ n) :=
            mul_le_mul_of_nonneg_left (hstep n) (by linarith)
      _ = (Cd * C₁) * r₁ ^ n := by ring

/-- Away from the initial grid point ($\delta \le N h$ with $\delta > 0$ and $h > 0$), any
geometric transient $r_0^N$ ($r_0 \in (0, 1)$) is bounded by $C_\delta h^M$ of arbitrary step
order $M \in \mathbb{N}$. -/
theorem geometric_le_step_pow_of_away
    {r₀ δ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (M : ℕ) :
    ∃ C_δ ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → ∀ {N : ℕ}, δ ≤ (N : ℝ) * h →
      r₀ ^ N ≤ C_δ * h ^ M := by
  obtain ⟨C_poly, hC_poly, r₁, hr₁, hpoly⟩ := poly_geometric_le_geometric hr₀ M
  have hr₁_nonneg : 0 ≤ r₁ := (lt_trans hr₀.1 hr₁.1).le
  have hδM_pos : 0 < δ ^ M := pow_pos hδ M
  refine ⟨C_poly / δ ^ M, by positivity, fun {h} hh {N} hNh ↦ ?_⟩
  have hpolyN : (((N : ℝ) + 1) ^ M) * r₀ ^ N ≤ C_poly := by
    calc
      (((N : ℝ) + 1) ^ M) * r₀ ^ N
          ≤ C_poly * r₁ ^ N := hpoly N
      _ ≤ C_poly * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hr₁_nonneg hr₁.2.le) (by linarith)
      _ = C_poly := mul_one C_poly
  have hδ_le : δ ≤ ((N : ℝ) + 1) * h := by nlinarith
  have hδM_le : δ ^ M ≤ (((N : ℝ) + 1) * h) ^ M := pow_le_pow_left₀ hδ.le hδ_le M
  have hprod : δ ^ M * r₀ ^ N ≤ C_poly * h ^ M := by
    calc
      δ ^ M * r₀ ^ N
          ≤ ((((N : ℝ) + 1) * h) ^ M) * r₀ ^ N :=
            mul_le_mul_of_nonneg_right hδM_le (pow_nonneg hr₀.1.le N)
      _ = ((((N : ℝ) + 1) ^ M) * r₀ ^ N) * h ^ M := by
            rw [mul_pow]
            ring
      _ ≤ C_poly * h ^ M :=
            mul_le_mul_of_nonneg_right hpolyN (pow_nonneg hh.le M)
  calc
    r₀ ^ N = (δ ^ M * r₀ ^ N) / δ ^ M := by
        field_simp [hδM_pos.ne']
    _ ≤ (C_poly * h ^ M) / δ ^ M :=
        div_le_div_of_nonneg_right hprod hδM_pos.le
    _ = (C_poly / δ ^ M) * h ^ M := by ring

/-! ### Spectral projector, group inverse, and complementary geometric decay -/

private lemma mulVec_eq_stageAction {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    M.mulVec v = stageAction M v := by
  ext i
  simp [Matrix.mulVec, dotProduct, stageAction_apply]

private lemma ker_sq_le_ker_of_powerBounded {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) {K : ℝ}
    (hKpow : ∀ n : ℕ, LinearMultistep.matrixInfNorm (B ^ n) ≤ K) :
    ∀ v : Fin r → ℝ,
      Matrix.mulVecLin (1 - B) (Matrix.mulVecLin (1 - B) v) = 0 →
      Matrix.mulVecLin (1 - B) v = 0 := by
  intro v hvv
  let w : Fin r → ℝ := -Matrix.mulVecLin (1 - B) v
  have hw_def : B.mulVec v = v + w := by
    change B.mulVec v = v + -((1 - B).mulVec v)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hBw : B.mulVec w = w := by
    have hTw : (1 - B).mulVec w = 0 := by
      change (1 - B).mulVec (-Matrix.mulVecLin (1 - B) v) = 0
      rw [Matrix.mulVec_neg, ← Matrix.mulVecLin_apply (1 - B), hvv, neg_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hTw
    exact hTw.symm
  have hpow_v : ∀ n : ℕ, (B ^ n).mulVec v = v + (n : ℝ) • w := by
    intro n
    induction n with
    | zero =>
      simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
        hw_def, hBw, Nat.cast_succ, add_smul, one_smul]
      abel
  have hw_zero : w = 0 := by
    by_contra hw_ne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    obtain ⟨n, hn⟩ := exists_nat_gt (((K + 1) * ‖v‖) / ‖w‖)
    have hn_mul : (K + 1) * ‖v‖ < (n : ℝ) * ‖w‖ := (div_lt_iff₀ hw_pos).mp hn
    have hnorm_n : (n : ℝ) * ‖w‖ ≤ (K + 1) * ‖v‖ := by
      calc
        (n : ℝ) * ‖w‖
            = ‖(n : ℝ) • w‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
        _ = ‖(B ^ n).mulVec v - v‖ := by
              congr 1
              rw [hpow_v n]
              abel
        _ ≤ ‖(B ^ n).mulVec v‖ + ‖v‖ := norm_sub_le _ _
        _ ≤ LinearMultistep.matrixInfNorm (B ^ n) * ‖v‖ + ‖v‖ := by
              rw [mulVec_eq_stageAction]
              exact add_le_add_left (norm_stageAction_le (B ^ n) v) ‖v‖
        _ ≤ K * ‖v‖ + ‖v‖ :=
              add_le_add_left (mul_le_mul_of_nonneg_right (hKpow n) (norm_nonneg v)) ‖v‖
        _ = (K + 1) * ‖v‖ := by ring
    linarith
  have hTv : Matrix.mulVecLin (1 - B) v = -w := by
    dsimp [w]
    rw [neg_neg]
  rw [hTv, hw_zero, neg_zero]

private lemma complex_matrix_pow_bound_of_prod {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ∀ (zs : List ℂ), (∀ ζ ∈ zs, ‖ζ‖ < 1) →
      ∀ (M : Matrix (Fin r) (Fin r) ℂ),
        Polynomial.aeval A ((zs.map (fun ζ ↦ X - C ζ)).prod) * M = 0 →
        ∃ C_M ≥ (0 : ℝ), ∃ ρ_M ∈ Set.Ioo (0 : ℝ) 1,
          ∀ n : ℕ, ∀ i j : Fin r, ‖(A ^ n * M) i j‖ ≤ C_M * ρ_M ^ n := by
  intro zs
  induction zs with
  | nil =>
    intro _ M hM
    simp only [List.map_nil, List.prod_nil, map_one, one_mul] at hM
    subst hM
    refine ⟨0, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun n i j ↦ ?_⟩
    simp
  | cons ζ zs ih =>
    intro hzs M hM
    have hζ_lt : ‖ζ‖ < 1 := hzs ζ List.mem_cons_self
    have hzs_lt : ∀ w ∈ zs, ‖w‖ < 1 := fun w hw ↦ hzs w (List.mem_cons_of_mem ζ hw)
    let M' : Matrix (Fin r) (Fin r) ℂ := A * M - ζ • M
    have hM' : Polynomial.aeval A ((zs.map (fun w ↦ X - C w)).prod) * M' = 0 := by
      have hcomm : ((ζ :: zs).map (fun w ↦ X - C w)).prod =
          (zs.map (fun w ↦ X - C w)).prod * (X - C ζ) := by
        rw [List.map_cons, List.prod_cons, mul_comm]
      rw [hcomm, map_mul, mul_assoc] at hM
      have hfactor : Polynomial.aeval A (X - C ζ) * M = M' := by
        dsimp [M']
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mul,
          smul_mul_assoc, one_mul]
      rwa [hfactor] at hM
    obtain ⟨C', hC', ρ', hρ', ih_bound⟩ := ih hzs_lt M' hM'
    have hAM_eq : A * M = ζ • M + M' := by
      dsimp [M']
      abel
    have hduhamel : ∀ n : ℕ,
        A ^ n * M =
          (ζ ^ n) • M + ∑ m ∈ Finset.range n, (ζ ^ (n - 1 - m)) • (A ^ m * M') := by
      intro n
      induction n with
      | zero =>
        simp
      | succ k ih_n =>
        rw [pow_succ', mul_assoc, ih_n, Matrix.mul_add, Matrix.mul_smul, hAM_eq,
          smul_add, smul_smul, ← pow_succ, Matrix.mul_sum]
        have hsum_step :
            ∑ x ∈ Finset.range k, A * ((ζ ^ (k - 1 - x)) • (A ^ x * M')) =
              ∑ x ∈ Finset.range k, (ζ ^ (k - (x + 1))) • (A ^ (x + 1) * M') := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Matrix.mul_smul, ← mul_assoc, ← pow_succ', Nat.sub_sub, Nat.add_comm 1 x]
        rw [hsum_step]
        have hrange_succ :
            ∑ m ∈ Finset.range (k + 1), (ζ ^ (k - m)) • (A ^ m * M') =
              (∑ x ∈ Finset.range k, (ζ ^ (k - (x + 1))) • (A ^ (x + 1) * M')) +
                (ζ ^ k) • M' := by
          rw [Finset.sum_range_succ']
          simp
        simp only [Nat.add_sub_cancel]
        rw [hrange_succ]
        abel
    let r₀ : ℝ := max ‖ζ‖ ρ'
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hρ'.1 (le_max_right _ _)
    have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₀_pos, max_lt hζ_lt hρ'.2⟩
    have hζ_le_r₀ : ‖ζ‖ ≤ r₀ := le_max_left _ _
    have hρ'_le_r₀ : ρ' ≤ r₀ := le_max_right _ _
    obtain ⟨C_poly, hC_poly, ρ_M, hρ_M, hpoly⟩ := poly_geometric_le_geometric hr₀_mem 1
    have hρ_M_mem : ρ_M ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr₀_pos hρ_M.1, hρ_M.2⟩
    let B_M : ℝ := ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖
    have hB_M_nonneg : 0 ≤ B_M :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hM_le_BM : ∀ i j : Fin r, ‖M i j‖ ≤ B_M := by
      intro i j
      have h1 : ‖M i j‖ ≤ ∑ k : Fin r, ‖M i k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ k : Fin r, ‖M i k‖ ≤ B_M :=
        Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact h1.trans h2
    let C_M : ℝ := B_M + C' * r₀⁻¹ * C_poly
    refine ⟨C_M, by positivity, ρ_M, hρ_M_mem, fun n i j ↦ ?_⟩
    rw [hduhamel n, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
    have hterm1 : ‖(ζ ^ n) • M i j‖ ≤ B_M * ρ_M ^ n := by
      rw [smul_eq_mul, norm_mul, norm_pow]
      calc
        ‖ζ‖ ^ n * ‖M i j‖
            ≤ r₀ ^ n * B_M :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ_le_r₀ n)
                (hM_le_BM i j) (norm_nonneg _) (pow_nonneg hr₀_pos.le n)
        _ = B_M * r₀ ^ n := mul_comm _ _
        _ ≤ B_M * ρ_M ^ n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr₀_pos.le hρ_M.1.le n) hB_M_nonneg
    have hterm2 :
        ‖∑ m ∈ Finset.range n, ((ζ ^ (n - 1 - m)) • (A ^ m * M')) i j‖ ≤
          (C' * r₀⁻¹ * C_poly) * ρ_M ^ n := by
      have heach : ∀ m ∈ Finset.range n,
          ‖((ζ ^ (n - 1 - m)) • (A ^ m * M')) i j‖ ≤ C' * r₀⁻¹ * r₀ ^ n := by
        intro m hm
        have hmn : m < n := Finset.mem_range.mp hm
        have hsum_exp : (n - 1 - m) + m = n - 1 := by omega
        have hr₀_pow_pred : r₀ * r₀ ^ (n - 1) = r₀ ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hr₀_split : r₀ ^ (n - 1 - m) * r₀ ^ m = r₀⁻¹ * r₀ ^ n := by
          rw [← pow_add, hsum_exp, ← hr₀_pow_pred, inv_mul_cancel_left₀ hr₀_pos.ne']
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
        calc
          ‖ζ‖ ^ (n - 1 - m) * ‖(A ^ m * M') i j‖
              ≤ r₀ ^ (n - 1 - m) * (C' * ρ' ^ m) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ_le_r₀ _)
                  (ih_bound m i j) (norm_nonneg _) (pow_nonneg hr₀_pos.le _)
          _ ≤ r₀ ^ (n - 1 - m) * (C' * r₀ ^ m) := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr₀_pos.le _)
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hρ'.1.le hρ'_le_r₀ m) hC'
          _ = C' * (r₀ ^ (n - 1 - m) * r₀ ^ m) := by ring
          _ = C' * r₀⁻¹ * r₀ ^ n := by
                rw [hr₀_split]
                ring
      calc
        ‖∑ m ∈ Finset.range n, ((ζ ^ (n - 1 - m)) • (A ^ m * M')) i j‖
            ≤ ∑ m ∈ Finset.range n, ‖((ζ ^ (n - 1 - m)) • (A ^ m * M')) i j‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range n, C' * r₀⁻¹ * r₀ ^ n :=
              Finset.sum_le_sum heach
        _ = (n : ℝ) * (C' * r₀⁻¹ * r₀ ^ n) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (C' * r₀⁻¹) * ((((n : ℝ) + 1) ^ 1) * r₀ ^ n) := by
              rw [pow_one]
              have hnn : 0 ≤ C' * r₀⁻¹ * r₀ ^ n := by positivity
              linarith
        _ ≤ (C' * r₀⁻¹) * (C_poly * ρ_M ^ n) :=
              mul_le_mul_of_nonneg_left (hpoly n) (by positivity)
        _ = (C' * r₀⁻¹ * C_poly) * ρ_M ^ n := by ring
    calc
      ‖(ζ ^ n) • M i j + ∑ m ∈ Finset.range n, ((ζ ^ (n - 1 - m)) • (A ^ m * M')) i j‖
          ≤ ‖(ζ ^ n) • M i j‖ +
              ‖∑ m ∈ Finset.range n, ((ζ ^ (n - 1 - m)) • (A ^ m * M')) i j‖ :=
            norm_add_le _ _
      _ ≤ B_M * ρ_M ^ n + (C' * r₀⁻¹ * C_poly) * ρ_M ^ n := add_le_add hterm1 hterm2
      _ = C_M * ρ_M ^ n := by
            dsimp [C_M]
            ring

private lemma scalar_mulVec {r : ℕ} (ζ : ℂ) (v : Fin r → ℂ) :
    (Matrix.scalar (Fin r) ζ).mulVec v = ζ • v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private lemma multiset_exists_list_prod {R : Type*} [CommMonoid R] {α : Type*}
    (s : Multiset α) (f : α → R) :
    ∃ zs : List α, (zs : Multiset α) = s ∧ (Multiset.map f s).prod = (zs.map f).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨[], rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨zs, rfl, _⟩ := ih
    exact ⟨a :: zs, rfl, by simp⟩

/-- **Spectral projector, group inverse, and complementary geometric decay** for a strictly stable
$r$-stage general linear method ($r \ge 1$): there exist real $r \times r$ matrices $P$ (the
spectral projector onto $\ker(I_r - B)$ along $\mathrm{im}(I_r - B)$) and $S$ (the group inverse of
$I_r - B$), together with constants $C_{\mathrm{dec}} \ge 1$ and $\rho \in (0, 1)$, such that
$P^2 = P$, $B P = P B = P$, $P S = S P = 0$, $(I_r - B) S = S (I_r - B) = I_r - P$, and
$\|(I_r - P) B^n\|_\infty \le C_{\mathrm{dec}} \rho^n$ for every $n \in \mathbb{N}$. -/
theorem GeneralLinearMethod.IsStrictlyStable.exists_spectral_split
    {r : ℕ} {E : Type u} {G : GeneralLinearMethod r E}
    (hr : 1 ≤ r) (hstab : G.IsStrictlyStable) :
    ∃ (P S : Matrix (Fin r) (Fin r) ℝ) (C_dec ρ : ℝ),
      P * P = P ∧
      G.propMatrix * P = P ∧
      P * G.propMatrix = P ∧
      P * S = 0 ∧
      S * P = 0 ∧
      (1 - G.propMatrix) * S = 1 - P ∧
      S * (1 - G.propMatrix) = 1 - P ∧
      1 ≤ C_dec ∧
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ,
        LinearMultistep.matrixInfNorm ((1 - P) * G.propMatrix ^ n) ≤ C_dec * ρ ^ n := by
  obtain ⟨⟨K, _, hKpow⟩, _, hroots⟩ := GeneralLinearMethod.isStrictlyStable_iff.mp hstab
  let B : Matrix (Fin r) (Fin r) ℝ := G.propMatrix
  let T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) := Matrix.mulVecLin (1 - B)
  have hker_sq := ker_sq_le_ker_of_powerBounded B hKpow
  have hdisj : Disjoint (LinearMap.ker T) (LinearMap.range T) := by
    rw [Submodule.disjoint_def]
    intro x hx_ker hx_ran
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx_ran
    exact hker_sq v (LinearMap.mem_ker.mp hx_ker)
  have hcodisj : Codisjoint (LinearMap.ker T) (LinearMap.range T) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T) (LinearMap.range T)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    omega
  have hcompl : IsCompl (LinearMap.ker T) (LinearMap.range T) := ⟨hdisj, hcodisj⟩
  let U : Submodule ℝ (Fin r → ℝ) := LinearMap.ker T
  let W : Submodule ℝ (Fin r → ℝ) := LinearMap.range T
  let π : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) := U.projection W hcompl
  let pW : (Fin r → ℝ) →ₗ[ℝ] W := W.projectionOnto U hcompl.symm
  have hπ_add : ∀ x : Fin r → ℝ, π x + (pW x : Fin r → ℝ) = x :=
    fun x ↦ Submodule.projection_add_projection_eq_self hcompl x
  have h1_sub_π : ∀ x : Fin r → ℝ, x - π x = (pW x : Fin r → ℝ) := by
    intro x
    ext i
    have hi := congr_fun (hπ_add x) i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  let TW : W →ₗ[ℝ] W :=
    LinearMap.codRestrict W (T.comp W.subtype) (fun w ↦ LinearMap.mem_range_self T w)
  have hTW_inj : Function.Injective TW := by
    intro w₁ w₂ hw
    have hval : (TW w₁ : Fin r → ℝ) = (TW w₂ : Fin r → ℝ) := congr_arg Subtype.val hw
    change T (w₁ : Fin r → ℝ) = T (w₂ : Fin r → ℝ) at hval
    have hT_sub : T ((w₁ - w₂ : W) : Fin r → ℝ) = 0 := by
      rw [Submodule.coe_sub, map_sub, hval, sub_self]
    have hmem_ker : ((w₁ - w₂ : W) : Fin r → ℝ) ∈ U := LinearMap.mem_ker.mpr hT_sub
    have hzero_val : ((w₁ - w₂ : W) : Fin r → ℝ) = 0 :=
      Submodule.disjoint_def.mp hdisj _ hmem_ker (w₁ - w₂).property
    exact sub_eq_zero.mp (Subtype.ext hzero_val)
  let eW : W ≃ₗ[ℝ] W := LinearEquiv.ofInjectiveEndo TW hTW_inj
  have heW_apply : ∀ w : W, ((eW w : W) : Fin r → ℝ) = T (w : Fin r → ℝ) := by
    intro w
    rfl
  let σ : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) := W.subtype.comp (eW.symm.toLinearMap.comp pW)
  let P : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' π
  let S : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' σ
  have hPP : P * P = P := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
    refine LinearMap.ext fun x ↦ ?_
    have hidem := Submodule.isIdempotentElem_projection hcompl
    exact LinearMap.congr_fun hidem x
  have hTP_zero : (1 - B) * P = 0 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_zero]
    refine LinearMap.ext fun x ↦ ?_
    change T (π x) = 0
    exact LinearMap.mem_ker.mp (Submodule.projection_apply_mem hcompl x)
  have hBP : B * P = P := by
    rw [sub_mul, one_mul, sub_eq_zero] at hTP_zero
    exact hTP_zero.symm
  have hPT_zero : P * (1 - B) = 0 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', Matrix.mulVecLin_zero]
    refine LinearMap.ext fun x ↦ ?_
    change π (T x) = 0
    exact Submodule.projection_apply_of_mem_right hcompl (LinearMap.mem_range_self T x)
  have hPB : P * B = P := by
    rw [mul_sub, mul_one, sub_eq_zero] at hPT_zero
    exact hPT_zero.symm
  have hPS : P * S = 0 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix',
      Matrix.mulVecLin_zero]
    refine LinearMap.ext fun x ↦ ?_
    change π (σ x) = 0
    exact Submodule.projection_apply_of_mem_right hcompl (eW.symm (pW x)).property
  have hSP : S * P = 0 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix',
      Matrix.mulVecLin_zero]
    refine LinearMap.ext fun x ↦ ?_
    change σ (π x) = 0
    have hpW_zero : pW (π x) = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcompl.symm
        (Submodule.projection_apply_mem hcompl x)
    simp [σ, hpW_zero]
  have h1P_lin : (1 - P).mulVecLin = LinearMap.id - π := by
    refine LinearMap.ext fun x ↦ ?_
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVecLin_apply,
      LinearMap.mulVecLin_toMatrix', LinearMap.sub_apply, LinearMap.id_apply]
  have hTS : (1 - B) * S = 1 - P := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, h1P_lin, LinearMap.mulVecLin_toMatrix']
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, h1_sub_π x]
    change T ((eW.symm (pW x) : W) : Fin r → ℝ) = (pW x : Fin r → ℝ)
    rw [← heW_apply, LinearEquiv.apply_symm_apply]
  have hST : S * (1 - B) = 1 - P := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, h1P_lin, LinearMap.mulVecLin_toMatrix']
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, h1_sub_π x]
    change ((eW.symm (pW (T x)) : W) : Fin r → ℝ) = (pW x : Fin r → ℝ)
    have hTx : T x = ((eW (pW x) : W) : Fin r → ℝ) := by
      conv_lhs => rw [← hπ_add x]
      rw [map_add, LinearMap.mem_ker.mp (Submodule.projection_apply_mem hcompl x), zero_add,
        heW_apply]
    rw [hTx, Submodule.projectionOnto_apply_left hcompl.symm (eW (pW x)),
      LinearEquiv.symm_apply_apply]
  let Q : Matrix (Fin r) (Fin r) ℝ := (1 - P) * B
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hPP, sub_self, sub_zero]
  have h1P_comm : B * (1 - P) = (1 - P) * B := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hBP, hPB]
  have hPQ : P * Q = 0 := by
    dsimp [Q]
    rw [← mul_assoc, mul_sub, mul_one, hPP, sub_self, zero_mul]
  have hP_add_Q : P + Q = B := by
    dsimp [Q]
    rw [sub_mul, one_mul, hPB]
    abel
  have hQ_pow : ∀ m : ℕ, (1 - P) * B ^ (m + 1) = Q ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp [Q]
    | succ k ih =>
      rw [pow_succ' Q (k + 1), ← ih]
      dsimp [Q]
      calc
        (1 - P) * B ^ (k + 1 + 1)
            = ((1 - P) * (1 - P)) * (B * B ^ (k + 1)) := by
              rw [h1P_idem, pow_succ' B (k + 1)]
        _ = (1 - P) * ((1 - P) * B) * B ^ (k + 1) := by
              simp only [mul_assoc]
        _ = (1 - P) * (B * (1 - P)) * B ^ (k + 1) := by
              rw [h1P_comm]
        _ = ((1 - P) * B) * ((1 - P) * B ^ (k + 1)) := by
              simp only [mul_assoc]
  let φℂ : Matrix (Fin r) (Fin r) ℝ →+* Matrix (Fin r) (Fin r) ℂ :=
    (algebraMap ℝ ℂ).mapMatrix
  let Bℂ : Matrix (Fin r) (Fin r) ℂ := φℂ B
  let Pℂ : Matrix (Fin r) (Fin r) ℂ := φℂ P
  let Qℂ : Matrix (Fin r) (Fin r) ℂ := φℂ Q
  let Sℂ : Matrix (Fin r) (Fin r) ℂ := φℂ S
  have hPQ_ℂ : Pℂ * Qℂ = 0 := by
    dsimp [Pℂ, Qℂ]
    rw [← map_mul, hPQ, map_zero]
  have hPB_ℂ : Pℂ + Qℂ = Bℂ := by
    dsimp [Pℂ, Qℂ, Bℂ]
    rw [← map_add, hP_add_Q]
  have hST_ℂ : Sℂ * (1 - Bℂ) = 1 - Pℂ := by
    dsimp [Sℂ, Bℂ, Pℂ]
    rw [← map_one φℂ, ← map_sub, ← map_mul, hST, map_sub, map_one]
  have hQ_roots : ∀ ζ : ℂ, Polynomial.eval ζ Qℂ.charpoly = 0 → ‖ζ‖ < 1 := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp
    rw [Matrix.eval_charpoly] at hζ
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hζ
    rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at hv_ker
    have hQv : Qℂ.mulVec v = ζ • v := hv_ker.symm
    have hPv : Pℂ.mulVec v = 0 := by
      have hζPv : ζ • (Pℂ.mulVec v) = 0 := by
        rw [← Matrix.mulVec_smul, ← hQv, Matrix.mulVec_mulVec, hPQ_ℂ, Matrix.zero_mulVec]
      exact (smul_eq_zero.mp hζPv).resolve_left hζ0
    have hBv : Bℂ.mulVec v = ζ • v := by
      rw [← hPB_ℂ, Matrix.add_mulVec, hPv, hQv, zero_add]
    have haeval_B : Polynomial.aeval ζ B.charpoly = 0 := by
      have hdet_B : (Matrix.scalar (Fin r) ζ - Bℂ).det = 0 := by
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
        rw [Matrix.sub_mulVec, scalar_mulVec, hBv, sub_self]
      have heval_Bℂ : Polynomial.eval ζ Bℂ.charpoly = 0 := by
        rw [Matrix.eval_charpoly]
        exact hdet_B
      have hchar_Bℂ : Bℂ.charpoly = B.charpoly.map (algebraMap ℝ ℂ) :=
        Matrix.charpoly_map B (algebraMap ℝ ℂ)
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hchar_Bℂ]
      exact heval_Bℂ
    obtain ⟨hζ_le, hζ_unit⟩ := hroots ζ haeval_B
    refine lt_of_le_of_ne hζ_le fun hζ_eq1 ↦ hv_ne ?_
    have hζ1 : ζ = 1 := hζ_unit hζ_eq1
    subst hζ1
    rw [one_smul] at hBv
    have h1Bv : (1 - Bℂ).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBv, sub_self]
    calc
      v = v - Pℂ.mulVec v := by rw [hPv, sub_zero]
      _ = (1 - Pℂ).mulVec v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = (Sℂ * (1 - Bℂ)).mulVec v := by rw [hST_ℂ]
      _ = Sℂ.mulVec ((1 - Bℂ).mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h1Bv, Matrix.mulVec_zero]
  obtain ⟨zs, hzs_eq, hzs_prod⟩ :=
    multiset_exists_list_prod Qℂ.charpoly.roots (fun ζ ↦ X - C ζ)
  have hQ_splits := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits Qℂ.charpoly)
  rw [(Matrix.charpoly_monic Qℂ).leadingCoeff, map_one, one_mul, hzs_prod] at hQ_splits
  have hzs_lt : ∀ ζ ∈ zs, ‖ζ‖ < 1 := by
    intro ζ hζ_mem
    have hmem_roots : ζ ∈ Qℂ.charpoly.roots := by
      rw [← hzs_eq]
      exact Multiset.mem_coe.mpr hζ_mem
    have his_root := (Polynomial.mem_roots (Matrix.charpoly_monic Qℂ).ne_zero).mp hmem_roots
    exact hQ_roots ζ his_root
  have hann : Polynomial.aeval Qℂ ((zs.map (fun ζ ↦ X - C ζ)).prod) * 1 = 0 := by
    rw [← hQ_splits, Matrix.aeval_self_charpoly, zero_mul]
  obtain ⟨C_Q, hC_Q, ρ, hρ, hQℂ_bound⟩ :=
    complex_matrix_pow_bound_of_prod Qℂ zs hzs_lt 1 hann
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let C_dec : ℝ := max 1 (max (LinearMultistep.matrixInfNorm (1 - P)) ((r : ℝ) * C_Q))
  have hC_dec_ge1 : 1 ≤ C_dec := le_max_left _ _
  refine ⟨P, S, C_dec, ρ, hPP, hBP, hPB, hPS, hSP, hTS, hST, hC_dec_ge1, hρ, fun n ↦ ?_⟩
  cases n with
  | zero =>
    simp only [pow_zero, mul_one]
    exact (le_max_left _ _).trans (le_max_right 1 _)
  | succ m =>
    rw [hQ_pow m]
    have hρ_pos : 0 < ρ := hρ.1
    have hQ_norm : LinearMultistep.matrixInfNorm (Q ^ (m + 1)) ≤
        ((r : ℝ) * C_Q) * ρ ^ (m + 1) := by
      rw [LinearMultistep.matrixInfNorm_le_iff (by positivity)]
      intro i
      have hentry : ∀ j : Fin r, |(Q ^ (m + 1)) i j| ≤ C_Q * ρ ^ (m + 1) := by
        intro j
        have hmap_pow : Qℂ ^ (m + 1) * 1 = φℂ (Q ^ (m + 1)) := by
          rw [mul_one, ← map_pow]
        have hbij := hQℂ_bound (m + 1) i j
        rw [hmap_pow] at hbij
        simpa [φℂ, RingHom.mapMatrix_apply, Matrix.map_apply] using hbij
      calc
        ∑ j : Fin r, |(Q ^ (m + 1)) i j|
            ≤ ∑ _j : Fin r, C_Q * ρ ^ (m + 1) := Finset.sum_le_sum fun j _ ↦ hentry j
        _ = ((r : ℝ) * C_Q) * ρ ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hle_Cdec : (r : ℝ) * C_Q ≤ C_dec :=
      (le_max_right _ _).trans (le_max_right 1 _)
    exact hQ_norm.trans (mul_le_mul_of_nonneg_right hle_Cdec (pow_nonneg hρ.1.le _))

/-! ### Decaying stage boundary-layer recurrence solver -/

private lemma stageAction_neg
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageAction M (-Y) = -stageAction M Y := by
  have h := stageAction_sub M (0 : Fin r → E) Y
  simpa using h

private lemma stageAction_finset_sum
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (s : Finset ℕ) (f : ℕ → Fin r → E) :
    stageAction M (∑ k ∈ s, f k) = ∑ k ∈ s, stageAction M (f k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stageAction_add, ih, Finset.sum_insert ha]

private noncomputable def stageActionCLM
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : (Fin r → E) →L[ℝ] (Fin r → E) :=
  LinearMap.mkContinuous
    { toFun := stageAction M
      map_add' := stageAction_add M
      map_smul' := stageAction_smul M }
    (LinearMultistep.matrixInfNorm M)
    (norm_stageAction_le M)

private lemma stageAction_tsum
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) {f : ℕ → Fin r → E} (hf : Summable f) :
    stageAction M (∑' m : ℕ, f m) = ∑' m : ℕ, stageAction M (f m) :=
  (stageActionCLM M).map_tsum hf

/-- **Banach-space decaying stage boundary-layer recurrence solver**: let $E$ be a real Banach
space, let $B, P \in \mathbb{R}^{r \times r}$ satisfy $P^2 = P$ and $B P = P B = P$ with
complementary decay $\|(I_r - P) B^n\|_\infty \le C_{\mathrm{dec}} \rho^n$
($C_{\mathrm{dec}} \ge 1$, $\rho \in (0, 1)$), let $R : \mathbb{N} \to E^r$ satisfy
$\|R(n)\| \le C_R r_R^n$ ($C_R \ge 0$, $r_R \in (0, 1)$), and let $w_0 \in E^r$. Then there exist
$\eta : \mathbb{N} \to E^r$, $C_\eta \ge 0$, and $r_\eta \in (0, 1)$ solving
$\eta(n + 1) - (B \otimes I_E)\eta(n) = R(n)$ for all $n \in \mathbb{N}$ with
$(P \otimes I_E)\eta(0) = -\sum_{m=0}^\infty (P \otimes I_E) R(m)$,
$((I_r - P) \otimes I_E)\eta(0) = ((I_r - P) \otimes I_E) w_0$, and
$\|\eta(n)\| \le C_\eta r_\eta^n$ for all $n \in \mathbb{N}$. -/
theorem exists_decaying_stage_recurrence
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℕ} (B P : Matrix (Fin r) (Fin r) ℝ) {C_dec ρ : ℝ}
    (hP_idem : P * P = P) (hBP : B * P = P) (hPB : P * B = P)
    (hC_dec : 1 ≤ C_dec) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ n : ℕ, LinearMultistep.matrixInfNorm ((1 - P) * B ^ n) ≤ C_dec * ρ ^ n)
    (R : ℕ → Fin r → E) {C_R r_R : ℝ}
    (hC_R : 0 ≤ C_R) (hr_R : r_R ∈ Set.Ioo (0 : ℝ) 1)
    (hR_bound : ∀ n : ℕ, ‖R n‖ ≤ C_R * r_R ^ n)
    (w₀ : Fin r → E) :
    ∃ (η : ℕ → Fin r → E) (C_η r_η : ℝ),
      0 ≤ C_η ∧
      r_η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ n : ℕ, η (n + 1) - stageAction B (η n) = R n) ∧
      stageAction P (η 0) = -∑' m : ℕ, stageAction P (R m) ∧
      stageAction (1 - P) (η 0) = stageAction (1 - P) w₀ ∧
      ∀ n : ℕ, ‖η n‖ ≤ C_η * r_η ^ n := by
  have hC_dec_pos : 0 < C_dec := lt_of_lt_of_le zero_lt_one hC_dec
  have hρ_pos : 0 < ρ := hρ.1
  have hrR_pos : 0 < r_R := hr_R.1
  let NP : ℝ := LinearMultistep.matrixInfNorm P
  have hNP_nonneg : 0 ≤ NP := LinearMultistep.matrixInfNorm_nonneg P
  have hgeom_sum : Summable (fun m : ℕ ↦ r_R ^ m) :=
    summable_geometric_of_lt_one hr_R.1.le hr_R.2
  have hPR_norm : ∀ n m : ℕ,
      ‖stageAction P (R (n + m))‖ ≤ (NP * C_R * r_R ^ n) * r_R ^ m := by
    intro n m
    calc
      ‖stageAction P (R (n + m))‖
          ≤ NP * ‖R (n + m)‖ := norm_stageAction_le P (R (n + m))
      _ ≤ NP * (C_R * r_R ^ (n + m)) :=
            mul_le_mul_of_nonneg_left (hR_bound (n + m)) hNP_nonneg
      _ = (NP * C_R * r_R ^ n) * r_R ^ m := by
            rw [pow_add]
            ring
  have hPR_summable : ∀ n : ℕ, Summable (fun m : ℕ ↦ stageAction P (R (n + m))) :=
    fun n ↦ Summable.of_norm_bounded (hgeom_sum.mul_left _) (hPR_norm n)
  have hPR_norm_summable : ∀ n : ℕ, Summable (fun m : ℕ ↦ ‖stageAction P (R (n + m))‖) :=
    fun n ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hPR_norm n) (hgeom_sum.mul_left _)
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hP_idem, sub_self, sub_zero]
  have hP_1P : P * (1 - P) = 0 := by
    rw [mul_sub, mul_one, hP_idem, sub_self]
  have h1P_P : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hP_idem, sub_self]
  have hB_1P : B * (1 - P) = (1 - P) * B := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hBP, hPB]
  let η : ℕ → Fin r → E := fun n ↦
    (-∑' m : ℕ, stageAction P (R (n + m))) +
      stageAction ((1 - P) * B ^ n) w₀ +
      ∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)
  have hη0_eq : η 0 = (-∑' m : ℕ, stageAction P (R m)) + stageAction (1 - P) w₀ := by
    dsimp [η]
    simp
  have hP_η0 : stageAction P (η 0) = -∑' m : ℕ, stageAction P (R m) := by
    have hsum0 : Summable (fun m : ℕ ↦ stageAction P (R m)) := by
      simpa using hPR_summable 0
    rw [hη0_eq, stageAction_add, stageAction_neg, stageAction_tsum P hsum0,
      ← stageAction_mul, hP_1P, zero_stageAction, add_zero]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [← stageAction_mul, hP_idem]
  have h1P_η0 : stageAction (1 - P) (η 0) = stageAction (1 - P) w₀ := by
    have hsum0 : Summable (fun m : ℕ ↦ stageAction P (R m)) := by
      simpa using hPR_summable 0
    rw [hη0_eq, stageAction_add, stageAction_neg, stageAction_tsum (1 - P) hsum0,
      ← stageAction_mul, h1P_idem]
    have htsum_zero : (∑' m : ℕ, stageAction (1 - P) (stageAction P (R m))) = 0 := by
      have hcongr : ∀ m : ℕ, stageAction (1 - P) (stageAction P (R m)) = 0 := fun m ↦ by
        rw [← stageAction_mul, h1P_P, zero_stageAction]
      simp [hcongr]
    rw [htsum_zero, neg_zero, zero_add]
  have hrec : ∀ n : ℕ, η (n + 1) - stageAction B (η n) = R n := by
    intro n
    have hB_part1 :
        stageAction B (-∑' m : ℕ, stageAction P (R (n + m))) =
          -stageAction P (R n) - ∑' m : ℕ, stageAction P (R (n + 1 + m)) := by
      rw [stageAction_neg, stageAction_tsum B (hPR_summable n)]
      have hbp : (fun m : ℕ ↦ stageAction B (stageAction P (R (n + m)))) =
          fun m : ℕ ↦ stageAction P (R (n + m)) := by
        ext m i
        rw [← stageAction_mul, hBP]
      rw [hbp, (hPR_summable n).tsum_eq_zero_add]
      have hshift : (fun m : ℕ ↦ stageAction P (R (n + (m + 1)))) =
          fun m : ℕ ↦ stageAction P (R (n + 1 + m)) := by
        funext m
        congr 2
        omega
      rw [add_zero, hshift]
      abel
    have hB_pow_step : ∀ j : ℕ, B * ((1 - P) * B ^ j) = (1 - P) * B ^ (j + 1) := by
      intro j
      rw [← mul_assoc, hB_1P, mul_assoc, ← pow_succ']
    have hB_part2 :
        stageAction B (stageAction ((1 - P) * B ^ n) w₀) =
          stageAction ((1 - P) * B ^ (n + 1)) w₀ := by
      rw [← stageAction_mul, hB_pow_step n]
    have hB_part3 :
        stageAction B (∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)) =
          ∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - k)) (R k) := by
      rw [stageAction_finset_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : n - 1 - k + 1 = n - k := by omega
      rw [← stageAction_mul, hB_pow_step (n - 1 - k), hexp]
    have hη_succ :
        η (n + 1) =
          (-∑' m : ℕ, stageAction P (R (n + 1 + m))) +
            stageAction ((1 - P) * B ^ (n + 1)) w₀ +
            ((∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - k)) (R k)) +
              stageAction (1 - P) (R n)) := by
      dsimp [η]
      simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hB_η :
        stageAction B (η n) =
          (-stageAction P (R n) - ∑' m : ℕ, stageAction P (R (n + 1 + m))) +
            stageAction ((1 - P) * B ^ (n + 1)) w₀ +
            ∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - k)) (R k) := by
      dsimp [η]
      rw [stageAction_add, stageAction_add, hB_part1, hB_part2, hB_part3]
    have hR_split : stageAction P (R n) + stageAction (1 - P) (R n) = R n := by
      rw [← add_stageAction, add_sub_cancel, stageAction_one]
    rw [hη_succ, hB_η]
    calc
      ((-∑' m : ℕ, stageAction P (R (n + 1 + m))) +
            stageAction ((1 - P) * B ^ (n + 1)) w₀ +
            ((∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - k)) (R k)) +
              stageAction (1 - P) (R n))) -
          ((-stageAction P (R n) - ∑' m : ℕ, stageAction P (R (n + 1 + m))) +
            stageAction ((1 - P) * B ^ (n + 1)) w₀ +
            ∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - k)) (R k))
          = stageAction P (R n) + stageAction (1 - P) (R n) := by abel
      _ = R n := hR_split
  let r₀ : ℝ := max ρ r_R
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hρ.1 (le_max_left _ _)
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₀_pos, max_lt hρ.2 hr_R.2⟩
  have hρ_le_r₀ : ρ ≤ r₀ := le_max_left _ _
  have hrR_le_r₀ : r_R ≤ r₀ := le_max_right _ _
  obtain ⟨C_poly, hC_poly, r_η, hr_η, hpoly⟩ := poly_geometric_le_geometric hr₀_mem 1
  have hC_poly_pos : 0 < C_poly := lt_of_lt_of_le zero_lt_one hC_poly
  have hr_η_mem : r_η ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr₀_pos hr_η.1, hr_η.2⟩
  have hr₀_le_rη : r₀ ≤ r_η := hr_η.1.le
  have h1_sub_rR : 0 < 1 - r_R := sub_pos.mpr hr_R.2
  let C_η : ℝ := NP * C_R / (1 - r_R) + C_dec * ‖w₀‖ + C_dec * C_R * r₀⁻¹ * C_poly
  have hC_η_nonneg : 0 ≤ C_η := by positivity
  refine ⟨η, C_η, r_η, hC_η_nonneg, hr_η_mem, hrec, hP_η0, h1P_η0, fun n ↦ ?_⟩
  have hrR_le_rη : r_R ≤ r_η := hrR_le_r₀.trans hr₀_le_rη
  have hρ_le_rη : ρ ≤ r_η := hρ_le_r₀.trans hr₀_le_rη
  have hnorm1 : ‖-∑' m : ℕ, stageAction P (R (n + m))‖ ≤
      (NP * C_R / (1 - r_R)) * r_η ^ n := by
    rw [norm_neg]
    calc
      ‖∑' m : ℕ, stageAction P (R (n + m))‖
          ≤ ∑' m : ℕ, ‖stageAction P (R (n + m))‖ :=
            norm_tsum_le_tsum_norm (hPR_norm_summable n)
      _ ≤ ∑' m : ℕ, (NP * C_R * r_R ^ n) * r_R ^ m :=
            (hPR_norm_summable n).tsum_le_tsum (hPR_norm n) (hgeom_sum.mul_left _)
      _ = (NP * C_R * r_R ^ n) * (1 - r_R)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr_R.1.le hr_R.2]
      _ = (NP * C_R / (1 - r_R)) * r_R ^ n := by ring
      _ ≤ (NP * C_R / (1 - r_R)) * r_η ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hr_R.1.le hrR_le_rη n) (by positivity)
  have hnorm2 : ‖stageAction ((1 - P) * B ^ n) w₀‖ ≤ (C_dec * ‖w₀‖) * r_η ^ n := by
    calc
      ‖stageAction ((1 - P) * B ^ n) w₀‖
          ≤ LinearMultistep.matrixInfNorm ((1 - P) * B ^ n) * ‖w₀‖ :=
            norm_stageAction_le _ _
      _ ≤ (C_dec * ρ ^ n) * ‖w₀‖ :=
            mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg w₀)
      _ = (C_dec * ‖w₀‖) * ρ ^ n := by ring
      _ ≤ (C_dec * ‖w₀‖) * r_η ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hρ.1.le hρ_le_rη n) (by positivity)
  have hnorm3 :
      ‖∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖ ≤
        (C_dec * C_R * r₀⁻¹ * C_poly) * r_η ^ n := by
    have heach : ∀ k ∈ Finset.range n,
        ‖stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖ ≤
          C_dec * C_R * r₀⁻¹ * r₀ ^ n := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hsum_exp : (n - 1 - k) + k = n - 1 := by omega
      have hr₀_pow_pred : r₀ * r₀ ^ (n - 1) = r₀ ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hr₀_split : r₀ ^ (n - 1 - k) * r₀ ^ k = r₀⁻¹ * r₀ ^ n := by
        rw [← pow_add, hsum_exp, ← hr₀_pow_pred, inv_mul_cancel_left₀ hr₀_pos.ne']
      calc
        ‖stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖
            ≤ LinearMultistep.matrixInfNorm ((1 - P) * B ^ (n - 1 - k)) * ‖R k‖ :=
              norm_stageAction_le _ _
        _ ≤ (C_dec * ρ ^ (n - 1 - k)) * (C_R * r_R ^ k) :=
              mul_le_mul (hpow (n - 1 - k)) (hR_bound k) (norm_nonneg _) (by positivity)
        _ ≤ (C_dec * r₀ ^ (n - 1 - k)) * (C_R * r₀ ^ k) := by
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hρ.1.le hρ_le_r₀ _) hC_dec_pos.le
              · exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hr_R.1.le hrR_le_r₀ _) hC_R
        _ = C_dec * C_R * (r₀ ^ (n - 1 - k) * r₀ ^ k) := by ring
        _ = C_dec * C_R * r₀⁻¹ * r₀ ^ n := by
              rw [hr₀_split]
              ring
    calc
      ‖∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖
          ≤ ∑ k ∈ Finset.range n, ‖stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, C_dec * C_R * r₀⁻¹ * r₀ ^ n :=
            Finset.sum_le_sum heach
      _ = (n : ℝ) * (C_dec * C_R * r₀⁻¹ * r₀ ^ n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (C_dec * C_R * r₀⁻¹) * ((((n : ℝ) + 1) ^ 1) * r₀ ^ n) := by
            rw [pow_one]
            have hnn : 0 ≤ C_dec * C_R * r₀⁻¹ * r₀ ^ n := by positivity
            linarith
      _ ≤ (C_dec * C_R * r₀⁻¹) * (C_poly * r_η ^ n) :=
            mul_le_mul_of_nonneg_left (hpoly n) (by positivity)
      _ = (C_dec * C_R * r₀⁻¹ * C_poly) * r_η ^ n := by ring
  dsimp [η]
  calc
    ‖(-∑' m : ℕ, stageAction P (R (n + m))) +
          stageAction ((1 - P) * B ^ n) w₀ +
          ∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖
        ≤ ‖(-∑' m : ℕ, stageAction P (R (n + m))) +
              stageAction ((1 - P) * B ^ n) w₀‖ +
            ‖∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖ :=
          norm_add_le _ _
    _ ≤ ‖-∑' m : ℕ, stageAction P (R (n + m))‖ +
            ‖stageAction ((1 - P) * B ^ n) w₀‖ +
            ‖∑ k ∈ Finset.range n, stageAction ((1 - P) * B ^ (n - 1 - k)) (R k)‖ :=
          add_le_add_left (norm_add_le _ _) _
    _ ≤ (NP * C_R / (1 - r_R)) * r_η ^ n +
            (C_dec * ‖w₀‖) * r_η ^ n +
            (C_dec * C_R * r₀⁻¹ * C_poly) * r_η ^ n :=
          add_le_add (add_le_add hnorm1 hnorm2) hnorm3
    _ = C_η * r_η ^ n := by
          dsimp [C_η]
          ring

/-! ### Worked examples -/

/-- Spectral splitting for the $1$-stage scalar `forwardEulerLinearGLM` ($B = I_1$):
`IsStrictlyStable.exists_spectral_split` yields the unique projector $P = I_1$ and trivial group
inverse $S = 0$. -/
theorem forwardEulerLinearGLM_spectral_split :
    ∃ (P S : Matrix (Fin 1) (Fin 1) ℝ) (C_dec ρ : ℝ),
      P = 1 ∧
      S = 0 ∧
      1 ≤ C_dec ∧
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ,
        LinearMultistep.matrixInfNorm ((1 - P) * forwardEulerLinearGLM.propMatrix ^ n) ≤
          C_dec * ρ ^ n := by
  obtain ⟨P, S, C_dec, ρ, _, _, _, hPS, _, hTS, _, hC_dec, hρ, hpow⟩ :=
    isStrictlyStable_forwardEulerLinearGLM.exists_spectral_split le_rfl
  rw [forwardEulerLinearGLM_propMatrix, sub_self, zero_mul] at hTS
  have hP1 : P = 1 := (sub_eq_zero.mp hTS.symm).symm
  rw [hP1, one_mul] at hPS
  exact ⟨P, S, C_dec, ρ, hP1, hPS, hC_dec, hρ, hpow⟩

/-- Explicit $2$-stage scalar general linear method with stage propagation matrix
$B = \mathrm{diag}(1, 1/2)$ and stage increment $\Phi(t, Y, h) = Y$, coupling a principal
consistency mode ($\zeta_1 = 1$) with a strictly damped parasitic stage mode ($\zeta_2 = 1/2$). -/
@[expose] noncomputable def dampedTwoStageGLM : GeneralLinearMethod 2 ℝ where
  propMatrix := Matrix.of ![![1, 0], ![0, 1 / 2]]
  increment := fun _ Y _ ↦ Y

private lemma dampedTwoStageGLM_propMatrix :
    dampedTwoStageGLM.propMatrix = Matrix.of ![![1, 0], ![0, 1 / 2]] := by
  rfl

private lemma dampedTwoStageGLM_propMatrix_pow (n : ℕ) :
    dampedTwoStageGLM.propMatrix ^ n =
      Matrix.of ![![1, 0], ![0, (1 / 2 : ℝ) ^ n]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  | succ m ih =>
    rw [pow_succ', ih, dampedTwoStageGLM_propMatrix]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']

/-- `dampedTwoStageGLM` is strictly stable: $\|B^n\|_\infty = 1$ for all $n \in \mathbb{N}$ and
$\chi_B(\zeta) = (\zeta - 1)(\zeta - 1/2)$ has roots $\{1, 1/2\}$ with $|1/2| < 1$. -/
theorem isStrictlyStable_dampedTwoStageGLM :
    dampedTwoStageGLM.IsStrictlyStable := by
  rw [GeneralLinearMethod.isStrictlyStable_iff]
  have hchar : dampedTwoStageGLM.propMatrix.charpoly = (X - 1) * (X - C (1 / 2 : ℝ)) := by
    rw [Matrix.charpoly_fin_two, dampedTwoStageGLM_propMatrix]
    have htr : (Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]]).trace = 1 + 1 / 2 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet : (Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]]).det = 1 / 2 := by
      simp [Matrix.det_fin_two]
    rw [htr, hdet, map_add, map_one]
    ring
  refine ⟨⟨1, le_rfl, fun n ↦ ?_⟩, ?_, fun ζ hζ ↦ ?_⟩
  · rw [dampedTwoStageGLM_propMatrix_pow, LinearMultistep.matrixInfNorm_le_iff zero_le_one]
    intro i
    fin_cases i
    · simp [Fin.sum_univ_two]
    · rw [Fin.sum_univ_two]
      change |(0 : ℝ)| + |(1 / 2 : ℝ) ^ n| ≤ 1
      rw [abs_zero, zero_add, abs_of_nonneg (pow_nonneg (by norm_num) n)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [hchar]
    simp
  · rw [hchar, map_mul, mul_eq_zero] at hζ
    rcases hζ with h1 | hhalf
    · simp only [map_sub, aeval_X, map_one, sub_eq_zero] at h1
      subst h1
      exact ⟨by simp, fun _ ↦ rfl⟩
    · rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hhalf
      subst hhalf
      have hnorm_half : ‖algebraMap ℝ ℂ (1 / 2 : ℝ)‖ = (1 / 2 : ℝ) := by
        change ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2
        rw [Complex.norm_real]
        norm_num
      rw [hnorm_half]
      exact ⟨by norm_num, fun h ↦ False.elim (by norm_num at h)⟩

/-- Spectral splitting and boundary-layer decay for `dampedTwoStageGLM` with geometric forcing
$R(n) = ((1/3)^n, (1/2)^n)^\top$ and initial stage vector $w_0 = (1, 1)^\top$: the spectral
projector and group inverse are $P = \mathrm{diag}(1, 0)$ and $S = \mathrm{diag}(0, 2)$, the
decaying boundary-layer solution satisfies $\eta(0) = (-3/2, 1)^\top$, and away from $t_0$
($\delta \le N h$) it obeys $\|\eta(N)\| \le C_\delta h^M$ to every step order $M \in \mathbb{N}$.
-/
theorem dampedTwoStageGLM_joint_boundary_layer_decay :
    ∃ (P S : Matrix (Fin 2) (Fin 2) ℝ) (η : ℕ → Fin 2 → ℝ),
      P = Matrix.of ![![1, 0], ![0, 0]] ∧
      S = Matrix.of ![![0, 0], ![0, 2]] ∧
      (∀ n : ℕ,
        η (n + 1) - stageAction dampedTwoStageGLM.propMatrix (η n) =
          ![(1 / 3 : ℝ) ^ n, (1 / 2 : ℝ) ^ n]) ∧
      η 0 = ![-(3 / 2 : ℝ), 1] ∧
      ∀ δ > (0 : ℝ), ∀ M : ℕ, ∃ C_δ ≥ (0 : ℝ),
        ∀ {h : ℝ}, 0 < h → ∀ {N : ℕ}, δ ≤ (N : ℝ) * h →
          ‖η N‖ ≤ C_δ * h ^ M := by
  have hr2 : 1 ≤ 2 := by decide
  obtain ⟨P, S, C_dec, ρ, hPP, hBP, hPB, hPS, _, hTS, _, hC_dec, hρ, hpow⟩ :=
    isStrictlyStable_dampedTwoStageGLM.exists_spectral_split hr2
  have hP_eq : P = Matrix.of ![![1, 0], ![0, 0]] := by
    have hbp10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hBP
    have hbp11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hBP
    have hpb01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hPB
    have hts00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hTS
    simp [dampedTwoStageGLM_propMatrix, Matrix.mul_apply, Fin.sum_univ_two] at hbp10 hbp11
    simp [dampedTwoStageGLM_propMatrix, Matrix.mul_apply, Fin.sum_univ_two] at hpb01 hts00
    have hp10 : P 1 0 = 0 := by linarith
    have hp11 : P 1 1 = 0 := by linarith
    have hp01 : P 0 1 = 0 := by linarith
    have hp00 : P 0 0 = 1 := by linarith
    ext i j
    fin_cases i
    · fin_cases j
      · simpa using hp00
      · simpa using hp01
    · fin_cases j
      · simpa using hp10
      · simpa using hp11
  have hS_eq : S = Matrix.of ![![0, 0], ![0, 2]] := by
    have hps00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hPS
    have hps01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hPS
    have hts10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hTS
    have hts11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hTS
    simp [hP_eq, Matrix.mul_apply, Fin.sum_univ_two] at hps00 hps01
    simp [hP_eq, dampedTwoStageGLM_propMatrix, Matrix.mul_apply, Fin.sum_univ_two] at hts10 hts11
    have hs10 : S 1 0 = 0 := hts10.resolve_left (by norm_num)
    have hs11 : S 1 1 = 2 := by linarith
    ext i j
    fin_cases i
    · fin_cases j
      · simpa using hps00
      · simpa using hps01
    · fin_cases j
      · simpa using hs10
      · simpa using hs11
  let R : ℕ → Fin 2 → ℝ := fun n ↦ ![(1 / 3 : ℝ) ^ n, (1 / 2 : ℝ) ^ n]
  have hrR_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hR_bound : ∀ n : ℕ, ‖R n‖ ≤ 1 * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i
    · change |(1 / 3 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ n
      rw [abs_of_nonneg (pow_nonneg (by norm_num) n)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    · change |(1 / 2 : ℝ) ^ n| ≤ (1 / 2 : ℝ) ^ n
      rw [abs_of_nonneg (pow_nonneg (by norm_num) n)]
  obtain ⟨η, C_η, r_η, hC_η, hr_η, hrec, hP_η0, h1P_η0, hη_bound⟩ :=
    exists_decaying_stage_recurrence dampedTwoStageGLM.propMatrix P hPP hBP hPB hC_dec hρ hpow
      R zero_le_one hrR_mem hR_bound ![1, 1]
  have hη0_0 : η 0 0 = -(3 / 2 : ℝ) := by
    have h0 := congr_fun hP_η0 0
    have hsum_apply :
        (∑' m : ℕ, stageAction P (R m)) 0 = ∑' m : ℕ, (1 / 3 : ℝ) ^ m := by
      let hproj : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
      have hsumm : Summable (fun m : ℕ ↦ stageAction P (R m)) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one hrR_mem.1.le hrR_mem.2).mul_left
            (LinearMultistep.matrixInfNorm P)) fun m ↦ ?_
        calc
          ‖stageAction P (R m)‖
              ≤ LinearMultistep.matrixInfNorm P * ‖R m‖ := norm_stageAction_le P (R m)
          _ ≤ LinearMultistep.matrixInfNorm P * (1 * (1 / 2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left (hR_bound m) (LinearMultistep.matrixInfNorm_nonneg P)
          _ = LinearMultistep.matrixInfNorm P * (1 / 2 : ℝ) ^ m := by ring
      have hp0 := hproj.map_tsum hsumm
      simp only [hproj, ContinuousLinearMap.proj_apply] at hp0
      rw [hp0]
      refine tsum_congr fun m ↦ ?_
      rw [hP_eq]
      simp [R, stageAction_apply, Fin.sum_univ_two]
    rw [Pi.neg_apply, hsum_apply, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h0
    simp [hP_eq, stageAction_apply, Fin.sum_univ_two] at h0
    linarith
  have hη0_1 : η 0 1 = 1 := by
    have h1 := congr_fun h1P_η0 1
    simpa [hP_eq, stageAction_apply, Fin.sum_univ_two] using h1
  have hη0_eq : η 0 = ![-(3 / 2 : ℝ), 1] := by
    ext i
    fin_cases i
    · simpa using hη0_0
    · simpa using hη0_1
  refine ⟨P, S, η, hP_eq, hS_eq, hrec, hη0_eq, fun δ hδ M ↦ ?_⟩
  obtain ⟨C_g, hC_g, hgeom_step⟩ := geometric_le_step_pow_of_away hr_η hδ M
  refine ⟨C_η * C_g, mul_nonneg hC_η hC_g, fun {h} hh {N} hNh ↦ ?_⟩
  calc
    ‖η N‖ ≤ C_η * r_η ^ N := hη_bound N
    _ ≤ C_η * (C_g * h ^ M) := mul_le_mul_of_nonneg_left (hgeom_step hh hNh) hC_η
    _ = (C_η * C_g) * h ^ M := by ring

end NumericalAnalysis
