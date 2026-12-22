module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary $\mathrm{SL}(2, \mathbb{R})$ Ruelle–Oseledets Decay

This module proves an elementary, self-contained $2 \times 2$ $\mathrm{SL}(2, \mathbb{R})$
Ruelle–Oseledets theorem: any cocycle iterate sequence $T_n = M_{n-1} \cdots M_0$ in
$\mathrm{SL}(2, \mathbb{R})$ with uniformly bounded steps $\|M_k\| \le C$ and positive
exponential growth rate $\lim_{n \to \infty} n^{-1} \log \|T_n\| = L > 0$ admits a unit vector
$v \in \mathbb{R}^2$ satisfying $\|T_n v\| \le K e^{-(L/4) n}$ for all $n \in \mathbb{N}$.

## Main declarations

- `Dynamics.Vec2ℝ`, `Dynamics.Mat2ℝ`: abbreviations for $\mathbb{R}^2$ and
  $\mathrm{Mat}_2(\mathbb{R})$.
- `Dynamics.norm_sq_vec2`: squared Euclidean norm formula on `Vec2ℝ`.
- `Dynamics.exists_exp_decaying_vec_sl2`: existence of an exponentially decaying unit vector
  for unimodular $2 \times 2$ cocycle iterates with positive growth rate.
-/

@[expose] public section

noncomputable section

open Filter Topology Real
open scoped InnerProductSpace Matrix

namespace Dynamics

section ElementarySL2Oseledets

/-- Real 2-dimensional Euclidean space `ℝ²`. -/
abbrev Vec2ℝ : Type := EuclideanSpace ℝ (Fin 2)

/-- Real `2 × 2` matrices. -/
abbrev Mat2ℝ : Type := Matrix (Fin 2) (Fin 2) ℝ

private def cross2 (u v : Vec2ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

private def rot90 (w : Vec2ℝ) : Vec2ℝ := WithLp.toLp 2 ![-w 1, w 0]

/-- Squared Euclidean norm on `Vec2ℝ` in coordinates. -/
lemma norm_sq_vec2 (w : Vec2ℝ) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_vec2 (u v : Vec2ℝ) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_rot90 (w : Vec2ℝ) : ‖rot90 w‖ = ‖w‖ := by
  have hsq : ‖rot90 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_vec2, norm_sq_vec2]
    simp only [rot90, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg (rot90 w), norm_nonneg w]

private lemma inner_self_rot90 (w : Vec2ℝ) : ⟪w, rot90 w⟫_ℝ = 0 := by
  rw [inner_vec2]
  simp only [rot90, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cross2_self_rot90 (w : Vec2ℝ) : cross2 w (rot90 w) = ‖w‖ ^ 2 := by
  rw [cross2, norm_sq_vec2]
  simp only [rot90, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cross2_toEuclideanCLM (B : Mat2ℝ) (u v : Vec2ℝ) :
    cross2 (Matrix.toEuclideanCLM (𝕜 := ℝ) B u) (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) =
      B.det * cross2 u v := by
  simp only [cross2, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma lagrange_vec2 (u v : Vec2ℝ) :
    ⟪u, v⟫_ℝ ^ 2 + cross2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_vec2, cross2, norm_sq_vec2, norm_sq_vec2]
  ring

private lemma abs_cross2_le_norm_mul (u v : Vec2ℝ) : |cross2 u v| ≤ ‖u‖ * ‖v‖ := by
  have hsq : cross2 u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hl := lagrange_vec2 u v
    nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))] at h

private lemma norm_sub_le_sqrt_two_mul_abs_cross2 {u v : Vec2ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinn : 0 ≤ ⟪u, v⟫_ℝ) :
    ‖u - v‖ ≤ Real.sqrt 2 * |cross2 u v| := by
  have hle1 : ⟪u, v⟫_ℝ ≤ 1 := by
    have h := real_inner_le_norm u v
    rwa [hu, hv, mul_one] at h
  have hsq : ‖u - v‖ ^ 2 ≤ (Real.sqrt 2 * |cross2 u v|) ^ 2 := by
    rw [norm_sub_sq_real, hu, hv, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    have hl := lagrange_vec2 u v
    rw [hu, hv] at hl
    nlinarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

private lemma exists_min_unit_vec_sl2 (B : Mat2ℝ) (hdet : B.det = 1) :
    ∃ v : Vec2ℝ, ‖v‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B v‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖⁻¹ := by
  let L : Vec2ℝ →L[ℝ] Vec2ℝ := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hsphere_ne : (Metric.sphere (0 : Vec2ℝ) 1).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : Vec2ℝ)‖ ^ 2 = 1 := by
      rw [norm_sq_vec2]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : Vec2ℝ)]
  obtain ⟨w, hw_mem, hw_max⟩ := (isCompact_sphere (0 : Vec2ℝ) 1).exists_isMaxOn hsphere_ne
    (continuous_norm.comp L.continuous).continuousOn
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_mem
  have hLw_eq : ‖L w‖ = ‖L‖ := by
    refine le_antisymm ?_ ?_
    · simpa [hw_norm] using L.le_opNorm w
    · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hunit : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Vec2ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
        have hle : ‖L (‖x‖⁻¹ • x)‖ ≤ ‖L w‖ := hw_max hunit
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hxpos.le
        rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at hmul
  let v : Vec2ℝ := rot90 w
  have hv_norm : ‖v‖ = 1 := (norm_rot90 w).trans hw_norm
  have hwv_inn : ⟪w, v⟫_ℝ = 0 := inner_self_rot90 w
  let φ : ℝ → ℝ := fun θ ↦ ‖L (Real.cos θ • w + Real.sin θ • v)‖ ^ 2
  have hφ_eq : ∀ θ : ℝ, φ θ =
      Real.cos θ ^ 2 * ‖L w‖ ^ 2 + 2 * Real.cos θ * Real.sin θ * ⟪L w, L v⟫_ℝ +
        Real.sin θ ^ 2 * ‖L v‖ ^ 2 := fun θ ↦ by
    dsimp only [φ]
    rw [map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hφ_le : ∀ θ : ℝ, φ θ ≤ φ 0 := fun θ ↦ by
    have hunit : Real.cos θ • w + Real.sin θ • v ∈ Metric.sphere (0 : Vec2ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖Real.cos θ • w + Real.sin θ • v‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hw_norm, hv_norm, inner_smul_left, inner_smul_right,
          hwv_inn]
        simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (Real.cos θ • w + Real.sin θ • v)]
    have hle := hw_max hunit
    dsimp only [φ] at hle ⊢
    simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hmax : IsLocalMax φ 0 :=
    (isMaxOn_univ_iff.mpr hφ_le).isLocalMax Filter.univ_mem
  have hderiv : HasDerivAt φ (2 * ⟪L w, L v⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun θ ↦ Real.cos θ ^ 2 * ‖L w‖ ^ 2) 0 0 := by
      simpa using (((Real.hasDerivAt_cos 0).pow 2).mul_const (‖L w‖ ^ 2))
    have h2 : HasDerivAt (fun θ ↦ 2 * Real.cos θ * Real.sin θ * ⟪L w, L v⟫_ℝ)
        (2 * ⟪L w, L v⟫_ℝ) 0 := by
      simpa using ((((Real.hasDerivAt_cos 0).const_mul 2).mul (Real.hasDerivAt_sin 0)).mul_const
        ⟪L w, L v⟫_ℝ)
    have h3 : HasDerivAt (fun θ ↦ Real.sin θ ^ 2 * ‖L v‖ ^ 2) 0 0 := by
      simpa using (((Real.hasDerivAt_sin 0).pow 2).mul_const (‖L v‖ ^ 2))
    have hsum := (h1.add h2).add h3
    simp only [zero_add, add_zero] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall hφ_eq)
  have horth : ⟪L w, L v⟫_ℝ = 0 := by
    have h0 := hmax.hasDerivAt_eq_zero hderiv
    linarith
  have hprod : ‖L w‖ ^ 2 * ‖L v‖ ^ 2 = 1 := by
    have hl := lagrange_vec2 (L w) (L v)
    rw [horth, zero_pow two_ne_zero, zero_add, cross2_toEuclideanCLM, hdet, one_mul,
      cross2_self_rot90, hw_norm] at hl
    simpa using hl.symm
  have hLw_pos : 0 < ‖L w‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖L w‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hprod; norm_num at hprod
  refine ⟨v, hv_norm, ?_⟩
  rw [← hLw_eq]
  have hmul1 : ‖L w‖ * ‖L v‖ = 1 := by
    have hsq : (‖L w‖ * ‖L v‖) ^ 2 = 1 := by rwa [mul_pow]
    nlinarith [mul_nonneg (norm_nonneg (L w)) (norm_nonneg (L v))]
  exact eq_inv_of_mul_eq_one_right hmul1

private lemma one_le_norm_toEuclideanCLM_sl2 (B : Mat2ℝ) (hdet : B.det = 1) :
    1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
  obtain ⟨v, hv, hBv⟩ := exists_min_unit_vec_sl2 B hdet
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖⁻¹ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
    rw [← hBv]
    simpa [hv] using (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v
  have hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
    by_contra h0
    push Not at h0
    have heq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ = 0 := le_antisymm h0 (norm_nonneg _)
    have hzero : Matrix.toEuclideanCLM (𝕜 := ℝ) B = 0 := norm_eq_zero.mp heq
    have h1 := cross2_toEuclideanCLM B (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])
    rw [hzero, zero_apply, hdet, one_mul] at h1
    simp [cross2] at h1
  have hsq : 1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hle hpos.le
    rwa [mul_inv_cancel₀ hpos.ne', ← sq] at this
  nlinarith [hpos]

/-- **Elementary $2 \times 2$ $\mathrm{SL}(2, \mathbb{R})$ Ruelle–Oseledets theorem**:
a unimodular product sequence $T_n = M_{n-1} \cdots M_0$ with uniformly bounded steps and positive
exponential growth rate $L > 0$ admits a unit vector $v \in \mathbb{R}^2$ decaying at rate
$e^{-(L/4) n}$. -/
theorem exists_exp_decaying_vec_sl2 (M : ℕ → Mat2ℝ) (hdet : ∀ k : ℕ, (M k).det = 1)
    {C : ℝ} (hC_pos : 0 < C)
    (hM_le : ∀ k : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M k)‖ ≤ C)
    (T : ℕ → Mat2ℝ) (hT0 : T 0 = 1) (hTsucc : ∀ n : ℕ, T (n + 1) = M n * T n)
    {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto
      (fun n : ℕ ↦ Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n)‖ / (n : ℝ))
      atTop (𝓝 L)) :
    ∃ v : Vec2ℝ, ‖v‖ = 1 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) v‖ ≤
        K * Real.exp (-(L / 4) * (n : ℝ)) := by
  have hTdet : ∀ n : ℕ, (T n).det = 1 := fun n ↦ by
    induction n with
    | zero => rw [hT0, Matrix.det_one]
    | succ k ih => rw [hTsucc k, Matrix.det_mul, hdet k, ih, mul_one]
  let r : ℕ → ℝ := fun n ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n)‖
  have hr_ge1 : ∀ n : ℕ, 1 ≤ r n := fun n ↦ one_le_norm_toEuclideanCLM_sl2 (T n) (hTdet n)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ lt_of_lt_of_le zero_lt_one (hr_ge1 n)
  let v0 : ℕ → Vec2ℝ := fun n ↦ (exists_min_unit_vec_sl2 (T n) (hTdet n)).choose
  have hv0_norm : ∀ n : ℕ, ‖v0 n‖ = 1 := fun n ↦
    (exists_min_unit_vec_sl2 (T n) (hTdet n)).choose_spec.1
  have hv0_min : ∀ n : ℕ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) (v0 n)‖ = (r n)⁻¹ := fun n ↦
    (exists_min_unit_vec_sl2 (T n) (hTdet n)).choose_spec.2
  let v : ℕ → Vec2ℝ := Nat.rec (v0 0) fun n prev ↦
    if 0 ≤ ⟪prev, v0 (n + 1)⟫_ℝ then v0 (n + 1) else -v0 (n + 1)
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    cases n with
    | zero => exact hv0_norm 0
    | succ k =>
      dsimp only [v]
      split_ifs
      · exact hv0_norm (k + 1)
      · rw [norm_neg]; exact hv0_norm (k + 1)
  have hv_min : ∀ n : ℕ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) (v n)‖ = (r n)⁻¹ := fun n ↦ by
    cases n with
    | zero => exact hv0_min 0
    | succ k =>
      dsimp only [v]
      split_ifs
      · exact hv0_min (k + 1)
      · rw [map_neg, norm_neg]; exact hv0_min (k + 1)
  have hv_inn : ∀ n : ℕ, 0 ≤ ⟪v n, v (n + 1)⟫_ℝ := fun n ↦ by
    change 0 ≤ ⟪v n, if 0 ≤ ⟪v n, v0 (n + 1)⟫_ℝ then v0 (n + 1) else -v0 (n + 1)⟫_ℝ
    split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  have hstep : ∀ n : ℕ,
      dist (v n) (v (n + 1)) ≤ Real.sqrt 2 * C * (r n)⁻¹ * (r (n + 1))⁻¹ := by
    intro n
    rw [dist_eq_norm]
    refine (norm_sub_le_sqrt_two_mul_abs_cross2 (hv_norm n) (hv_norm (n + 1)) (hv_inn n)).trans ?_
    have hcross : |cross2 (v n) (v (n + 1))| ≤ C * (r n)⁻¹ * (r (n + 1))⁻¹ := by
      have heq := cross2_toEuclideanCLM (T (n + 1)) (v n) (v (n + 1))
      rw [hTdet (n + 1), one_mul] at heq
      rw [← heq]
      refine (abs_cross2_le_norm_mul _ _).trans ?_
      rw [hv_min (n + 1)]
      have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (T (n + 1)) (v n) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (M n)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) (v n)) := by
        rw [hTsucc n, ← ContinuousLinearMap.comp_apply]
        ext i
        simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
          Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hmul]
      have hle1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M n)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) (v n))‖ ≤ C * (r n)⁻¹ :=
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M n)).le_opNorm _).trans (by
          rw [hv_min n]
          exact mul_le_mul_of_nonneg_right (hM_le n) (inv_nonneg.mpr (hr_pos n).le))
      exact mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (hr_pos (n + 1)).le)
    calc Real.sqrt 2 * |cross2 (v n) (v (n + 1))|
        ≤ Real.sqrt 2 * (C * (r n)⁻¹ * (r (n + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hcross (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * C * (r n)⁻¹ * (r (n + 1))⁻¹ := by ring
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim (L / 8) (by positivity))
  let N1 : ℕ := max N₀ 1
  have hr_bounds : ∀ n : ℕ, N1 ≤ n →
      Real.exp ((7 / 8) * L * (n : ℝ)) ≤ r n ∧
        r n ≤ Real.exp ((9 / 8) * L * (n : ℝ)) := by
    intro n hn
    have hclose := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, abs_lt] at hclose
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    have hlo : (7 / 8) * L * (n : ℝ) ≤ Real.log (r n) := by
      have h1 : (7 / 8) * L ≤ Real.log (r n) / (n : ℝ) := by linarith
      exact (le_div_iff₀ hn_pos).mp h1
    have hhi : Real.log (r n) ≤ (9 / 8) * L * (n : ℝ) := by
      have h1 : Real.log (r n) / (n : ℝ) ≤ (9 / 8) * L := by linarith
      exact (div_le_iff₀ hn_pos).mp h1
    constructor
    · rw [← Real.exp_log (hr_pos n)]
      exact Real.exp_le_exp.mpr hlo
    · rw [← Real.exp_log (hr_pos n)]
      exact Real.exp_le_exp.mpr hhi
  let q : ℝ := Real.exp (-(7 / 4) * L)
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_pow : ∀ m : ℕ, q ^ m = Real.exp (-(7 / 4) * L * (m : ℝ)) := fun m ↦ by
    dsimp only [q]
    rw [← exp_natCast_mul]
    congr 1; ring
  let A : ℝ := Real.sqrt 2 * C * q ^ N1
  have hgeom : ∀ k : ℕ, dist (v (N1 + k)) (v (N1 + (k + 1))) ≤ A * q ^ k := fun k ↦ by
    have h1 := hstep (N1 + k)
    have hlo1 := (hr_bounds (N1 + k) (Nat.le_add_right N1 k)).1
    have hlo2 := (hr_bounds (N1 + k + 1) (by omega)).1
    have hneg_eq :
        -(7 / 8) * L * ((N1 + k : ℕ) : ℝ) = -((7 / 8) * L * ((N1 + k : ℕ) : ℝ)) := by ring
    have hinv1 : (r (N1 + k))⁻¹ ≤ Real.exp (-(7 / 8) * L * ((N1 + k : ℕ) : ℝ)) := by
      rw [hneg_eq, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hlo1
    have hinv2 : (r (N1 + k + 1))⁻¹ ≤ Real.exp (-(7 / 8) * L * ((N1 + k : ℕ) : ℝ)) := by
      have hmono : Real.exp ((7 / 8) * L * ((N1 + k : ℕ) : ℝ)) ≤
          Real.exp ((7 / 8) * L * ((N1 + k + 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast; nlinarith
      rw [hneg_eq, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (hmono.trans hlo2)
    have hprod_inv : (r (N1 + k))⁻¹ * (r (N1 + k + 1))⁻¹ ≤ q ^ N1 * q ^ k := by
      rw [hq_pow N1, hq_pow k, ← Real.exp_add]
      calc (r (N1 + k))⁻¹ * (r (N1 + k + 1))⁻¹
          ≤ Real.exp (-(7 / 8) * L * ((N1 + k : ℕ) : ℝ)) *
              Real.exp (-(7 / 8) * L * ((N1 + k : ℕ) : ℝ)) :=
            mul_le_mul hinv1 hinv2 (inv_nonneg.mpr (hr_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (-(7 / 4) * L * (N1 : ℝ) + -(7 / 4) * L * (k : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
    have h1' : dist (v (N1 + k)) (v (N1 + (k + 1))) ≤
        Real.sqrt 2 * C * ((r (N1 + k))⁻¹ * (r (N1 + k + 1))⁻¹) := by
      simpa [Nat.add_assoc, mul_assoc] using h1
    calc dist (v (N1 + k)) (v (N1 + (k + 1)))
        ≤ Real.sqrt 2 * C * ((r (N1 + k))⁻¹ * (r (N1 + k + 1))⁻¹) := h1'
      _ ≤ Real.sqrt 2 * C * (q ^ N1 * q ^ k) :=
          mul_le_mul_of_nonneg_left hprod_inv (by positivity)
      _ = A * q ^ k := by dsimp only [A]; ring
  have hcauchy : CauchySeq (fun k : ℕ ↦ v (N1 + k)) :=
    cauchySeq_of_le_geometric q A hq_lt1 hgeom
  obtain ⟨v_inf, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_inf_norm : ‖v_inf‖ = 1 :=
    tendsto_nhds_unique (hv_lim.norm) (by simp [hv_norm])
  let K_tail : ℝ := 1 + Real.sqrt 2 * C / (1 - q)
  have hK_tail_pos : 0 < K_tail := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
    dsimp only [K_tail]; positivity
  have htail : ∀ n : ℕ, N1 ≤ n →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) v_inf‖ ≤
        K_tail * Real.exp (-(L / 4) * (n : ℝ)) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hdist : ‖v_inf - v (N1 + k)‖ ≤
        (Real.sqrt 2 * C / (1 - q)) * Real.exp (-(7 / 4) * L * ((N1 + k : ℕ) : ℝ)) := by
      have hd := dist_le_of_le_geometric_of_tendsto q A hq_lt1 hgeom hv_lim k
      rw [dist_comm, dist_eq_norm] at hd
      refine hd.trans_eq ?_
      dsimp only [A]
      rw [hq_pow N1, hq_pow k]
      have hexp : Real.exp (-(7 / 4) * L * (N1 : ℝ)) * Real.exp (-(7 / 4) * L * (k : ℝ)) =
          Real.exp (-(7 / 4) * L * ((N1 + k : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc, hexp]; ring
    have hbd := hr_bounds (N1 + k) (Nat.le_add_right N1 k)
    have htri : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T (N1 + k)) v_inf‖ ≤
        (r (N1 + k))⁻¹ + r (N1 + k) * ‖v_inf - v (N1 + k)‖ := by
      have hsplit : Matrix.toEuclideanCLM (𝕜 := ℝ) (T (N1 + k)) v_inf =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (T (N1 + k)) (v (N1 + k)) +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (T (N1 + k)) (v_inf - v (N1 + k)) := by
        rw [← map_add, add_sub_cancel]
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [hv_min (N1 + k)]
      exact add_le_add_right ((Matrix.toEuclideanCLM (𝕜 := ℝ) (T (N1 + k))).le_opNorm _) _
    have hterm1 : (r (N1 + k))⁻¹ ≤ Real.exp (-(L / 4) * ((N1 + k : ℕ) : ℝ)) := by
      have hneg_eq :
          -(7 / 8) * L * ((N1 + k : ℕ) : ℝ) = -((7 / 8) * L * ((N1 + k : ℕ) : ℝ)) := by ring
      have h1 : (r (N1 + k))⁻¹ ≤ Real.exp (-(7 / 8) * L * ((N1 + k : ℕ) : ℝ)) := by
        rw [hneg_eq, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hbd.1
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
    have hterm2 : r (N1 + k) * ‖v_inf - v (N1 + k)‖ ≤
        (Real.sqrt 2 * C / (1 - q)) * Real.exp (-(L / 4) * ((N1 + k : ℕ) : ℝ)) := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
      calc r (N1 + k) * ‖v_inf - v (N1 + k)‖
          ≤ Real.exp ((9 / 8) * L * ((N1 + k : ℕ) : ℝ)) *
              ((Real.sqrt 2 * C / (1 - q)) * Real.exp (-(7 / 4) * L * ((N1 + k : ℕ) : ℝ))) :=
            mul_le_mul hbd.2 hdist (norm_nonneg _) (Real.exp_pos _).le
        _ = (Real.sqrt 2 * C / (1 - q)) * Real.exp (-(5 / 8) * L * ((N1 + k : ℕ) : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ (Real.sqrt 2 * C / (1 - q)) * Real.exp (-(L / 4) * ((N1 + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T (N1 + k)) v_inf‖
        ≤ (r (N1 + k))⁻¹ + r (N1 + k) * ‖v_inf - v (N1 + k)‖ := htri
      _ ≤ Real.exp (-(L / 4) * ((N1 + k : ℕ) : ℝ)) +
            (Real.sqrt 2 * C / (1 - q)) * Real.exp (-(L / 4) * ((N1 + k : ℕ) : ℝ)) :=
          add_le_add hterm1 hterm2
      _ = K_tail * Real.exp (-(L / 4) * ((N1 + k : ℕ) : ℝ)) := by dsimp only [K_tail]; ring
  let K : ℝ := K_tail + ∑ n ∈ Finset.range N1, r n * Real.exp ((L / 4) * (n : ℝ))
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N1, r n * Real.exp ((L / 4) * (n : ℝ)) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (hr_pos n).le (Real.exp_pos _).le
  refine ⟨v_inf, hv_inf_norm, K, by linarith, fun n ↦ ?_⟩
  by_cases hn : N1 ≤ n
  · exact (htail n hn).trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
      (Real.exp_pos _).le)
  · have hmem : n ∈ Finset.range N1 := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle_sum : r n * Real.exp ((L / 4) * (n : ℝ)) ≤
        ∑ m ∈ Finset.range N1, r m * Real.exp ((L / 4) * (m : ℝ)) :=
      Finset.single_le_sum (f := fun m : ℕ ↦ r m * Real.exp ((L / 4) * (m : ℝ)))
        (fun m _ ↦ mul_nonneg (hr_pos m).le (Real.exp_pos _).le) hmem
    have hle_K : r n * Real.exp ((L / 4) * (n : ℝ)) ≤ K := by dsimp only [K]; linarith
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (T n) v_inf‖
        ≤ r n * ‖v_inf‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (T n)).le_opNorm v_inf
      _ = r n * Real.exp ((L / 4) * (n : ℝ)) * Real.exp (-(L / 4) * (n : ℝ)) := by
          rw [hv_inf_norm, mul_one, mul_assoc, ← Real.exp_add,
            show (L / 4) * (n : ℝ) + -(L / 4) * (n : ℝ) = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ K * Real.exp (-(L / 4) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_K (Real.exp_pos _).le

end ElementarySL2Oseledets

end Dynamics
