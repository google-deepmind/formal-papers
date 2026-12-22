module

public import PaperLib.Analysis.Complex.RationalMinimax.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import PaperLib.Analysis.Complex.ThreeCircles
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt

/-!
# Branch-Point Slowdown and Explicit Padé Square-Root Rational Approximation

This module establishes quantitative lower and upper bounds for type-$(n, n)$ complex rational
minimax approximation in the presence of branch points:

1. **Disk Bernstein–Walsh growth bound** (`Complex.norm_eval_le_supNormOn_closedBall_mul_pow`):
   a polynomial of degree at most `n` grows outside $\overline{B(c, r)}$ by at most
   $(\|z - c\| / r)^n$ times its uniform norm on $\overline{B(c, r)}$.
2. **Hadamard three-circles monodromy lower bound**
   (`Complex.ratBestError_ge_geom_of_branch_chain`,
   `Complex.not_superexp_ratBestError_of_branch_chain`): analytic continuation along a chain of
   overlapping holomorphic branches returning to a point with distinct values forces at least
   geometric rational error $c \cdot R_0^{-n}$ and rules out superexponential decay.
3. **Explicit Heron/Padé square-root approximants** (`Complex.sqrtPadeNum`, `Complex.sqrtPadeDen`,
   `Complex.sub_sqrtPade_eq_of_re_pos`, `Complex.ratBestError_neg_cpow_half_le`): explicit
   type-$(n, n)$ rational approximants to $\sqrt{-z}$ achieving geometric convergence on any compact
   subset of $\{z \in \mathbb{C} \mid -z \in \text{slitPlane}\}$.
4. **Concrete branch-point non-superexponentiality witness**
   (`Complex.not_superexp_ratBestError_sqrt_three_halves_sub`): an explicit disk chain encircling
   $z = 3/2$ shows that $E_{n,n}(z \mapsto (3/2 - z)^{1/2}, \overline{B(0, 1)})$ cannot decay
   superexponentially.

## Main declarations

* `Complex.norm_eval_le_supNormOn_closedBall_mul_pow`: disk Bernstein–Walsh inequality for
  complex polynomials.
* `Complex.ratBestError_ge_geom_of_branch_chain`,
  `Complex.not_superexp_ratBestError_of_branch_chain`: geometric lower bound and failure of
  superexponential rational convergence across a branch-point monodromy chain.
* `Complex.sqrtPadeNum`, `Complex.sqrtPadeDen`, `Complex.sqrtPadeNum_def`,
  `Complex.sqrtPadeDen_def`, `Complex.natDegree_sqrtPadeNum_le`,
  `Complex.natDegree_sqrtPadeDen_le`, `Complex.eval_zero_sqrtPadeNum`,
  `Complex.eval_zero_sqrtPadeDen`, `Complex.sqrtPadeDen_ne_zero`,
  `Complex.two_mul_eval_sqrtPadeNum_sq`, `Complex.two_mul_eval_sqrtPadeDen_sq`,
  `Complex.eval_sqrtPadeDen_sq_ne_zero_of_re_pos`, `Complex.sub_sqrtPade_eq_of_re_pos`,
  `Complex.ratBestError_neg_cpow_half_le`: explicit Heron/Padé rational approximants to the
  principal square root.
* `Complex.not_superexp_ratBestError_sqrt_three_halves_sub`: concrete branch-point witness for
  $z \mapsto (3/2 - z)^{1/2}$ on $\overline{B(0, 1)}$.
-/

@[expose] public section

open Metric Polynomial Set

namespace Complex

/-! ### 1. Disk Bernstein–Walsh Lemma -/

section BernsteinWalsh

private lemma eval_rev_shifted_eq {Q : ℂ[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (r ζ : ℂ)
    (hζ : ζ ≠ 0) :
    (∑ j ∈ Finset.range (n + 1), C (Q.coeff j * r ^ j) * X ^ (n - j)).eval ζ =
      ζ ^ n * Q.eval (r / ζ) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [Q.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hQ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : ζ ^ n = ζ ^ (n - j) * ζ ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [div_pow, hpow]
  have hζj : ζ ^ j ≠ 0 := pow_ne_zero j hζ
  field_simp [hζj]

/-- **Disk Bernstein–Walsh lemma**: if `P : ℂ[X]` has degree at most `n` and `0 < r ≤ ‖z - c‖`,
then `‖P.eval z‖ ≤ supNormOn (closedBall c r) (fun w ↦ P.eval w) * (‖z - c‖ / r) ^ n`. -/
theorem norm_eval_le_supNormOn_closedBall_mul_pow (P : ℂ[X]) {n : ℕ} (hP : P.natDegree ≤ n)
    (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z - c‖) :
    ‖P.eval z‖ ≤ supNormOn (closedBall c r) (fun w ↦ P.eval w) * (‖z - c‖ / r) ^ n := by
  let Q : ℂ[X] := P.comp (C c + X)
  have hQ_deg : Q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    have hdeg1 : (C c + X).natDegree = 1 := by
      rw [add_comm]
      exact natDegree_X_add_C c
    rw [hdeg1, mul_one]
    exact hP
  let Q_rev : ℂ[X] := ∑ j ∈ Finset.range (n + 1), C (Q.coeff j * (r : ℂ) ^ j) * X ^ (n - j)
  let M : ℝ := supNormOn (closedBall c r) (fun w ↦ P.eval w)
  have hzc_pos : 0 < ‖z - c‖ := hr.trans_le hz
  have hzc_ne : z - c ≠ 0 := norm_pos_iff.mp hzc_pos
  have hfrontier : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖Q_rev.eval ζ‖ ≤ M := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (hζ.symm ▸ one_pos)
    have hval : Q_rev.eval ζ = ζ ^ n * P.eval (c + (r : ℂ) / ζ) := by
      rw [eval_rev_shifted_eq hQ_deg (r : ℂ) ζ hζ_ne]
      congr 1
      simp [Q, eval_comp]
    have hmem : c + (r : ℂ) / ζ ∈ closedBall c r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_div, hζ, div_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    rw [hval, norm_mul, norm_pow, hζ, one_pow, one_mul]
    exact norm_le_supNormOn (isCompact_closedBall c r) P.differentiable.continuous.continuousOn hmem
  let ζ₀ : ℂ := (r : ℂ) / (z - c)
  have hζ₀_ne : ζ₀ ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hr.ne') hzc_ne
  have hζ₀_norm : ‖ζ₀‖ = r / ‖z - c‖ := by
    simp [ζ₀, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hζ₀_cl : ζ₀ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hζ₀_norm]
    exact (div_le_one hzc_pos).mpr hz
  have hhd : DiffContOnCl ℂ (fun w ↦ Q_rev.eval w) (ball (0 : ℂ) 1) :=
    Q_rev.differentiable.diffContOnCl
  have hmax : ‖Q_rev.eval ζ₀‖ ≤ M :=
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hhd hfrontier hζ₀_cl
  have hval₀ : Q_rev.eval ζ₀ = ζ₀ ^ n * P.eval z := by
    rw [eval_rev_shifted_eq hQ_deg (r : ℂ) ζ₀ hζ₀_ne]
    have harg : c + (r : ℂ) / ζ₀ = z := by
      dsimp [ζ₀]
      field_simp [ofReal_ne_zero.mpr hr.ne', hzc_ne]
      ring
    simp [Q, eval_comp, harg]
  rw [hval₀, norm_mul, norm_pow, hζ₀_norm] at hmax
  have hpow_pos : 0 < (r / ‖z - c‖) ^ n := pow_pos (div_pos hr hzc_pos) n
  have hinv_pow : ((r / ‖z - c‖) ^ n)⁻¹ = (‖z - c‖ / r) ^ n := by
    rw [← inv_pow, inv_div]
  calc
    ‖P.eval z‖ = (r / ‖z - c‖) ^ n * ‖P.eval z‖ * ((r / ‖z - c‖) ^ n)⁻¹ := by
      rw [mul_assoc, mul_left_comm, mul_inv_cancel₀ hpow_pos.ne', mul_one]
    _ ≤ M * ((r / ‖z - c‖) ^ n)⁻¹ := mul_le_mul_of_nonneg_right hmax (inv_nonneg.mpr hpow_pos.le)
    _ = M * (‖z - c‖ / r) ^ n := by rw [hinv_pow]

private lemma norm_eval_le_supNormOn_closedBall_mul_pow_of_le (P : ℂ[X]) {n : ℕ}
    (hP : P.natDegree ≤ n) (c : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    {z : ℂ} (hz : ‖z - c‖ ≤ R * r) :
    ‖P.eval z‖ ≤ supNormOn (closedBall c r) (fun w ↦ P.eval w) * R ^ n := by
  rcases le_or_gt r ‖z - c‖ with hge | hlt
  · have hbw := norm_eval_le_supNormOn_closedBall_mul_pow P hP c hr hge
    have hdiv : ‖z - c‖ / r ≤ R := (div_le_iff₀ hr).mpr hz
    have hpow : (‖z - c‖ / r) ^ n ≤ R ^ n :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hdiv n
    exact hbw.trans (mul_le_mul_of_nonneg_left hpow (supNormOn_nonneg _ _))
  · have hmem : z ∈ closedBall c r := by rw [mem_closedBall_iff_norm]; exact hlt.le
    have h1 : ‖P.eval z‖ ≤ supNormOn (closedBall c r) (fun w ↦ P.eval w) :=
      norm_le_supNormOn (isCompact_closedBall c r) P.differentiable.continuous.continuousOn hmem
    have hpow1 : 1 ≤ R ^ n := one_le_pow₀ hR
    calc
      ‖P.eval z‖ ≤ supNormOn (closedBall c r) (fun w ↦ P.eval w) * 1 := by simpa using h1
      _ ≤ supNormOn (closedBall c r) (fun w ↦ P.eval w) * R ^ n :=
        mul_le_mul_of_nonneg_left hpow1 (supNormOn_nonneg _ _)

end BernsteinWalsh

/-! ### 2. Hadamard Three-Circles Monodromy Lower Bound -/

section BranchChain

private noncomputable def chainAlpha {m : ℕ} (θ : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k + 1), if hj : j ≤ m then 1 - θ ⟨j, Nat.lt_succ_of_le hj⟩ else 1

private lemma chainAlpha_zero {m : ℕ} (θ : Fin (m + 1) → ℝ) :
    chainAlpha θ 0 = 1 - θ 0 := by
  simp [chainAlpha]

private lemma chainAlpha_succ {m : ℕ} (θ : Fin (m + 1) → ℝ) {k : ℕ} (hk : k + 1 ≤ m) :
    chainAlpha θ (k + 1) = chainAlpha θ k * (1 - θ ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
  simp [chainAlpha, Finset.prod_range_succ, hk]

private lemma chainAlpha_pos {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : ∀ j, θ j ∈ Ioo 0 1)
    (k : ℕ) : 0 < chainAlpha θ k := by
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs with hj
  · exact sub_pos.mpr (hθ _).2
  · exact one_pos

private lemma chainAlpha_anti {m : ℕ} {θ : Fin (m + 1) → ℝ} (hθ : ∀ j, θ j ∈ Ioo 0 1)
    {j k : ℕ} (hjk : j ≤ k) : chainAlpha θ k ≤ chainAlpha θ j := by
  induction k with
  | zero =>
    rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_nonneg : 0 ≤ chainAlpha θ k := (chainAlpha_pos hθ k).le
      have hfac_le : (if hk : k + 1 ≤ m then 1 - θ ⟨k + 1, Nat.lt_succ_of_le hk⟩ else 1) ≤ 1 := by
        split_ifs with hk
        · linarith [(hθ ⟨k + 1, Nat.lt_succ_of_le hk⟩).1]
        · exact le_rfl
      calc
        chainAlpha θ (k + 1)
            = chainAlpha θ k *
                (if hk : k + 1 ≤ m then 1 - θ ⟨k + 1, Nat.lt_succ_of_le hk⟩ else 1) := by
          simp only [chainAlpha, Finset.prod_range_succ]
        _ ≤ chainAlpha θ k * 1 := mul_le_mul_of_nonneg_left hfac_le hk_nonneg
        _ = chainAlpha θ k := mul_one _
        _ ≤ chainAlpha θ j := ih hle

private lemma threeCircles_chain_step {g : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ A_0 R_n ε a : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hg_cont : ContinuousOn g (closedAnnulusAt c r₁ r₃))
    (hg_diff : DifferentiableOn ℂ g (openAnnulusAt c r₁ r₃))
    (hA : 0 < A_0) (hR : 0 < R_n) (hε : 0 ≤ ε)
    (h1 : circleMaxNorm g c r₁ ≤ A_0 * R_n * ε ^ a)
    (h3 : circleMaxNorm g c r₃ ≤ A_0 * R_n) :
    circleMaxNorm g c r₂ ≤ A_0 * R_n * ε ^ (a * (1 - annulusExponent r₁ r₃ r₂)) := by
  let θ : ℝ := annulusExponent r₁ r₃ r₂
  have hθ : θ ∈ Ioo 0 1 := annulusExponent_mem_Ioo hr₁ ⟨hr₁₂, hr₂₃⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hr₁₃ : r₁ < r₃ := hr₁₂.trans hr₂₃
  have htc := circleMaxNorm_le_rpow_annulusExponent hr₁ hr₁₃ hg_cont hg_diff ⟨hr₁₂.le, hr₂₃.le⟩
  have hr₁_cont : ContinuousOn g (sphere c r₁) :=
    hg_cont.mono (sphere_subset_closedAnnulusAt ⟨le_rfl, hr₁₃.le⟩)
  have hr₃_cont : ContinuousOn g (sphere c r₃) :=
    hg_cont.mono (sphere_subset_closedAnnulusAt ⟨hr₁₃.le, le_rfl⟩)
  have hM₁_nn : 0 ≤ circleMaxNorm g c r₁ := circleMaxNorm_nonneg hr₁.le hr₁_cont
  have hM₃_nn : 0 ≤ circleMaxNorm g c r₃ := circleMaxNorm_nonneg (hr₁.trans hr₁₃).le hr₃_cont
  have hpow1 : circleMaxNorm g c r₁ ^ (1 - θ) ≤ (A_0 * R_n * ε ^ a) ^ (1 - θ) :=
    Real.rpow_le_rpow hM₁_nn h1 h1θ_pos.le
  have hpow3 : circleMaxNorm g c r₃ ^ θ ≤ (A_0 * R_n) ^ θ :=
    Real.rpow_le_rpow hM₃_nn h3 hθ.1.le
  have hAR_pos : 0 < A_0 * R_n := mul_pos hA hR
  have hsplit : (A_0 * R_n * ε ^ a) ^ (1 - θ) = (A_0 * R_n) ^ (1 - θ) * (ε ^ a) ^ (1 - θ) :=
    Real.mul_rpow hAR_pos.le (Real.rpow_nonneg hε a)
  have hexp : (ε ^ a) ^ (1 - θ) = ε ^ (a * (1 - θ)) := (Real.rpow_mul hε a (1 - θ)).symm
  have hcomb : (A_0 * R_n) ^ (1 - θ) * (A_0 * R_n) ^ θ = A_0 * R_n := by
    rw [← Real.rpow_add hAR_pos, sub_add_cancel, Real.rpow_one]
  calc
    circleMaxNorm g c r₂ ≤ circleMaxNorm g c r₁ ^ (1 - θ) * circleMaxNorm g c r₃ ^ θ := htc
    _ ≤ (A_0 * R_n * ε ^ a) ^ (1 - θ) * (A_0 * R_n) ^ θ :=
      mul_le_mul hpow1 hpow3 (Real.rpow_nonneg hM₃_nn _) (Real.rpow_nonneg (by positivity) _)
    _ = ((A_0 * R_n) ^ (1 - θ) * (A_0 * R_n) ^ θ) * ε ^ (a * (1 - θ)) := by
      rw [hsplit, hexp]; ring
    _ = A_0 * R_n * ε ^ (a * (1 - θ)) := by rw [hcomb]

private lemma branchChain_diff_lb {m : ℕ} (w : Fin (m + 1) → ℂ) (r_mid R_disk : Fin (m + 1) → ℝ)
    (f_br : Fin (m + 1) → ℂ → ℂ) (hr : ∀ k, r_mid k < R_disk k)
    (hdiff : ∀ k, DifferentiableOn ℂ (f_br k) (ball (w k) (R_disk k)))
    {z_star : ℂ} {δ_star : ℝ} (hδ_star : 0 < δ_star)
    (hz_star_sub :
      closedBall z_star δ_star ⊆ ball (w 0) (r_mid 0) ∩ ball (w (Fin.last m)) (r_mid (Fin.last m)))
    (hz_star_ne : f_br 0 z_star ≠ f_br (Fin.last m) z_star) :
    ∃ δ_star' > (0 : ℝ), closedBall z_star δ_star' ⊆ closedBall z_star δ_star ∧
      ∀ z ∈ closedBall z_star δ_star',
        ‖f_br 0 z_star - f_br (Fin.last m) z_star‖ / 2 ≤ ‖f_br 0 z - f_br (Fin.last m) z‖ := by
  have hz_mem := hz_star_sub (mem_closedBall_self hδ_star.le)
  have hc0 : ContinuousAt (f_br 0) z_star :=
    (hdiff 0).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (ball_subset_ball (hr 0).le hz_mem.1))
  have hcm : ContinuousAt (f_br (Fin.last m)) z_star :=
    (hdiff (Fin.last m)).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (ball_subset_ball (hr (Fin.last m)).le hz_mem.2))
  let d_diff : ℝ := ‖f_br 0 z_star - f_br (Fin.last m) z_star‖
  have hd_diff_pos : 0 < d_diff := norm_pos_iff.mpr (sub_ne_zero.mpr hz_star_ne)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (hc0.sub hcm) (d_diff / 2) (half_pos hd_diff_pos)
  refine ⟨min δ_star (η / 2), lt_min hδ_star (half_pos hη_pos),
    closedBall_subset_closedBall (min_le_left _ _), fun z hz ↦ ?_⟩
  have hz_lt : dist z z_star < η := by
    have h1 : dist z z_star ≤ min δ_star (η / 2) := mem_closedBall.mp hz
    have h2 : min δ_star (η / 2) ≤ η / 2 := min_le_right _ _
    linarith
  have hdist : dist (f_br 0 z - f_br (Fin.last m) z)
      (f_br 0 z_star - f_br (Fin.last m) z_star) < d_diff / 2 := hη hz_lt
  rw [dist_eq_norm] at hdist
  have htri : d_diff ≤ ‖(f_br 0 z - f_br (Fin.last m) z) -
      (f_br 0 z_star - f_br (Fin.last m) z_star)‖ + ‖f_br 0 z - f_br (Fin.last m) z‖ := by
    let u := f_br 0 z_star - f_br (Fin.last m) z_star
    let v := f_br 0 z - f_br (Fin.last m) z
    calc
      d_diff = ‖(u - v) + v‖ := by dsimp [d_diff, u, v]; ring_nf
      _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
      _ = ‖v - u‖ + ‖v‖ := by rw [norm_sub_rev]
  linarith

private lemma branchChain_propagate {m : ℕ} (w : Fin (m + 1) → ℂ)
    (δ r_mid R_disk R_out : Fin (m + 1) → ℝ) (f_br : Fin (m + 1) → ℂ → ℂ)
    (hr : ∀ k, 0 < δ k ∧ δ k < r_mid k ∧ r_mid k < R_out k ∧ R_out k < R_disk k)
    (hdiff : ∀ k, DifferentiableOn ℂ (f_br k) (ball (w k) (R_disk k)))
    (hstep_sub :
      ∀ k : Fin m, closedBall (w k.succ) (δ k.succ) ⊆ ball (w k.castSucc) (r_mid k.castSucc))
    (hstep_eq :
      ∀ k : Fin m, EqOn (f_br k.succ) (f_br k.castSucc) (closedBall (w k.succ) (δ k.succ)))
    {q₁ p₁ : ℂ[X]} {A_0 R_n ε : ℝ} (hA_ge : 1 ≤ A_0) (hR_ge : 1 ≤ R_n) (hε_nn : 0 ≤ ε)
    (hg0_D0 : ∀ z ∈ closedBall (w 0) (δ 0), ‖f_br 0 z * q₁.eval z - p₁.eval z‖ ≤ ε)
    (hg_out : ∀ k, ∀ z ∈ closedBall (w k) (R_out k),
      ‖f_br k z * q₁.eval z - p₁.eval z‖ ≤ A_0 * R_n) :
    let θ : Fin (m + 1) → ℝ := fun k ↦ annulusExponent (δ k) (R_out k) (r_mid k)
    ∀ k : ℕ, (hk : k ≤ m) →
      circleMaxNorm (fun z ↦ f_br ⟨k, Nat.lt_succ_of_le hk⟩ z * q₁.eval z - p₁.eval z)
        (w ⟨k, Nat.lt_succ_of_le hk⟩) (r_mid ⟨k, Nat.lt_succ_of_le hk⟩) ≤
        A_0 * R_n * ε ^ (chainAlpha θ k) := by
  intro θ k hk
  let g : Fin (m + 1) → ℂ → ℂ := fun j z ↦ f_br j z * q₁.eval z - p₁.eval z
  have hg_diff : ∀ j, DifferentiableOn ℂ (g j) (ball (w j) (R_disk j)) := fun j ↦
    ((hdiff j).mul q₁.differentiable.differentiableOn).sub p₁.differentiable.differentiableOn
  have hA_pos : 0 < A_0 := lt_of_lt_of_le one_pos hA_ge
  have hR_pos : 0 < R_n := lt_of_lt_of_le one_pos hR_ge
  have hcont_ann : ∀ j, ContinuousOn (g j) (closedAnnulusAt (w j) (δ j) (R_out j)) := fun j ↦
    (hg_diff j).continuousOn.mono fun z hz ↦
      closedBall_subset_ball (hr j).2.2.2
        (mem_closedBall_iff_norm.mpr (mem_closedAnnulusAt.mp hz).2)
  have hdiff_ann : ∀ j, DifferentiableOn ℂ (g j) (openAnnulusAt (w j) (δ j) (R_out j)) := fun j ↦
    (hg_diff j).mono fun z hz ↦
      ball_subset_ball (hr j).2.2.2.le (mem_ball_iff_norm.mpr (mem_openAnnulusAt.mp hz).2)
  have houter : ∀ j, circleMaxNorm (g j) (w j) (R_out j) ≤ A_0 * R_n := fun j ↦
    (circleMaxNorm_le_iff ((hr j).1.trans ((hr j).2.1.trans (hr j).2.2.1)).le
      ((hcont_ann j).mono (sphere_subset_closedAnnulusAt
        ⟨((hr j).2.1.trans (hr j).2.2.1).le, le_rfl⟩))).mpr
      fun z hz ↦ hg_out j z (sphere_subset_closedBall hz)
  induction k with
  | zero =>
    let k₀ : Fin (m + 1) := ⟨0, Nat.lt_succ_of_le hk⟩
    have hinner0 : circleMaxNorm (g k₀) (w k₀) (δ k₀) ≤ A_0 * R_n * ε ^ (1 : ℝ) := by
      refine (circleMaxNorm_le_iff (hr k₀).1.le
        ((hcont_ann k₀).mono (sphere_subset_closedAnnulusAt
          ⟨le_rfl, ((hr k₀).2.1.trans (hr k₀).2.2.1).le⟩))).mpr fun z hz ↦ ?_
      have hle_ε : ‖g k₀ z‖ ≤ ε := hg0_D0 z (sphere_subset_closedBall hz)
      have hAR_ge : 1 ≤ A_0 * R_n := one_le_mul_of_one_le_of_one_le hA_ge hR_ge
      calc
        ‖g k₀ z‖ ≤ 1 * ε := by simpa using hle_ε
        _ ≤ (A_0 * R_n) * ε := mul_le_mul_of_nonneg_right hAR_ge hε_nn
        _ = A_0 * R_n * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
    have hstep0 := threeCircles_chain_step (hr k₀).1 (hr k₀).2.1 (hr k₀).2.2.1
      (hcont_ann k₀) (hdiff_ann k₀) hA_pos hR_pos hε_nn hinner0 (houter k₀)
    simpa [chainAlpha_zero, θ, k₀] using hstep0
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    let k_prev : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    let k_fin : Fin m := ⟨k, hk⟩
    let k_cur : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hinner : circleMaxNorm (g k_cur) (w k_cur) (δ k_cur) ≤
        A_0 * R_n * ε ^ (chainAlpha θ k) := by
      refine (circleMaxNorm_le_iff (hr k_cur).1.le
        ((hcont_ann k_cur).mono (sphere_subset_closedAnnulusAt
          ⟨le_rfl, ((hr k_cur).2.1.trans (hr k_cur).2.2.1).le⟩))).mpr fun z hz ↦ ?_
      have hz_cb : z ∈ closedBall (w k_fin.succ) (δ k_fin.succ) := sphere_subset_closedBall hz
      have heq_g : g k_cur z = g k_prev z := by
        change f_br k_fin.succ z * q₁.eval z - p₁.eval z =
          f_br k_fin.castSucc z * q₁.eval z - p₁.eval z
        rw [hstep_eq k_fin hz_cb]
      have hz_mid : z ∈ closedBall (w k_prev) (r_mid k_prev) :=
        ball_subset_closedBall (hstep_sub k_fin hz_cb)
      have hpc : ContinuousOn (g k_prev) (closedBall (w k_prev) (r_mid k_prev)) :=
        (hg_diff k_prev).continuousOn.mono
          (closedBall_subset_ball ((hr k_prev).2.2.1.trans (hr k_prev).2.2.2))
      have hpd : DifferentiableOn ℂ (g k_prev) (ball (w k_prev) (r_mid k_prev)) :=
        (hg_diff k_prev).mono (ball_subset_ball ((hr k_prev).2.2.1.trans (hr k_prev).2.2.2).le)
      rw [heq_g]
      exact (norm_le_circleMaxNorm_of_mem_closedBall hpc hpd hz_mid).trans (ih hk_le)
    have hstep := threeCircles_chain_step (hr k_cur).1 (hr k_cur).2.1 (hr k_cur).2.2.1
      (hcont_ann k_cur) (hdiff_ann k_cur) hA_pos hR_pos hε_nn hinner (houter k_cur)
    simpa [chainAlpha_succ θ hk, θ, k_cur] using hstep

private lemma branchChain_solve_eps {B_1 R_tot Θ_all ε : ℝ} {n : ℕ}
    (hB_1_pos : 0 < B_1) (hR_tot_gt : 1 < R_tot) (hΘ_pos : 0 < Θ_all) (hε_nn : 0 ≤ ε)
    (hq₁_back : (1 : ℝ) ≤ B_1 * R_tot ^ n * ε ^ Θ_all) :
    (B_1⁻¹) ^ Θ_all⁻¹ * (R_tot ^ Θ_all⁻¹) ^ (-(n : ℤ)) ≤ ε := by
  have hε_pos : 0 < ε := by
    rcases eq_or_lt_of_le hε_nn with hε0 | hpos
    · rw [← hε0, Real.zero_rpow hΘ_pos.ne', mul_zero] at hq₁_back
      linarith
    · exact hpos
  have hR_pos : 0 < R_tot := zero_lt_one.trans hR_tot_gt
  have hpow_le : B_1⁻¹ * R_tot ^ (-(n : ℤ)) ≤ ε ^ Θ_all := by
    have h1 : B_1⁻¹ * R_tot ^ (-(n : ℤ)) * (B_1 * R_tot ^ n) = 1 := by
      rw [zpow_neg, zpow_natCast]
      field_simp [hB_1_pos.ne', hR_pos.ne']
    calc
      B_1⁻¹ * R_tot ^ (-(n : ℤ)) = (B_1⁻¹ * R_tot ^ (-(n : ℤ))) * 1 := (mul_one _).symm
      _ ≤ (B_1⁻¹ * R_tot ^ (-(n : ℤ))) * (B_1 * R_tot ^ n * ε ^ Θ_all) :=
        mul_le_mul_of_nonneg_left hq₁_back
          (mul_nonneg (inv_nonneg.mpr hB_1_pos.le) (zpow_nonneg hR_pos.le _))
      _ = (B_1⁻¹ * R_tot ^ (-(n : ℤ)) * (B_1 * R_tot ^ n)) * ε ^ Θ_all := by ring
      _ = ε ^ Θ_all := by rw [h1, one_mul]
  have hinv_le : (B_1⁻¹ * R_tot ^ (-(n : ℤ))) ^ Θ_all⁻¹ ≤ ε := by
    calc
      (B_1⁻¹ * R_tot ^ (-(n : ℤ))) ^ Θ_all⁻¹ ≤ (ε ^ Θ_all) ^ Θ_all⁻¹ :=
        Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr hB_1_pos.le) (zpow_nonneg hR_pos.le _))
          hpow_le (inv_pos.mpr hΘ_pos).le
      _ = ε := by rw [← Real.rpow_mul hε_nn, mul_inv_cancel₀ hΘ_pos.ne', Real.rpow_one]
  refine le_trans ?_ hinv_le
  rw [Real.mul_rpow (inv_nonneg.mpr hB_1_pos.le) (zpow_nonneg hR_pos.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (inv_nonneg.mpr hB_1_pos.le) _)
  rw [← Real.rpow_intCast R_tot (-(n : ℤ)), ← Real.rpow_intCast (R_tot ^ Θ_all⁻¹) (-(n : ℤ)),
    ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le, mul_comm]

private lemma branchChain_normalize {w0 : ℂ} {δ0 R0 : ℝ} {f0 : ℂ → ℂ}
    (hδ0 : 0 < δ0) (hδR0 : δ0 < R0) (hdiff0 : DifferentiableOn ℂ f0 (ball w0 R0))
    {K : Set ℂ} (hK : IsCompact K) (hD0K : closedBall w0 δ0 ⊆ K)
    {f : ℂ → ℂ} (hfK_eq : EqOn f f0 K) (hfK_bdd : BddAbove ((fun z ↦ ‖f z‖) '' K))
    {n : ℕ} (p q : ℂ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hqK : ∀ z ∈ K, q.eval z ≠ 0)
    (hε_lt : supNormOn K (fun z ↦ f z - p.eval z / q.eval z) < 1) :
    ∃ (z_q : ℂ) (p₁ q₁ : ℂ[X]),
      z_q ∈ closedBall w0 δ0 ∧ p₁.natDegree ≤ n ∧ q₁.natDegree ≤ n ∧
      (∀ z ∈ closedBall w0 δ0, ‖q₁.eval z‖ ≤ 1) ∧ ‖q₁.eval z_q‖ = 1 ∧
      (∀ z ∈ closedBall w0 δ0,
        ‖f0 z * q₁.eval z - p₁.eval z‖ ≤ supNormOn K (fun z ↦ f z - p.eval z / q.eval z)) ∧
      supNormOn (closedBall w0 δ0) (fun z ↦ p₁.eval z) ≤
        supNormOn (closedBall w0 δ0) f0 + 1 := by
  let D₀ : Set ℂ := closedBall w0 δ0
  let ε : ℝ := supNormOn K (fun z ↦ f z - p.eval z / q.eval z)
  have hε_nn : 0 ≤ ε := supNormOn_nonneg K _
  have hD₀_compact : IsCompact D₀ := isCompact_closedBall w0 δ0
  have hD₀_cont : ContinuousOn f0 D₀ := hdiff0.continuousOn.mono (closedBall_subset_ball hδR0)
  obtain ⟨z_q, hz_q_mem, hz_q_max⟩ := hD₀_compact.exists_isMaxOn
    (nonempty_closedBall.mpr hδ0.le) q.differentiable.continuous.continuousOn.norm
  let M_q : ℝ := ‖q.eval z_q‖
  have hM_q_pos : 0 < M_q := (norm_pos_iff.mpr
    (hqK w0 (hD0K (mem_closedBall_self hδ0.le)))).trans_le (hz_q_max (mem_closedBall_self hδ0.le))
  let p₁ : ℂ[X] := C (M_q⁻¹ : ℂ) * p
  let q₁ : ℂ[X] := C (M_q⁻¹ : ℂ) * q
  have hq₁_le : ∀ z ∈ D₀, ‖q₁.eval z‖ ≤ 1 := fun z hz ↦ by
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_q_pos.le]
    exact (mul_le_mul_of_nonneg_left (hz_q_max hz) (inv_pos.mpr hM_q_pos).le).trans_eq
      (inv_mul_cancel₀ hM_q_pos.ne')
  have hq₁_eq : ‖q₁.eval z_q‖ = 1 := by
    rw [eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_q_pos.le]
    exact inv_mul_cancel₀ hM_q_pos.ne'
  have hdiff_bdd : BddAbove ((fun z ↦ ‖f z - p.eval z / q.eval z‖) '' K) := by
    have hrat_cont : ContinuousOn (fun z ↦ p.eval z / q.eval z) K :=
      p.differentiable.continuous.continuousOn.div q.differentiable.continuous.continuousOn hqK
    obtain ⟨M_fK, hM_fK⟩ := hfK_bdd
    obtain ⟨M_rK, hM_rK⟩ := (hK.image_of_continuousOn hrat_cont.norm).bddAbove
    refine ⟨M_fK + M_rK, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hM_fK ⟨z, hz, rfl⟩) (hM_rK ⟨z, hz, rfl⟩))
  have hg0_D0 : ∀ z ∈ D₀, ‖f0 z * q₁.eval z - p₁.eval z‖ ≤ ε := fun z hz ↦ by
    have hzK : z ∈ K := hD0K hz
    have hM_inv : (M_q : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hM_q_pos.ne')
    have hq₁z : q₁.eval z = (M_q : ℂ)⁻¹ * q.eval z := by simp [q₁]
    have hp₁z : p₁.eval z = (M_q : ℂ)⁻¹ * p.eval z := by simp [p₁]
    have hq₁_ne : q₁.eval z ≠ 0 := by rw [hq₁z]; exact mul_ne_zero hM_inv (hqK z hzK)
    have heq : f0 z * q₁.eval z - p₁.eval z = (f z - p.eval z / q.eval z) * q₁.eval z := by
      rw [hfK_eq hzK, ← (by rw [hp₁z, hq₁z, mul_div_mul_left _ _ hM_inv] :
        p₁.eval z / q₁.eval z = p.eval z / q.eval z)]
      field_simp [hq₁_ne]
    rw [heq, norm_mul]
    exact (mul_le_mul (norm_le_supNormOn_of_bddAbove hdiff_bdd hzK) (hq₁_le z hz)
      (norm_nonneg _) hε_nn).trans_eq (mul_one ε)
  have hp₁_sup : supNormOn D₀ (fun z ↦ p₁.eval z) ≤ supNormOn D₀ f0 + 1 := by
    refine supNormOn_le (fun z hz ↦ ?_) (by linarith [supNormOn_nonneg D₀ f0])
    have h1 : ‖f0 z * q₁.eval z‖ ≤ supNormOn D₀ f0 := by
      rw [norm_mul]
      exact (mul_le_mul (norm_le_supNormOn hD₀_compact hD₀_cont hz) (hq₁_le z hz)
        (norm_nonneg _) (supNormOn_nonneg _ _)).trans_eq (mul_one _)
    have h2 := (hg0_D0 z hz).trans hε_lt.le
    have htri : ‖p₁.eval z‖ ≤ ‖f0 z * q₁.eval z‖ + ‖f0 z * q₁.eval z - p₁.eval z‖ := by
      simpa using norm_sub_le (f0 z * q₁.eval z) (f0 z * q₁.eval z - p₁.eval z)
    linarith
  exact ⟨z_q, p₁, q₁, hz_q_mem, (natDegree_C_mul_le _ _).trans hp,
    (natDegree_C_mul_le _ _).trans hq, hq₁_le, hq₁_eq, hg0_D0, hp₁_sup⟩

private lemma branchChain_back_bound {m : ℕ} (w : Fin (m + 1) → ℂ)
    (δ r_mid R_disk R_out : Fin (m + 1) → ℝ) (f_br : Fin (m + 1) → ℂ → ℂ)
    (hr' : ∀ k, 0 < δ k ∧ δ k < r_mid k ∧ r_mid k < R_out k ∧ R_out k < R_disk k)
    (hdiff : ∀ k, DifferentiableOn ℂ (f_br k) (ball (w k) (R_disk k)))
    (hstep_sub :
      ∀ k : Fin m, closedBall (w k.succ) (δ k.succ) ⊆ ball (w k.castSucc) (r_mid k.castSucc))
    (hstep_eq :
      ∀ k : Fin m, EqOn (f_br k.succ) (f_br k.castSucc) (closedBall (w k.succ) (δ k.succ)))
    {z_star : ℂ} {δ_star' r_back R_back_rad R_chain R_back ε : ℝ} {n : ℕ}
    (hδ_star'_pos : 0 < δ_star') (hr_back_gt : δ_star' < r_back)
    (hR_back_rad_gt : r_back < R_back_rad) (hR_chain_gt : 1 < R_chain) (hR_back_gt : 1 < R_back)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < 1)
    (hz_sub :
      closedBall z_star δ_star' ⊆ ball (w 0) (r_mid 0) ∩ ball (w (Fin.last m)) (r_mid (Fin.last m)))
    (hD0_sub : closedBall (w 0) (δ 0) ⊆ closedBall z_star r_back)
    (hchain_dist : ∀ k, ∀ z ∈ closedBall (w k) (R_out k), ‖z - w 0‖ ≤ R_chain * δ 0)
    (hback_dist : ∀ z ∈ sphere z_star R_back_rad, ‖z - w 0‖ ≤ R_back * δ 0)
    (hdiff_lb : ∀ z ∈ closedBall z_star δ_star',
      ‖f_br 0 z_star - f_br (Fin.last m) z_star‖ / 2 ≤ ‖f_br 0 z - f_br (Fin.last m) z‖)
    (hz_star_ne : f_br 0 z_star ≠ f_br (Fin.last m) z_star)
    {z_q : ℂ} {p₁ q₁ : ℂ[X]} (hz_q : z_q ∈ closedBall (w 0) (δ 0))
    (hp₁ : p₁.natDegree ≤ n) (hq₁ : q₁.natDegree ≤ n)
    (hq₁_le : ∀ z ∈ closedBall (w 0) (δ 0), ‖q₁.eval z‖ ≤ 1) (hq₁_eq : ‖q₁.eval z_q‖ = 1)
    (hg0_D0 : ∀ z ∈ closedBall (w 0) (δ 0), ‖f_br 0 z * q₁.eval z - p₁.eval z‖ ≤ ε)
    (hp₁_sup : supNormOn (closedBall (w 0) (δ 0)) (fun z ↦ p₁.eval z) ≤
      supNormOn (closedBall (w 0) (δ 0)) (f_br 0) + 1) :
    let θ : Fin (m + 1) → ℝ := fun k ↦ annulusExponent (δ k) (R_out k) (r_mid k)
    let M_f0 : ℝ := supNormOn (closedBall (w 0) (δ 0)) (f_br 0)
    let M_fk : Fin (m + 1) → ℝ := fun k ↦ supNormOn (closedBall (w k) (R_out k)) (f_br k)
    let A_0 : ℝ := Finset.univ.sup' Finset.univ_nonempty M_fk + M_f0 + 1
    let d_diff : ℝ := ‖f_br 0 z_star - f_br (Fin.last m) z_star‖
    let Θ_back : ℝ := annulusExponent δ_star' R_back_rad r_back
    let Θ_all : ℝ := (1 - Θ_back) * chainAlpha θ m
    let B_1 : ℝ := max (4 * A_0 / d_diff) 1
    let R_tot : ℝ := max R_chain R_back
    (1 : ℝ) ≤ B_1 * R_tot ^ n * ε ^ Θ_all := by
  intro θ M_f0 M_fk A_0 d_diff Θ_back Θ_all B_1 R_tot
  have hθ : ∀ k, θ k ∈ Ioo 0 1 := fun k ↦
    annulusExponent_mem_Ioo (hr' k).1 ⟨(hr' k).2.1, (hr' k).2.2.1⟩
  have hα_pos : ∀ k, 0 < chainAlpha θ k := chainAlpha_pos hθ
  have hA_0_ge : 1 ≤ A_0 := by
    have h1 := le_trans (supNormOn_nonneg _ _) (Finset.le_sup' M_fk (Finset.mem_univ 0))
    dsimp [A_0]; linarith [supNormOn_nonneg (closedBall (w 0) (δ 0)) (f_br 0)]
  have hd_diff_pos : 0 < d_diff := norm_pos_iff.mpr (sub_ne_zero.mpr hz_star_ne)
  have hR_tot_gt : 1 < R_tot := lt_of_lt_of_le hR_chain_gt (le_max_left _ _)
  have hR_tot_pow_ge : 1 ≤ R_tot ^ n := one_le_pow₀ hR_tot_gt.le
  have hR_tot_pow_pos : 0 < R_tot ^ n := pow_pos (zero_lt_one.trans hR_tot_gt) n
  have hB_1_ge : 1 ≤ B_1 := le_max_right _ _
  have hB_1_pos : 0 < B_1 := lt_of_lt_of_le one_pos hB_1_ge
  have hq₁_sup : supNormOn (closedBall (w 0) (δ 0)) (fun z ↦ q₁.eval z) ≤ 1 :=
    supNormOn_le hq₁_le zero_le_one
  have hg_out : ∀ k, ∀ z ∈ closedBall (w k) (R_out k),
      ‖f_br k z * q₁.eval z - p₁.eval z‖ ≤ A_0 * R_tot ^ n := fun k z hz ↦ by
    have hzw0 := hchain_dist k z hz
    have hq₁_bw : ‖q₁.eval z‖ ≤ R_tot ^ n :=
      ((norm_eval_le_supNormOn_closedBall_mul_pow_of_le q₁ hq₁ (w 0) (hr' 0).1
        hR_chain_gt.le hzw0).trans (mul_le_mul_of_nonneg_right hq₁_sup (by positivity))).trans
        ((one_mul _).le.trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n))
    have hp₁_bw : ‖p₁.eval z‖ ≤ (M_f0 + 1) * R_tot ^ n :=
      ((norm_eval_le_supNormOn_closedBall_mul_pow_of_le p₁ hp₁ (w 0) (hr' 0).1
        hR_chain_gt.le hzw0).trans (mul_le_mul_of_nonneg_right hp₁_sup (by positivity))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n)
          (by linarith [supNormOn_nonneg (closedBall (w 0) (δ 0)) (f_br 0)]))
    have hf_le : ‖f_br k z‖ ≤ M_fk k := norm_le_supNormOn (isCompact_closedBall _ _)
      ((hdiff k).continuousOn.mono (closedBall_subset_ball (hr' k).2.2.2)) hz
    have hM_fk_le : M_fk k ≤ Finset.univ.sup' Finset.univ_nonempty M_fk :=
      Finset.le_sup' M_fk (Finset.mem_univ k)
    calc
      ‖f_br k z * q₁.eval z - p₁.eval z‖ ≤ ‖f_br k z‖ * ‖q₁.eval z‖ + ‖p₁.eval z‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ M_fk k * R_tot ^ n + (M_f0 + 1) * R_tot ^ n :=
        add_le_add (mul_le_mul hf_le hq₁_bw (norm_nonneg _) (supNormOn_nonneg _ _)) hp₁_bw
      _ = (M_fk k + M_f0 + 1) * R_tot ^ n := by ring
      _ ≤ A_0 * R_tot ^ n :=
        mul_le_mul_of_nonneg_right (by dsimp [A_0]; linarith) hR_tot_pow_pos.le
  have hchain := branchChain_propagate w δ r_mid R_disk R_out f_br hr' hdiff hstep_sub hstep_eq
    hA_0_ge hR_tot_pow_ge hε_nn hg0_D0 hg_out
  have hε_mono : ε ^ (chainAlpha θ 0) ≤ ε ^ (chainAlpha θ m) := by
    rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
    · rw [← hε0, Real.zero_rpow (hα_pos 0).ne', Real.zero_rpow (hα_pos m).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt.le (chainAlpha_anti hθ (Nat.zero_le m))
  have hq₁_star' : ∀ z ∈ closedBall z_star δ_star',
      ‖q₁.eval z‖ ≤ B_1 * R_tot ^ n * ε ^ (chainAlpha θ m) := fun z hz ↦ by
    have hz_inter := hz_sub hz
    have hg0_b : ‖f_br 0 z * q₁.eval z - p₁.eval z‖ ≤ A_0 * R_tot ^ n * ε ^ (chainAlpha θ m) := by
      have hc : DifferentiableOn ℂ (fun w' ↦ f_br 0 w' * q₁.eval w' - p₁.eval w')
          (ball (w 0) (R_disk 0)) :=
        ((hdiff 0).mul q₁.differentiable.differentiableOn).sub p₁.differentiable.differentiableOn
      have hle := norm_le_circleMaxNorm_of_mem_closedBall
        (hc.continuousOn.mono (closedBall_subset_ball ((hr' 0).2.2.1.trans (hr' 0).2.2.2)))
        (hc.mono (ball_subset_ball ((hr' 0).2.2.1.trans (hr' 0).2.2.2).le))
        (ball_subset_closedBall hz_inter.1)
      exact (hle.trans (by simpa [θ] using hchain 0 (Nat.zero_le m))).trans
        (mul_le_mul_of_nonneg_left hε_mono (by positivity))
    have hgm_b : ‖f_br (Fin.last m) z * q₁.eval z - p₁.eval z‖ ≤
        A_0 * R_tot ^ n * ε ^ (chainAlpha θ m) := by
      have hc : DifferentiableOn ℂ (fun w' ↦ f_br (Fin.last m) w' * q₁.eval w' - p₁.eval w')
          (ball (w (Fin.last m)) (R_disk (Fin.last m))) :=
        ((hdiff (Fin.last m)).mul q₁.differentiable.differentiableOn).sub
          p₁.differentiable.differentiableOn
      have hle := norm_le_circleMaxNorm_of_mem_closedBall
        (hc.continuousOn.mono (closedBall_subset_ball
          ((hr' (Fin.last m)).2.2.1.trans (hr' (Fin.last m)).2.2.2)))
        (hc.mono (ball_subset_ball ((hr' (Fin.last m)).2.2.1.trans (hr' (Fin.last m)).2.2.2).le))
        (ball_subset_closedBall hz_inter.2)
      exact hle.trans (by simpa [θ, Fin.last] using hchain m le_rfl)
    have hsub_le : ‖f_br 0 z - f_br (Fin.last m) z‖ * ‖q₁.eval z‖ ≤
        2 * A_0 * R_tot ^ n * ε ^ (chainAlpha θ m) := by
      rw [← norm_mul, show (f_br 0 z - f_br (Fin.last m) z) * q₁.eval z =
        (f_br 0 z * q₁.eval z - p₁.eval z) - (f_br (Fin.last m) z * q₁.eval z - p₁.eval z) by ring]
      exact (norm_sub_le _ _).trans ((add_le_add hg0_b hgm_b).trans_eq (by ring))
    have hdiv_le := (mul_le_mul_of_nonneg_right (hdiff_lb z hz) (norm_nonneg _)).trans hsub_le
    have hq_div := (le_div_iff₀' (half_pos hd_diff_pos)).mpr hdiv_le
    have hq_eq : (2 * A_0 * R_tot ^ n * ε ^ (chainAlpha θ m)) / (d_diff / 2) =
        (4 * A_0 / d_diff) * R_tot ^ n * ε ^ (chainAlpha θ m) := by
      field_simp [hd_diff_pos.ne']; ring
    exact (hq_div.trans_eq hq_eq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_tot_pow_pos.le) (Real.rpow_nonneg hε_nn _))
  have hq₁_ann_cont : ContinuousOn (fun z ↦ q₁.eval z)
      (closedAnnulusAt z_star δ_star' R_back_rad) := q₁.differentiable.continuous.continuousOn
  have hq₁_ann_diff : DifferentiableOn ℂ (fun z ↦ q₁.eval z)
      (openAnnulusAt z_star δ_star' R_back_rad) := q₁.differentiable.differentiableOn
  have hq₁_inner : circleMaxNorm (fun z ↦ q₁.eval z) z_star δ_star' ≤
      B_1 * R_tot ^ n * ε ^ (chainAlpha θ m) :=
    (circleMaxNorm_le_iff hδ_star'_pos.le
      (hq₁_ann_cont.mono (sphere_subset_closedAnnulusAt
        ⟨le_rfl, (hr_back_gt.trans hR_back_rad_gt).le⟩))).mpr
      fun z hz ↦ hq₁_star' z (sphere_subset_closedBall hz)
  have hq₁_outer : circleMaxNorm (fun z ↦ q₁.eval z) z_star R_back_rad ≤ R_tot ^ n :=
    (circleMaxNorm_le_iff (hδ_star'_pos.trans (hr_back_gt.trans hR_back_rad_gt)).le
      (hq₁_ann_cont.mono (sphere_subset_closedAnnulusAt
        ⟨(hr_back_gt.trans hR_back_rad_gt).le, le_rfl⟩))).mpr fun z hz ↦
      ((norm_eval_le_supNormOn_closedBall_mul_pow_of_le q₁ hq₁ (w 0) (hr' 0).1
        hR_back_gt.le (hback_dist z hz)).trans
        (mul_le_mul_of_nonneg_right hq₁_sup (by positivity))).trans
        ((one_mul _).le.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n))
  have h1_le : (1 : ℝ) ≤ circleMaxNorm (fun z ↦ q₁.eval z) z_star r_back := by
    rw [← hq₁_eq]
    exact norm_le_circleMaxNorm_of_mem_closedBall q₁.differentiable.continuous.continuousOn
      q₁.differentiable.differentiableOn (hD0_sub hz_q)
  have htc := threeCircles_chain_step hδ_star'_pos hr_back_gt hR_back_rad_gt
    hq₁_ann_cont hq₁_ann_diff hB_1_pos hR_tot_pow_pos hε_nn hq₁_inner
    (hq₁_outer.trans (le_mul_of_one_le_left hR_tot_pow_pos.le hB_1_ge))
  rw [show chainAlpha θ m * (1 - Θ_back) = Θ_all by dsimp [Θ_all, Θ_back]; ring] at htc
  exact h1_le.trans htc

/-- **Branch-point monodromy lower bound for rational minimax approximation**: if `f` agrees on a
compact set `K` with the initial holomorphic branch `f_br 0` of an overlapping chain of holomorphic
functions on disks `ball (w k) (R_disk k)` whose initial and terminal branches disagree at a point
`z_star` inside `ball (w 0) (r_mid 0) ∩ ball (w (Fin.last m)) (r_mid (Fin.last m))`, and `f` is
norm-bounded on `K`, then `ratBestError K n f` is bounded below by `c_lb * R₀ ^ (-(n : ℤ))` for
constants `c_lb > 0` and `R₀ > 1` independent of `n`. -/
theorem ratBestError_ge_geom_of_branch_chain {m : ℕ} (w : Fin (m + 1) → ℂ)
    (δ r_mid R_disk : Fin (m + 1) → ℝ) (f_br : Fin (m + 1) → ℂ → ℂ)
    (hr : ∀ k, 0 < δ k ∧ δ k < r_mid k ∧ r_mid k < R_disk k)
    (hdiff : ∀ k, DifferentiableOn ℂ (f_br k) (ball (w k) (R_disk k)))
    (hstep_sub :
      ∀ k : Fin m, closedBall (w k.succ) (δ k.succ) ⊆ ball (w k.castSucc) (r_mid k.castSucc))
    (hstep_eq :
      ∀ k : Fin m, EqOn (f_br k.succ) (f_br k.castSucc) (closedBall (w k.succ) (δ k.succ)))
    {K : Set ℂ} (hK : IsCompact K) (hD0K : closedBall (w 0) (δ 0) ⊆ K)
    {f : ℂ → ℂ} (hfK_eq : EqOn f (f_br 0) K) (hfK_bdd : BddAbove ((fun z ↦ ‖f z‖) '' K))
    {z_star : ℂ} {δ_star : ℝ} (hδ_star : 0 < δ_star)
    (hz_star_sub :
      closedBall z_star δ_star ⊆ ball (w 0) (r_mid 0) ∩ ball (w (Fin.last m)) (r_mid (Fin.last m)))
    (hz_star_ne : f_br 0 z_star ≠ f_br (Fin.last m) z_star) :
    ∃ c_lb > (0 : ℝ), ∃ R₀ > (1 : ℝ), ∀ n : ℕ, c_lb * R₀ ^ (-(n : ℤ)) ≤ ratBestError K n f := by
  let R_out : Fin (m + 1) → ℝ := fun k ↦ (r_mid k + R_disk k) / 2
  have hr' : ∀ k, 0 < δ k ∧ δ k < r_mid k ∧ r_mid k < R_out k ∧ R_out k < R_disk k := fun k ↦
    ⟨(hr k).1, (hr k).2.1, by dsimp [R_out]; linarith [(hr k).2.2],
      by dsimp [R_out]; linarith [(hr k).2.2]⟩
  let θ : Fin (m + 1) → ℝ := fun k ↦ annulusExponent (δ k) (R_out k) (r_mid k)
  have hθ : ∀ k, θ k ∈ Ioo 0 1 := fun k ↦
    annulusExponent_mem_Ioo (hr' k).1 ⟨(hr' k).2.1, (hr' k).2.2.1⟩
  let M_f0 : ℝ := supNormOn (closedBall (w 0) (δ 0)) (f_br 0)
  let M_fk : Fin (m + 1) → ℝ := fun k ↦ supNormOn (closedBall (w k) (R_out k)) (f_br k)
  let A_0 : ℝ := Finset.univ.sup' Finset.univ_nonempty M_fk + M_f0 + 1
  let d_max : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ ‖w k - w 0‖ + R_out k)
  let R_chain : ℝ := max 2 (d_max / δ 0 + 1)
  have hR_chain_gt : 1 < R_chain := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨δ_star', hδ_star'_pos, hcb_star'_sub, hdiff_lb⟩ :=
    branchChain_diff_lb w r_mid R_disk f_br (fun k ↦ (hr k).2.2) hdiff hδ_star hz_star_sub
      hz_star_ne
  let d_diff : ℝ := ‖f_br 0 z_star - f_br (Fin.last m) z_star‖
  have hd_diff_pos : 0 < d_diff := norm_pos_iff.mpr (sub_ne_zero.mpr hz_star_ne)
  let r_back : ℝ := δ_star' + ‖w 0 - z_star‖ + δ 0 + 1
  have hr_back_gt : δ_star' < r_back := by
    dsimp [r_back]; linarith [norm_nonneg (w 0 - z_star), (hr 0).1]
  let R_back_rad : ℝ := r_back + 1
  have hR_back_rad_gt : r_back < R_back_rad := by dsimp [R_back_rad]; linarith
  have hD0_sub_back : closedBall (w 0) (δ 0) ⊆ closedBall z_star r_back := fun z hz ↦ by
    rw [mem_closedBall_iff_norm] at hz ⊢
    calc
      ‖z - z_star‖ = ‖(z - w 0) + (w 0 - z_star)‖ := by ring_nf
      _ ≤ ‖z - w 0‖ + ‖w 0 - z_star‖ := norm_add_le _ _
      _ ≤ δ 0 + ‖w 0 - z_star‖ := add_le_add hz le_rfl
      _ ≤ r_back := by dsimp [r_back]; linarith [hδ_star'_pos]
  let Θ_back : ℝ := annulusExponent δ_star' R_back_rad r_back
  have hΘ_back : Θ_back ∈ Ioo 0 1 :=
    annulusExponent_mem_Ioo hδ_star'_pos ⟨hr_back_gt, hR_back_rad_gt⟩
  let R_back : ℝ := max 2 ((‖z_star - w 0‖ + R_back_rad) / δ 0 + 1)
  have hR_back_gt : 1 < R_back := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let R_tot : ℝ := max R_chain R_back
  have hR_tot_gt : 1 < R_tot := lt_of_lt_of_le hR_chain_gt (le_max_left _ _)
  let Θ_all : ℝ := (1 - Θ_back) * chainAlpha θ m
  have hΘ_all_pos : 0 < Θ_all := mul_pos (sub_pos.mpr hΘ_back.2) (chainAlpha_pos hθ m)
  let B_1 : ℝ := max (4 * A_0 / d_diff) 1
  have hB_1_pos : 0 < B_1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hchain_dist : ∀ k, ∀ z ∈ closedBall (w k) (R_out k), ‖z - w 0‖ ≤ R_chain * δ 0 := by
    intro k z hz
    have h1 : ‖z - w k‖ ≤ R_out k := mem_closedBall_iff_norm.mp hz
    have h2 : ‖w k - w 0‖ + R_out k ≤ d_max :=
      Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖w j - w 0‖ + R_out j) (Finset.mem_univ k)
    have htri : ‖z - w 0‖ ≤ ‖z - w k‖ + ‖w k - w 0‖ := by
      simpa using norm_add_le (z - w k) (w k - w 0)
    have hd_pos : 0 < δ 0 := (hr 0).1
    calc
      ‖z - w 0‖ ≤ d_max := by linarith
      _ = (d_max / δ 0) * δ 0 := by field_simp [hd_pos.ne']
      _ ≤ R_chain * δ 0 :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hd_pos.le
  have hback_dist : ∀ z ∈ sphere z_star R_back_rad, ‖z - w 0‖ ≤ R_back * δ 0 := by
    intro z hz
    have hdist_star : ‖z - z_star‖ = R_back_rad := mem_sphere_iff_norm.mp hz
    have htri : ‖z - w 0‖ ≤ ‖z - z_star‖ + ‖z_star - w 0‖ := by
      simpa using norm_add_le (z - z_star) (z_star - w 0)
    have hd_pos : 0 < δ 0 := (hr 0).1
    calc
      ‖z - w 0‖ ≤ ‖z_star - w 0‖ + R_back_rad := by linarith
      _ = ((‖z_star - w 0‖ + R_back_rad) / δ 0) * δ 0 := by field_simp [hd_pos.ne']
      _ ≤ R_back * δ 0 :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hd_pos.le
  let c_lb : ℝ := min 1 ((B_1⁻¹) ^ Θ_all⁻¹)
  let R₀ : ℝ := R_tot ^ Θ_all⁻¹
  have hR₀_gt : 1 < R₀ := Real.one_lt_rpow hR_tot_gt (inv_pos.mpr hΘ_all_pos)
  refine ⟨c_lb, lt_min one_pos (Real.rpow_pos_of_pos (inv_pos.mpr hB_1_pos) _), R₀, hR₀_gt,
    fun n ↦ ?_⟩
  rw [ratBestError_def]
  refine le_csInf
    ⟨supNormOn K f, 0, 1, Nat.zero_le n, by simp, one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p, q, hp, hq, _, hqK, rfl⟩
  let ε : ℝ := supNormOn K (fun z ↦ f z - p.eval z / q.eval z)
  by_cases hε1 : 1 ≤ ε
  · have hR₀_zpow : R₀ ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hR₀_gt.le)
    exact (mul_le_mul (min_le_left _ _) hR₀_zpow
      (zpow_nonneg (zero_lt_one.trans hR₀_gt).le _) zero_le_one).trans (by linarith)
  · obtain ⟨z_q, p₁, q₁, hz_q, hp₁, hq₁, hq₁_le, hq₁_eq, hg0_D0, hp₁_sup⟩ :=
      branchChain_normalize (hr' 0).1 ((hr' 0).2.1.trans ((hr' 0).2.2.1.trans (hr' 0).2.2.2))
        (hdiff 0) hK hD0K hfK_eq hfK_bdd p q hp hq hqK (lt_of_not_ge hε1)
    have hback := branchChain_back_bound w δ r_mid R_disk R_out f_br hr' hdiff hstep_sub hstep_eq
      hδ_star'_pos hr_back_gt hR_back_rad_gt hR_chain_gt hR_back_gt (supNormOn_nonneg K _)
      (lt_of_not_ge hε1) (hcb_star'_sub.trans hz_star_sub) hD0_sub_back hchain_dist hback_dist
      hdiff_lb hz_star_ne hz_q hp₁ hq₁ hq₁_le hq₁_eq hg0_D0 hp₁_sup
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (zpow_nonneg (zero_lt_one.trans hR₀_gt).le _)).trans
      (branchChain_solve_eps hB_1_pos hR_tot_gt hΘ_all_pos (supNormOn_nonneg K _) hback)

/-- Failure of superexponential rational approximation decay in the presence of a branch-point
monodromy chain. -/
theorem not_superexp_ratBestError_of_branch_chain {m : ℕ} (w : Fin (m + 1) → ℂ)
    (δ r_mid R_disk : Fin (m + 1) → ℝ) (f_br : Fin (m + 1) → ℂ → ℂ)
    (hr : ∀ k, 0 < δ k ∧ δ k < r_mid k ∧ r_mid k < R_disk k)
    (hdiff : ∀ k, DifferentiableOn ℂ (f_br k) (ball (w k) (R_disk k)))
    (hstep_sub :
      ∀ k : Fin m, closedBall (w k.succ) (δ k.succ) ⊆ ball (w k.castSucc) (r_mid k.castSucc))
    (hstep_eq :
      ∀ k : Fin m, EqOn (f_br k.succ) (f_br k.castSucc) (closedBall (w k.succ) (δ k.succ)))
    {K : Set ℂ} (hK : IsCompact K) (hD0K : closedBall (w 0) (δ 0) ⊆ K)
    {f : ℂ → ℂ} (hfK_eq : EqOn f (f_br 0) K) (hfK_bdd : BddAbove ((fun z ↦ ‖f z‖) '' K))
    {z_star : ℂ} {δ_star : ℝ} (hδ_star : 0 < δ_star)
    (hz_star_sub :
      closedBall z_star δ_star ⊆ ball (w 0) (r_mid 0) ∩ ball (w (Fin.last m)) (r_mid (Fin.last m)))
    (hz_star_ne : f_br 0 z_star ≠ f_br (Fin.last m) z_star) :
    ¬ (∀ C > (1 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ, ratBestError K n f ≤ M * C ^ (-(n : ℤ))) := by
  intro hsup
  obtain ⟨c_lb, hc_lb, R₀, hR₀, hgeom⟩ :=
    ratBestError_ge_geom_of_branch_chain w δ r_mid R_disk f_br hr hdiff hstep_sub hstep_eq hK
      hD0K hfK_eq hfK_bdd hδ_star hz_star_sub hz_star_ne
  have h2R₀ : 1 < 2 * R₀ := by linarith
  obtain ⟨M, _, hM⟩ := hsup (2 * R₀) h2R₀
  obtain ⟨n, hn⟩ := exists_nat_gt (M / c_lb)
  have hle : c_lb * R₀ ^ (-(n : ℤ)) ≤ M * (2 * R₀) ^ (-(n : ℤ)) :=
    (hgeom n).trans (hM n)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hR₀pos : (0 : ℝ) < R₀ ^ (n : ℕ) := pow_pos (zero_lt_one.trans hR₀) n
  have hpow : (2 : ℝ) ^ n ≤ M / c_lb := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, mul_inv,
      ← mul_assoc] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hR₀pos.le
    rw [mul_assoc, inv_mul_cancel₀ hR₀pos.ne', mul_one, mul_assoc,
      inv_mul_cancel₀ hR₀pos.ne', mul_one] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul h2pos.le
    rw [mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one] at hmul2
    rw [le_div_iff₀ hc_lb]
    linarith
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith

end BranchChain

/-! ### 3. Explicit Heron/Padé Square-Root Rational Approximant -/

section SqrtPade

/-- Numerator polynomial $P_n$ of the type-$(n, n)$ Heron/Padé rational approximant to $\sqrt{z}$,
defined by $P_n(X) = \sum_{j=0}^{n-1} \binom{2n}{2j+1} X^{j+1}$ so that
$2 P_n(s^2) = s((1+s)^{2n} - (1-s)^{2n})$. -/
noncomputable def sqrtPadeNum (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range n, C ((Nat.choose (2 * n) (2 * j + 1) : ℕ) : ℂ) * X ^ (j + 1)

/-- Denominator polynomial $Q_n$ of the type-$(n, n)$ Heron/Padé rational approximant to $\sqrt{z}$,
defined by $Q_n(X) = \sum_{j=0}^{n} \binom{2n}{2j} X^j$ so that
$2 Q_n(s^2) = (1+s)^{2n} + (1-s)^{2n}$. -/
noncomputable def sqrtPadeDen (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C ((Nat.choose (2 * n) (2 * j) : ℕ) : ℂ) * X ^ j

/-- Definitional formula for `Complex.sqrtPadeNum`. -/
theorem sqrtPadeNum_def (n : ℕ) :
    sqrtPadeNum n =
      ∑ j ∈ Finset.range n, C ((Nat.choose (2 * n) (2 * j + 1) : ℕ) : ℂ) * X ^ (j + 1) :=
  rfl

/-- Definitional formula for `Complex.sqrtPadeDen`. -/
theorem sqrtPadeDen_def (n : ℕ) :
    sqrtPadeDen n =
      ∑ j ∈ Finset.range (n + 1), C ((Nat.choose (2 * n) (2 * j) : ℕ) : ℂ) * X ^ j :=
  rfl

/-- Degree bound `(sqrtPadeNum n).natDegree ≤ n`. -/
theorem natDegree_sqrtPadeNum_le (n : ℕ) : (sqrtPadeNum n).natDegree ≤ n := by
  rw [sqrtPadeNum_def]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hjn : j + 1 ≤ n := Finset.mem_range.mp hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow (j + 1)).le.trans hjn)

/-- Degree bound `(sqrtPadeDen n).natDegree ≤ n`. -/
theorem natDegree_sqrtPadeDen_le (n : ℕ) : (sqrtPadeDen n).natDegree ≤ n := by
  rw [sqrtPadeDen_def]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow j).le.trans hjn)

private lemma sum_range_two_mul_succ (f : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), f k =
      (∑ j ∈ Finset.range (n + 1), f (2 * j)) + ∑ j ∈ Finset.range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun j ↦ f (2 * j)) (n + 1),
      Finset.sum_range_succ (fun j ↦ f (2 * j + 1)) n]
    have he2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [he2]
    ring

private lemma pow_add_sub_split (n : ℕ) (s : ℂ) :
    (1 + s) ^ (2 * n) =
      (∑ j ∈ Finset.range (n + 1), s ^ (2 * j) * ((2 * n).choose (2 * j) : ℂ)) +
        ∑ j ∈ Finset.range n, s ^ (2 * j + 1) * ((2 * n).choose (2 * j + 1) : ℂ) ∧
    (1 - s) ^ (2 * n) =
      (∑ j ∈ Finset.range (n + 1), s ^ (2 * j) * ((2 * n).choose (2 * j) : ℂ)) -
        ∑ j ∈ Finset.range n, s ^ (2 * j + 1) * ((2 * n).choose (2 * j + 1) : ℂ) := by
  have h1 : (1 + s) ^ (2 * n) =
      ∑ k ∈ Finset.range (2 * n + 1), s ^ k * ((2 * n).choose k : ℂ) := by
    rw [add_comm 1 s, add_pow s 1 (2 * n)]
    simp
  have h2 : (1 - s) ^ (2 * n) =
      ∑ k ∈ Finset.range (2 * n + 1), (-s) ^ k * ((2 * n).choose k : ℂ) := by
    rw [sub_eq_add_neg, add_comm 1 (-s), add_pow (-s) 1 (2 * n)]
    simp
  have heven : ∑ j ∈ Finset.range (n + 1), (-s) ^ (2 * j) * ((2 * n).choose (2 * j) : ℂ) =
      ∑ j ∈ Finset.range (n + 1), s ^ (2 * j) * ((2 * n).choose (2 * j) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_mul, neg_sq, ← pow_mul]
  have hodd : ∑ j ∈ Finset.range n, (-s) ^ (2 * j + 1) * ((2 * n).choose (2 * j + 1) : ℂ) =
      -∑ j ∈ Finset.range n, s ^ (2 * j + 1) * ((2 * n).choose (2 * j + 1) : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [h1, sum_range_two_mul_succ _ n]
  · rw [h2, sum_range_two_mul_succ _ n, heven, hodd, sub_eq_add_neg]

/-- Evaluation identity
`2 * (sqrtPadeNum n).eval (s ^ 2) = s * ((1 + s) ^ (2 * n) - (1 - s) ^ (2 * n))`. -/
theorem two_mul_eval_sqrtPadeNum_sq (n : ℕ) (s : ℂ) :
    2 * (sqrtPadeNum n).eval (s ^ 2) = s * ((1 + s) ^ (2 * n) - (1 - s) ^ (2 * n)) := by
  obtain ⟨h1, h2⟩ := pow_add_sub_split n s
  have hdiff : (1 + s) ^ (2 * n) - (1 - s) ^ (2 * n) =
      2 * ∑ j ∈ Finset.range n, s ^ (2 * j + 1) * ((2 * n).choose (2 * j + 1) : ℂ) := by
    rw [h1, h2]
    ring
  rw [hdiff, sqrtPadeNum_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ']
  ring

/-- Evaluation identity
`2 * (sqrtPadeDen n).eval (s ^ 2) = (1 + s) ^ (2 * n) + (1 - s) ^ (2 * n)`. -/
theorem two_mul_eval_sqrtPadeDen_sq (n : ℕ) (s : ℂ) :
    2 * (sqrtPadeDen n).eval (s ^ 2) = (1 + s) ^ (2 * n) + (1 - s) ^ (2 * n) := by
  obtain ⟨h1, h2⟩ := pow_add_sub_split n s
  have hadd : (1 + s) ^ (2 * n) + (1 - s) ^ (2 * n) =
      2 * ∑ j ∈ Finset.range (n + 1), s ^ (2 * j) * ((2 * n).choose (2 * j) : ℂ) := by
    rw [h1, h2]
    ring
  rw [hadd, sqrtPadeDen_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul]
  ring

/-- Value of `sqrtPadeNum n` at `0`. -/
@[simp, grind =]
theorem eval_zero_sqrtPadeNum (n : ℕ) : (sqrtPadeNum n).eval 0 = 0 := by
  have h := two_mul_eval_sqrtPadeNum_sq n 0
  rw [show (0 : ℂ) ^ 2 = 0 by norm_num] at h
  exact mul_left_cancel₀ two_ne_zero (h.trans (by simp))

/-- Value of `sqrtPadeDen n` at `0` (constant term equals `1`). -/
@[simp, grind =]
theorem eval_zero_sqrtPadeDen (n : ℕ) : (sqrtPadeDen n).eval 0 = 1 := by
  have h := two_mul_eval_sqrtPadeDen_sq n 0
  rw [show (0 : ℂ) ^ 2 = 0 by norm_num] at h
  exact mul_left_cancel₀ two_ne_zero (h.trans (by norm_num))

/-- The Padé denominator polynomial `sqrtPadeDen n` is nonzero for every `n : ℕ`. -/
theorem sqrtPadeDen_ne_zero (n : ℕ) : sqrtPadeDen n ≠ 0 := by
  intro h0
  have h1 : (sqrtPadeDen n).eval 0 = 1 := eval_zero_sqrtPadeDen n
  rw [h0, eval_zero] at h1
  exact zero_ne_one h1

private lemma one_add_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : 1 + s ≠ 0 := by
  intro h0
  have hre : (1 + s).re = 0 := by rw [h0, zero_re]
  rw [add_re, one_re] at hre
  linarith

private lemma norm_one_sub_div_one_add_lt_one_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖(1 - s) / (1 + s)‖ < 1 := by
  have h1s : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  have hnorm_pos : 0 < ‖1 + s‖ := norm_pos_iff.mpr h1s
  rw [norm_div, div_lt_one hnorm_pos]
  rw [← sq_lt_sq₀ (norm_nonneg _) hnorm_pos.le, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sub_re, add_re, sub_im, add_im, one_re, one_im, zero_sub,
    zero_add]
  linarith

/-- For `s` in the open right half-plane `0 < s.re`, `(sqrtPadeDen n).eval (s ^ 2) ≠ 0`. -/
theorem eval_sqrtPadeDen_sq_ne_zero_of_re_pos (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (sqrtPadeDen n).eval (s ^ 2) ≠ 0 := by
  intro h0
  have hsum : (1 + s) ^ (2 * n) + (1 - s) ^ (2 * n) = 0 := by
    rw [← two_mul_eval_sqrtPadeDen_sq n s, h0, mul_zero]
  have h1s : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  have hpow_ne : (1 + s) ^ (2 * n) ≠ 0 := pow_ne_zero _ h1s
  have hratio : ((1 - s) / (1 + s)) ^ (2 * n) = -1 := by
    rw [div_pow, div_eq_iff hpow_ne]
    linear_combination hsum
  have hnorm : ‖((1 - s) / (1 + s)) ^ (2 * n)‖ = 1 := by
    rw [hratio, norm_neg, norm_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hratio
    norm_num at hratio
  · have hlt := pow_lt_one₀ (norm_nonneg _) (norm_one_sub_div_one_add_lt_one_of_re_pos hs)
      (by omega : 2 * n ≠ 0)
    rw [← norm_pow, hnorm] at hlt
    exact lt_irrefl 1 hlt

/-- Exact error identity for the Heron/Padé approximant in the open right half-plane `0 < s.re`. -/
theorem sub_sqrtPade_eq_of_re_pos (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    s - (sqrtPadeNum n).eval (s ^ 2) / (sqrtPadeDen n).eval (s ^ 2) =
      2 * s * ((1 - s) / (1 + s)) ^ (2 * n) / (1 + ((1 - s) / (1 + s)) ^ (2 * n)) := by
  have hQ : (sqrtPadeDen n).eval (s ^ 2) ≠ 0 := eval_sqrtPadeDen_sq_ne_zero_of_re_pos n hs
  have h1s : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  have hpow : (1 + s) ^ (2 * n) ≠ 0 := pow_ne_zero _ h1s
  have hden_ne : 1 + ((1 - s) / (1 + s)) ^ (2 * n) ≠ 0 := by
    intro h0
    have hsum : (1 + s) ^ (2 * n) + (1 - s) ^ (2 * n) = 0 := by
      have hm := congrArg (fun x : ℂ ↦ x * (1 + s) ^ (2 * n)) h0
      simp only [add_mul, one_mul, div_pow, div_mul_cancel₀ _ hpow, zero_mul] at hm
      exact hm
    exact hQ (mul_left_cancel₀ two_ne_zero (by rw [two_mul_eval_sqrtPadeDen_sq, hsum, mul_zero]))
  have hnum := two_mul_eval_sqrtPadeNum_sq n s
  have hden := two_mul_eval_sqrtPadeDen_sq n s
  rw [eq_div_iff hden_ne]
  have h1 : (s - (sqrtPadeNum n).eval (s ^ 2) / (sqrtPadeDen n).eval (s ^ 2)) *
      ((1 + s) ^ (2 * n) + (1 - s) ^ (2 * n)) = 2 * s * (1 - s) ^ (2 * n) := by
    rw [← hden]
    field_simp [hQ]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    calc
      2 * (s * (sqrtPadeDen n).eval (s ^ 2) - (sqrtPadeNum n).eval (s ^ 2))
          = s * (2 * (sqrtPadeDen n).eval (s ^ 2)) - 2 * (sqrtPadeNum n).eval (s ^ 2) := by ring
      _ = s * ((1 + s) ^ (2 * n) + (1 - s) ^ (2 * n)) -
            s * ((1 + s) ^ (2 * n) - (1 - s) ^ (2 * n)) := by rw [hden, hnum]
      _ = 2 * (s * (1 - s) ^ (2 * n)) := by ring
  have h2 : (1 + ((1 - s) / (1 + s)) ^ (2 * n)) * (1 + s) ^ (2 * n) =
      (1 + s) ^ (2 * n) + (1 - s) ^ (2 * n) := by
    rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ hpow]
  apply mul_right_cancel₀ hpow
  calc
    (s - (sqrtPadeNum n).eval (s ^ 2) / (sqrtPadeDen n).eval (s ^ 2)) *
        (1 + ((1 - s) / (1 + s)) ^ (2 * n)) * (1 + s) ^ (2 * n)
        = (s - (sqrtPadeNum n).eval (s ^ 2) / (sqrtPadeDen n).eval (s ^ 2)) *
            ((1 + s) ^ (2 * n) + (1 - s) ^ (2 * n)) := by rw [mul_assoc, h2]
    _ = 2 * s * (1 - s) ^ (2 * n) := h1
    _ = 2 * s * ((1 - s) / (1 + s)) ^ (2 * n) * (1 + s) ^ (2 * n) := by
      rw [div_pow]
      field_simp [hpow]

/-- Geometric upper bound on `ratBestError K n (fun z ↦ (-z) ^ (1 / 2 : ℂ))` for any compact
subset `K` of `{z : ℂ | -z ∈ Complex.slitPlane}`, achieved explicitly by the Heron/Padé
approximants `sqrtPadeNum n / sqrtPadeDen n` composed with `z ↦ -z`. -/
theorem ratBestError_neg_cpow_half_le {K : Set ℂ} (hK : IsCompact K)
    (hK_slit : K ⊆ {z : ℂ | -z ∈ slitPlane}) :
    let q : ℝ := supNormOn K (fun z ↦ (1 - (-z) ^ (1 / 2 : ℂ)) / (1 + (-z) ^ (1 / 2 : ℂ)))
    q < 1 ∧ ∃ C₀ > (0 : ℝ),
      ∀ n : ℕ, ratBestError K n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ C₀ * q ^ (2 * n) := by
  intro q
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨by simp [q], 1, one_pos, fun n ↦ by simp [q]⟩
  · have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
    let s : ℂ → ℂ := fun z ↦ (-z) ^ (1 / 2 : ℂ)
    let φ : ℂ → ℂ := fun z ↦ (1 - s z) / (1 + s z)
    have hs_re : ∀ z ∈ K, 0 < (s z).re := fun z hz ↦ by
      have hz_slit : -z ∈ slitPlane := hK_slit hz
      have hpos := (sqrt_re_pos_iff (-z)).mpr hz_slit
      change 0 < ((-z) ^ (2⁻¹ : ℂ)).re at hpos
      dsimp [s]
      rwa [hhalf]
    have hs_sq : ∀ z, (s z) ^ 2 = -z := fun z ↦ by
      simp [s, hhalf]
    have h1s_ne : ∀ z ∈ K, 1 + s z ≠ 0 := fun z hz ↦ one_add_ne_zero_of_re_pos (hs_re z hz)
    have hs_cont : ContinuousOn s K :=
      (continuous_neg.continuousOn).cpow_const fun z hz ↦ hK_slit hz
    have hφ_cont : ContinuousOn φ K :=
      (continuousOn_const.sub hs_cont).div (continuousOn_const.add hs_cont) h1s_ne
    obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne hφ_cont.norm
    have hq_eq : q = ‖φ z₀‖ := by
      refine le_antisymm ?_ ?_
      · exact supNormOn_le (fun z hz ↦ hz₀max hz) (norm_nonneg _)
      · exact norm_le_supNormOn hK hφ_cont hz₀K
    have hq_lt : q < 1 := by
      rw [hq_eq]
      exact norm_one_sub_div_one_add_lt_one_of_re_pos (hs_re z₀ hz₀K)
    have hq_nonneg : 0 ≤ q := supNormOn_nonneg K φ
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    let M_s : ℝ := supNormOn K s
    let C₀ : ℝ := max (2 * M_s / (1 - q)) 1
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨hq_lt, C₀, hC₀_pos, fun n ↦ ?_⟩
    let P : ℂ[X] := (sqrtPadeNum n).comp (-X)
    let Q : ℂ[X] := (sqrtPadeDen n).comp (-X)
    have hnegX_deg : (-X : ℂ[X]).natDegree ≤ 1 := by
      rw [natDegree_neg, natDegree_X]
    have hP_deg : P.natDegree ≤ n :=
      natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hnegX_deg).trans (by
        rw [mul_one]; exact natDegree_sqrtPadeNum_le n))
    have hQ_deg : Q.natDegree ≤ n :=
      natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hnegX_deg).trans (by
        rw [mul_one]; exact natDegree_sqrtPadeDen_le n))
    have hQ_eval : ∀ z, Q.eval z = (sqrtPadeDen n).eval (-z) := fun z ↦ by
      simp [Q, eval_comp]
    have hP_eval : ∀ z, P.eval z = (sqrtPadeNum n).eval (-z) := fun z ↦ by
      simp [P, eval_comp]
    have hQ0 : Q ≠ 0 := by
      intro h0
      have hev := eval_zero_sqrtPadeDen n
      have h00 : Q.eval 0 = 0 := by rw [h0, eval_zero]
      rw [hQ_eval, neg_zero, hev] at h00
      exact one_ne_zero h00
    have hQK : ∀ z ∈ K, Q.eval z ≠ 0 := fun z hz ↦ by
      rw [hQ_eval, ← hs_sq z]
      exact eval_sqrtPadeDen_sq_ne_zero_of_re_pos n (hs_re z hz)
    have hbound : supNormOn K (fun z ↦ (-z) ^ (1 / 2 : ℂ) - P.eval z / Q.eval z) ≤
        C₀ * q ^ (2 * n) := by
      refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hC₀_pos.le (pow_nonneg hq_nonneg _))
      have hdiff : (-z) ^ (1 / 2 : ℂ) - P.eval z / Q.eval z =
          2 * s z * (φ z) ^ (2 * n) / (1 + (φ z) ^ (2 * n)) := by
        change s z - P.eval z / Q.eval z = _
        rw [hP_eval, hQ_eval, ← hs_sq z]
        exact sub_sqrtPade_eq_of_re_pos n (hs_re z hz)
      rw [hdiff, norm_div]
      have hφ_le : ‖φ z‖ ≤ q := norm_le_supNormOn hK hφ_cont hz
      have hpow_le : ‖(φ z) ^ (2 * n)‖ ≤ q ^ (2 * n) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hφ_le (2 * n)
      have hden_lb : 1 - q ≤ ‖1 + (φ z) ^ (2 * n)‖ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [mul_zero, pow_zero]
          have htwo : ‖(2 : ℂ)‖ = 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
            norm_num
          rw [show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, htwo]
          linarith
        · have hpow_q : ‖(φ z) ^ (2 * n)‖ ≤ q := by
            refine hpow_le.trans ?_
            exact pow_le_of_le_one hq_nonneg hq_lt.le (by omega)
          have htri : (1 : ℝ) ≤ ‖1 + (φ z) ^ (2 * n)‖ + ‖(φ z) ^ (2 * n)‖ := by
            calc
              (1 : ℝ) = ‖(1 + (φ z) ^ (2 * n)) - (φ z) ^ (2 * n)‖ := by
                rw [add_sub_cancel_right, norm_one]
              _ ≤ ‖1 + (φ z) ^ (2 * n)‖ + ‖(φ z) ^ (2 * n)‖ := norm_sub_le _ _
          linarith
      have hs_le : ‖s z‖ ≤ M_s := norm_le_supNormOn hK hs_cont hz
      have hnum_le : ‖2 * s z * (φ z) ^ (2 * n)‖ ≤ 2 * M_s * q ^ (2 * n) := by
        rw [norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
        calc
          2 * ‖s z‖ * ‖(φ z) ^ (2 * n)‖ ≤ 2 * M_s * ‖(φ z) ^ (2 * n)‖ := by gcongr
          _ ≤ 2 * M_s * q ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) (supNormOn_nonneg K s))
      have hnum_nn : 0 ≤ 2 * M_s * q ^ (2 * n) :=
        mul_nonneg (mul_nonneg (by norm_num) (supNormOn_nonneg K s)) (pow_nonneg hq_nonneg _)
      calc
        ‖2 * s z * (φ z) ^ (2 * n)‖ / ‖1 + (φ z) ^ (2 * n)‖
            ≤ (2 * M_s * q ^ (2 * n)) / (1 - q) :=
          div_le_div₀ hnum_nn hnum_le h1q_pos hden_lb
        _ = (2 * M_s / (1 - q)) * q ^ (2 * n) := by ring
        _ ≤ C₀ * q ^ (2 * n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq_nonneg _)
    exact (ratBestError_le_of_rat P Q hP_deg hQ_deg hQ0 hQK).trans hbound

end SqrtPade

/-! ### 4. Concrete Branch-Point Witness -/

section ConcreteWitness

private lemma eqOn_of_sq_eq_on_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hg : ContinuousOn g (closedBall c r))
    (hsq : ∀ z ∈ closedBall c r, f z ^ 2 = g z ^ 2 ∧ g z ≠ 0) (hc : f c = g c) :
    EqOn f g (closedBall c r) := by
  let h : ℂ → ℂ := fun z ↦ f z / g z
  have hh : ContinuousOn h (closedBall c r) := hf.div hg fun z hz ↦ (hsq z hz).2
  have hT : IsPreconnected (h '' closedBall c r) :=
    (convex_closedBall c r).isPreconnected.image h hh
  have hsq1 : ∀ z ∈ closedBall c r, h z = 1 ∨ h z = -1 := fun z hz ↦ by
    have h2 : h z ^ 2 = 1 := by
      dsimp [h]
      rw [div_pow, (hsq z hz).1, div_self (pow_ne_zero 2 (hsq z hz).2)]
    exact sq_eq_one_iff.mp h2
  have hsub : h '' closedBall c r ⊆ ball (1 : ℂ) 1 ∪ ball (-1 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hsq1 z hz with h1 | h1 <;> rw [h1]
    · exact Or.inl (mem_ball_self one_pos)
    · exact Or.inr (mem_ball_self one_pos)
  have hdisj : Disjoint (ball (1 : ℂ) 1) (ball (-1 : ℂ) 1) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rw [mem_ball, dist_eq_norm] at hx1 hx2
    have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖x - 1‖ + ‖x - (-1 : ℂ)‖ := by
      rw [add_comm]
      simpa using norm_sub_le (x - (-1 : ℂ)) (x - 1)
    have hnorm2 : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
      rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    linarith
  have hne : ((h '' closedBall c r) ∩ ball (1 : ℂ) 1).Nonempty := by
    refine ⟨1, ⟨c, mem_closedBall_self hr, ?_⟩, mem_ball_self one_pos⟩
    dsimp [h]
    rw [hc, div_self (hsq c (mem_closedBall_self hr)).2]
  have hball1 : h '' closedBall c r ⊆ ball (1 : ℂ) 1 :=
    hT.subset_left_of_subset_union isOpen_ball isOpen_ball hdisj hsub hne
  intro z hz
  have hz_ball : h z ∈ ball (1 : ℂ) 1 := hball1 ⟨z, hz, rfl⟩
  rcases hsq1 z hz with h1 | hm1
  · exact (div_eq_one_iff_eq (hsq z hz).2).mp h1
  · rw [hm1, mem_ball, dist_eq_norm] at hz_ball
    have hnorm2 : ‖(-1 : ℂ) - 1‖ = 2 := by
      rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    linarith

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
  rw [hhalf]
  exact cpow_ofNat_inv_pow z 2

private lemma half_cpow_half_eq_inv_sqrt_two :
    (1 / 2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
  have h_ofReal : ((1 / 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
      (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := (ofReal_cpow (by norm_num) _).symm
  have h_real : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  rw [h_real, ofReal_inv] at h_ofReal
  simpa using h_ofReal

private lemma exp_pi_div_four_sub_one_norm_lt :
    ‖exp ((Real.pi / 4 : ℝ) * I) - 1‖ < 4 / 5 := by
  have hω_rect : exp ((Real.pi / 4 : ℝ) * I) =
      (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq_lt : ‖exp ((Real.pi / 4 : ℝ) * I) - 1‖ ^ 2 < (4 / 5 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hω_rect]
    simp only [Complex.normSq_apply, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, sub_zero, add_zero, one_re, sub_im, add_im, mul_im, mul_one, zero_add,
      one_im]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsqrt_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt

private noncomputable def sqrtChainCenter (j : ℕ) : ℂ :=
  (1 / 2 : ℂ) * exp ((Real.pi / 4 : ℝ) * I) ^ j

private noncomputable def sqrtChainBranch (k : Fin 10) (z : ℂ) : ℂ :=
  if k = 0 then (3 / 2 - z) ^ (1 / 2 : ℂ)
  else (Real.sqrt 2 : ℂ)⁻¹ * exp ((Real.pi / 8 : ℝ) * I) ^ (k.val - 1) *
    ((3 / 2 - z) / sqrtChainCenter (k.val - 1)) ^ (1 / 2 : ℂ)

private lemma norm_sqrtChainCenter (j : ℕ) : ‖sqrtChainCenter j‖ = 1 / 2 := by
  dsimp [sqrtChainCenter]
  rw [norm_mul, norm_pow, norm_exp_ofReal_mul_I, one_pow, mul_one,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

private lemma sqrtChainCenter_ne_zero (j : ℕ) : sqrtChainCenter j ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_sqrtChainCenter]; norm_num)

private lemma norm_sqrtChainCenter_step (j : ℕ) :
    ‖sqrtChainCenter (j + 1) - sqrtChainCenter j‖ < 2 / 5 := by
  have hfac : sqrtChainCenter (j + 1) - sqrtChainCenter j =
      sqrtChainCenter j * (exp ((Real.pi / 4 : ℝ) * I) - 1) := by
    dsimp [sqrtChainCenter]; rw [pow_succ]; ring
  rw [hfac, norm_mul, norm_sqrtChainCenter j]
  linarith [exp_pi_div_four_sub_one_norm_lt]

private lemma sqrtChainBranch_sq (k : Fin 10) (z : ℂ) :
    sqrtChainBranch k z ^ 2 = 3 / 2 - z := by
  by_cases hk : k = 0
  · simp [sqrtChainBranch, hk]
  · dsimp [sqrtChainBranch]
    rw [ite_eq_right hk, mul_pow, mul_pow, cpow_half_sq]
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← ofReal_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hζ_sq : exp ((Real.pi / 8 : ℝ) * I) ^ 2 = exp ((Real.pi / 4 : ℝ) * I) := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    have hpow_swap : (exp ((Real.pi / 8 : ℝ) * I) ^ (k.val - 1)) ^ 2 =
        exp ((Real.pi / 4 : ℝ) * I) ^ (k.val - 1) := by
      rw [← pow_mul, mul_comm (k.val - 1) 2, pow_mul, hζ_sq]
    have hω_ne : exp ((Real.pi / 4 : ℝ) * I) ^ (k.val - 1) ≠ 0 :=
      pow_ne_zero _ (exp_ne_zero _)
    rw [hsq2, hpow_swap]
    dsimp [sqrtChainCenter]
    field_simp [hω_ne]

private noncomputable def sqrtChainW (k : Fin 10) : ℂ :=
  if k = 0 then 0 else (3 / 2 : ℂ) - sqrtChainCenter (k.val - 1)

private noncomputable def sqrtChainDelta (k : Fin 10) : ℝ :=
  if k = 0 then 1 else 1 / 20

private noncomputable def sqrtChainMid (k : Fin 10) : ℝ :=
  if k = 0 then 11 / 8 else 9 / 20

private noncomputable def sqrtChainDisk (k : Fin 10) : ℝ :=
  if k = 0 then 23 / 16 else 19 / 40

private lemma sqrtChain_radii (k : Fin 10) :
    0 < sqrtChainDelta k ∧ sqrtChainDelta k < sqrtChainMid k ∧
      sqrtChainMid k < sqrtChainDisk k := by
  by_cases hk : k = 0 <;> simp [sqrtChainDelta, sqrtChainMid, sqrtChainDisk, hk] <;> norm_num

private lemma sqrtChain_slit (k : Fin 10) {z : ℂ} (hz : z ∈ ball (sqrtChainW k) (sqrtChainDisk k)) :
    (k = 0 → (3 / 2 - z) ∈ slitPlane) ∧
    (k ≠ 0 → (3 / 2 - z) / sqrtChainCenter (k.val - 1) ∈ slitPlane) := by
  constructor
  · intro hk
    rw [mem_ball_iff_norm] at hz
    have hz' : ‖z‖ < 23 / 16 := by simpa [sqrtChainW, sqrtChainDisk, hk] using hz
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have hre : z.re ≤ ‖z‖ := re_le_norm z
    have h32 : ((3 / 2 : ℂ) - z).re = 3 / 2 - z.re := by simp
    linarith
  · intro hk
    rw [mem_ball_iff_norm] at hz
    have hz' : ‖(3 / 2 - z) - sqrtChainCenter (k.val - 1)‖ < 19 / 40 := by
      have h : ‖z - ((3 / 2 : ℂ) - sqrtChainCenter (k.val - 1))‖ < 19 / 40 := by
        simpa [sqrtChainW, sqrtChainDisk, hk] using hz
      rwa [show z - ((3 / 2 : ℂ) - sqrtChainCenter (k.val - 1)) =
          -((3 / 2 - z) - sqrtChainCenter (k.val - 1)) by ring, norm_neg] at h
    have hlt_norm : ‖(3 / 2 - z) - sqrtChainCenter (k.val - 1)‖ <
        ‖sqrtChainCenter (k.val - 1)‖ := by
      rw [norm_sqrtChainCenter]; linarith
    have hdiv_eq : (3 / 2 - z) / sqrtChainCenter (k.val - 1) =
        1 + ((3 / 2 - z) - sqrtChainCenter (k.val - 1)) / sqrtChainCenter (k.val - 1) := by
      field_simp [sqrtChainCenter_ne_zero (k.val - 1)]
      ring
    rw [hdiv_eq]
    exact TauCeti.one_add_div_mem_slitPlane hlt_norm

private lemma sqrtChain_diff (k : Fin 10) :
    DifferentiableOn ℂ (sqrtChainBranch k) (ball (sqrtChainW k) (sqrtChainDisk k)) := by
  by_cases hk : k = 0
  · exact ((differentiableOn_const (3 / 2 : ℂ) |>.sub differentiableOn_id).cpow_const
      (c := (1 / 2 : ℂ)) fun z hz ↦ (sqrtChain_slit k hz).1 hk).congr
      fun z _ ↦ by simp [sqrtChainBranch, hk]
  · have hfc : DifferentiableOn ℂ
        (fun z : ℂ ↦ (Real.sqrt 2 : ℂ)⁻¹ * exp ((Real.pi / 8 : ℝ) * I) ^ (k.val - 1) *
          ((3 / 2 - z) / sqrtChainCenter (k.val - 1)) ^ (1 / 2 : ℂ))
        (ball (sqrtChainW k) (sqrtChainDisk k)) :=
      (((differentiableOn_const (3 / 2 : ℂ) |>.sub differentiableOn_id).div_const
        (sqrtChainCenter (k.val - 1))).cpow_const (c := (1 / 2 : ℂ)) fun z hz ↦
        (sqrtChain_slit k hz).2 hk).const_mul _
    exact hfc.congr fun z _ ↦ by simp [sqrtChainBranch, hk]

private lemma sqrtChain_step_sub (k : Fin 9) :
    closedBall (sqrtChainW k.succ) (sqrtChainDelta k.succ) ⊆
      ball (sqrtChainW k.castSucc) (sqrtChainMid k.castSucc) := by
  intro z hz
  rw [mem_closedBall_iff_norm] at hz
  rw [mem_ball_iff_norm]
  by_cases hk : k = 0
  · have hk1 : k.succ ≠ 0 := Fin.succ_ne_zero k
    have hk0 : k.castSucc = 0 := by simp [hk]
    have hc0 : sqrtChainCenter (k.succ.val - 1) = 1 / 2 := by simp [hk, sqrtChainCenter]
    have hz1 : ‖z - 1‖ ≤ 1 / 20 := by
      have h := hz
      simp only [sqrtChainW, sqrtChainDelta, hk1, ↓reduceIte, hc0] at h
      rwa [show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num] at h
    simp only [sqrtChainW, sqrtChainMid, hk0, ↓reduceIte, sub_zero]
    have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) 1
    rw [norm_one] at htri
    linarith
  · have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
    have hcast_ne : k.castSucc ≠ 0 := by
      intro heq; apply hk; exact Fin.ext (by simpa using congrArg Fin.val heq)
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    have hsucc_sub : k.succ.val - 1 = k.val := by simp
    have hcast_sub : k.castSucc.val - 1 = k.val - 1 := by simp
    have hz_succ : ‖z - ((3 / 2 : ℂ) - sqrtChainCenter k.val)‖ ≤ 1 / 20 := by
      simpa [sqrtChainW, sqrtChainDelta, hsucc_ne, hsucc_sub] using hz
    simp only [sqrtChainW, sqrtChainMid, hcast_ne, ↓reduceIte, hcast_sub]
    have htri : ‖z - ((3 / 2 : ℂ) - sqrtChainCenter (k.val - 1))‖ ≤
        ‖z - ((3 / 2 : ℂ) - sqrtChainCenter k.val)‖ +
          ‖sqrtChainCenter k.val - sqrtChainCenter (k.val - 1)‖ := by
      have heq : z - ((3 / 2 : ℂ) - sqrtChainCenter (k.val - 1)) =
          (z - ((3 / 2 : ℂ) - sqrtChainCenter k.val)) -
            (sqrtChainCenter k.val - sqrtChainCenter (k.val - 1)) := by ring
      rw [heq]
      exact norm_sub_le _ _
    have hstep_k := norm_sqrtChainCenter_step (k.val - 1)
    rw [show (k.val - 1) + 1 = k.val by omega] at hstep_k
    linarith

private lemma sqrtChain_step_eq (k : Fin 9) :
    EqOn (sqrtChainBranch k.succ) (sqrtChainBranch k.castSucc)
      (closedBall (sqrtChainW k.succ) (sqrtChainDelta k.succ)) := by
  let ζ : ℂ := exp ((Real.pi / 8 : ℝ) * I)
  let ω : ℂ := exp ((Real.pi / 4 : ℝ) * I)
  have hω_half : ω ^ (1 / 2 : ℂ) = ζ := by
    rw [cpow_def_of_ne_zero (exp_ne_zero _)]
    have hlog : log ω = ((Real.pi / 4 : ℝ) * I) := by
      dsimp [ω]
      refine log_exp ?_ ?_ <;>
        · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
          linarith [Real.pi_pos]
    rw [hlog]
    dsimp [ζ]
    congr 1; push_cast; ring
  have hcb_sub_succ : closedBall (sqrtChainW k.succ) (sqrtChainDelta k.succ) ⊆
      ball (sqrtChainW k.succ) (sqrtChainDisk k.succ) :=
    closedBall_subset_ball ((sqrtChain_radii k.succ).2.1.trans (sqrtChain_radii k.succ).2.2)
  have hcb_sub_cast : closedBall (sqrtChainW k.succ) (sqrtChainDelta k.succ) ⊆
      ball (sqrtChainW k.castSucc) (sqrtChainDisk k.castSucc) :=
    (sqrtChain_step_sub k).trans (ball_subset_ball (sqrtChain_radii k.castSucc).2.2.le)
  have hsq_on : ∀ z ∈ closedBall (sqrtChainW k.succ) (sqrtChainDelta k.succ),
      sqrtChainBranch k.succ z ^ 2 = sqrtChainBranch k.castSucc z ^ 2 ∧
        sqrtChainBranch k.castSucc z ≠ 0 := by
    intro z hz
    have h32_ne : 3 / 2 - z ≠ 0 := by
      have hmem := hcb_sub_succ hz
      by_cases hk1 : k.succ = 0
      · exact slitPlane_ne_zero ((sqrtChain_slit k.succ hmem).1 hk1)
      · exact (div_ne_zero_iff.mp (slitPlane_ne_zero ((sqrtChain_slit k.succ hmem).2 hk1))).1
    have hg_ne : sqrtChainBranch k.castSucc z ≠ 0 := by
      intro h0
      have h2 := sqrtChainBranch_sq k.castSucc z
      rw [h0, zero_pow two_ne_zero] at h2
      exact h32_ne h2.symm
    exact ⟨(sqrtChainBranch_sq k.succ z).trans (sqrtChainBranch_sq k.castSucc z).symm, hg_ne⟩
  have hcenter :
      sqrtChainBranch k.succ (sqrtChainW k.succ) =
        sqrtChainBranch k.castSucc (sqrtChainW k.succ) := by
    by_cases hk : k = 0
    · have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
      have hcast_eq : k.castSucc = 0 := by simp [hk]
      have hsucc_sub : k.succ.val - 1 = 0 := by simp [hk]
      have hw_val : sqrtChainW k.succ = 1 := by
        simp only [sqrtChainW, hsucc_ne, ↓reduceIte, hsucc_sub, sqrtChainCenter, pow_zero, mul_one]
        norm_num
      rw [hw_val]
      simp only [sqrtChainBranch, hsucc_ne, hcast_eq, ↓reduceIte, hsucc_sub, pow_zero, mul_one,
        show (3 / 2 : ℂ) - 1 = (1 / 2 : ℂ) by norm_num,
        show sqrtChainCenter 0 = (1 / 2 : ℂ) by simp [sqrtChainCenter],
        div_self (by norm_num : (1 / 2 : ℂ) ≠ 0), one_cpow, mul_one,
        half_cpow_half_eq_inv_sqrt_two]
    · have hsucc_ne : k.succ ≠ 0 := Fin.succ_ne_zero k
      have hcast_ne : k.castSucc ≠ 0 := by
        intro heq; apply hk; exact Fin.ext (by simpa using congrArg Fin.val heq)
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
      have hsucc_sub : k.succ.val - 1 = k.val := by simp
      have hcast_sub : k.castSucc.val - 1 = k.val - 1 := by simp
      have hw_val : sqrtChainW k.succ = (3 / 2 : ℂ) - sqrtChainCenter k.val := by
        simp [sqrtChainW, hsucc_ne]
      have h32_sub : (3 / 2 : ℂ) - sqrtChainW k.succ = sqrtChainCenter k.val := by
        rw [hw_val]; ring
      have hk_sub : (k.val - 1) + 1 = k.val := by omega
      have hdiv_c : sqrtChainCenter k.val / sqrtChainCenter (k.val - 1) = ω := by
        dsimp [sqrtChainCenter, ω]
        conv_lhs => lhs; rw [← hk_sub, pow_succ]
        field_simp
      dsimp [sqrtChainBranch]
      rw [ite_eq_right hcast_ne, h32_sub,
        div_self (sqrtChainCenter_ne_zero k.val), one_cpow, mul_one, hdiv_c]
      change (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ k.val =
        (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ (k.val - 1) * (ω ^ (1 / 2 : ℂ))
      rw [hω_half]
      conv_lhs => rw [← hk_sub, pow_succ]
      rw [mul_assoc]
  exact eqOn_of_sq_eq_on_closedBall (sqrtChain_radii k.succ).1.le
    ((sqrtChain_diff k.succ).continuousOn.mono hcb_sub_succ)
    ((sqrtChain_diff k.castSucc).continuousOn.mono hcb_sub_cast) hsq_on hcenter

/-- Concrete non-superexponentiality witness on $\overline{B(0, 1)}$: the type-$(n, n)$ rational
minimax errors of $z \mapsto (3 / 2 - z)^{1 / 2}$ on `closedBall (0 : ℂ) 1` cannot decay
superexponentially, witnessed by a 10-disk monodromy chain encircling the branch point $z = 3 / 2$.
-/
theorem not_superexp_ratBestError_sqrt_three_halves_sub :
    ¬ (∀ C > (1 : ℝ), ∃ M > (0 : ℝ),
      ∀ n : ℕ, ratBestError (closedBall (0 : ℂ) 1) n (fun z ↦ (3 / 2 - z) ^ (1 / 2 : ℂ)) ≤
        M * C ^ (-(n : ℤ))) := by
  let ζ : ℂ := exp ((Real.pi / 8 : ℝ) * I)
  let ω : ℂ := exp ((Real.pi / 4 : ℝ) * I)
  have hζ_8 : ζ ^ 8 = -1 := by
    dsimp [ζ]
    rw [← exp_natCast_mul]
    calc
      exp ((8 : ℂ) * (↑(Real.pi / 8) * I)) = exp (Real.pi * I) := by congr 1; push_cast; ring
      _ = -1 := exp_pi_mul_I
  have hω_8 : ω ^ 8 = 1 := by
    have hζ_sq : ζ ^ 2 = ω := by dsimp [ζ, ω]; rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [← hζ_sq, ← pow_mul, show 2 * 8 = 8 * 2 by rfl, pow_mul, hζ_8]
    norm_num
  have hK_compact : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hD0K : closedBall (sqrtChainW 0) (sqrtChainDelta 0) ⊆ closedBall (0 : ℂ) 1 := by
    simp [sqrtChainW, sqrtChainDelta]
  have hfK_eq : EqOn (fun z ↦ (3 / 2 - z) ^ (1 / 2 : ℂ)) (sqrtChainBranch 0)
      (closedBall (0 : ℂ) 1) := fun z _ ↦ by simp [sqrtChainBranch]
  have hK_ball0 : closedBall (0 : ℂ) 1 ⊆ ball (sqrtChainW 0) (sqrtChainDisk 0) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    simp only [sqrtChainW, sqrtChainDisk, ↓reduceIte, mem_ball_zero_iff]
    linarith
  have hfK_cont : ContinuousOn (fun z ↦ (3 / 2 - z) ^ (1 / 2 : ℂ)) (closedBall (0 : ℂ) 1) :=
    ((sqrtChain_diff 0).continuousOn.mono hK_ball0).congr fun z hz ↦ (hfK_eq hz).symm
  have hfK_bdd : BddAbove ((fun z ↦ ‖(3 / 2 - z) ^ (1 / 2 : ℂ)‖) '' closedBall (0 : ℂ) 1) :=
    (hK_compact.image_of_continuousOn hfK_cont.norm).bddAbove
  have hc8 : sqrtChainCenter 8 = 1 / 2 := by
    dsimp [sqrtChainCenter]; change (1 / 2 : ℂ) * ω ^ 8 = 1 / 2; rw [hω_8, mul_one]
  have hz_star_sub : closedBall (1 : ℂ) (1 / 20) ⊆
      ball (sqrtChainW 0) (sqrtChainMid 0) ∩
        ball (sqrtChainW (Fin.last 9)) (sqrtChainMid (Fin.last 9)) := by
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have hw9 : sqrtChainW (Fin.last 9) = 1 := by
      dsimp [sqrtChainW]
      rw [hc8]
      norm_num
    have hrm9 : sqrtChainMid (Fin.last 9) = 9 / 20 := by simp [sqrtChainMid]
    refine ⟨?_, ?_⟩
    · simp only [sqrtChainW, sqrtChainMid, ↓reduceIte, mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (z - 1) 1
      rw [norm_one] at htri
      linarith
    · rw [hw9, hrm9, mem_ball_iff_norm]
      linarith
  have hz_star_ne : sqrtChainBranch 0 1 ≠ sqrtChainBranch (Fin.last 9) 1 := by
    have h0 : sqrtChainBranch 0 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp only [sqrtChainBranch, ↓reduceIte, show (3 / 2 : ℂ) - 1 = (1 / 2 : ℂ) by norm_num,
        half_cpow_half_eq_inv_sqrt_two]
    have h9 : sqrtChainBranch (Fin.last 9) 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
      dsimp [sqrtChainBranch]
      rw [hc8, show (3 / 2 : ℂ) - 1 = (1 / 2 : ℂ) by norm_num,
        div_self (by norm_num : (1 / 2 : ℂ) ≠ 0), one_cpow, mul_one]
      change (Real.sqrt 2 : ℂ)⁻¹ * ζ ^ 8 = -(Real.sqrt 2 : ℂ)⁻¹
      rw [hζ_8]
      ring
    rw [h0, h9]
    intro heq
    have h_zero : (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      linear_combination heq
    exact (inv_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')) h_zero
  exact not_superexp_ratBestError_of_branch_chain sqrtChainW sqrtChainDelta sqrtChainMid
    sqrtChainDisk sqrtChainBranch sqrtChain_radii sqrtChain_diff sqrtChain_step_sub
    sqrtChain_step_eq hK_compact hD0K hfK_eq hfK_bdd (by norm_num) hz_star_sub hz_star_ne

end ConcreteWitness

end Complex
