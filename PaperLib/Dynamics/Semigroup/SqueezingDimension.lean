module

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Semigroup.PrecompactPseudometric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite-Dimensional Squeezing and Explicit Upper Box-Counting Dimension Bounds

This module develops the finite-dimensional squeezing (quasi-stability) theorem for explicit upper
bounds on the upper box-counting dimension (`Metric.realUpperBoxDim`, `Metric.eUpperBoxDim`, and
`Metric.HasFiniteUpperBoxDim`) of compact subsets $K \subseteq S_*(K)$ and $\omega$-limit relative
global attractors $\omega(X)$ of continuous semiflows on complete metric spaces.

## Main declarations

* `Dynamics.Semigroup.squeezingDimBound`, `Dynamics.Semigroup.squeezingDimBound_nonneg`,
  `Dynamics.Semigroup.squeezingDimBound_pos`: explicit squeezing box-dimension bound
  $D_{\mathrm{sqz}}(d, \theta, L) = d \cdot
  \frac{\log(1 + 8L / (1 - \theta))}{-\log((1 + \theta)/2)}$.
* `Dynamics.Semigroup.packingNumber_closedBall_le_pow_finrank`,
  `Dynamics.Semigroup.hasDiamCover_mul_of_squeezing`,
  `Dynamics.Semigroup.hasDiamCover_pow_of_squeezing`,
  `Dynamics.Semigroup.exists_hasDiamCover_rpow_of_squeezing`: Haar volume-packing bound on closed
  balls in finite-dimensional real normed spaces and iterative diameter-cover refinement.
* `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_squeezing`,
  `Dynamics.Semigroup.eUpperBoxDim_le_squeezingDimBound`,
  `Dynamics.Semigroup.upperBoxDim_le_squeezingDimBound`,
  `Dynamics.Semigroup.hasFiniteUpperBoxDim_omegaLimit_of_squeezing`,
  `Dynamics.Semigroup.upperBoxDim_omegaLimit_le_of_squeezing`: finite upper box-counting dimension
  and explicit dimension bounds on compact squeezed sets and relative global attractors $\omega(X)$.
* `Dynamics.Semigroup.hasFiniteUpperBoxDim_Icc_zero_one_squeezing`,
  `Dynamics.Semigroup.one_le_squeezingDimBound_one_zero_one`: concrete positive-dimensional
  witnesses on $[0, 1] \subseteq \mathbb{R}$.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Explicit squeezing box-dimension bound -/

section SqueezingDimBound

open Set

/-- Closed-form upper bound on the upper box-counting dimension produced by the finite-dimensional
squeezing inequality with rank $d$, contraction factor $\theta \in [0, 1)$, and Lipschitz constant
$L \ge 0$. -/
noncomputable def squeezingDimBound (d : ℕ) (θ L : ℝ) : ℝ :=
  (d : ℝ) * (Real.log (1 + 8 * L / (1 - θ)) / -Real.log ((1 + θ) / 2))

/-- Function-level definitional equality for `Dynamics.Semigroup.squeezingDimBound`. -/
lemma squeezingDimBound_def :
    squeezingDimBound = fun (d : ℕ) (θ L : ℝ) ↦
      (d : ℝ) * (Real.log (1 + 8 * L / (1 - θ)) / -Real.log ((1 + θ) / 2)) :=
  rfl

/-- Pointwise closed-form formula for `Dynamics.Semigroup.squeezingDimBound`. -/
@[simp, grind =]
lemma squeezingDimBound_apply (d : ℕ) (θ L : ℝ) :
    squeezingDimBound d θ L =
      (d : ℝ) * (Real.log (1 + 8 * L / (1 - θ)) / -Real.log ((1 + θ) / 2)) :=
  rfl

/-- At rank $d = 0$, `Dynamics.Semigroup.squeezingDimBound` vanishes identically. -/
lemma squeezingDimBound_zero_left (θ L : ℝ) : squeezingDimBound 0 θ L = 0 := by
  simp

/-- For $\theta \in [0, 1)$ and $L \ge 0$, `Dynamics.Semigroup.squeezingDimBound` is nonnegative. -/
lemma squeezingDimBound_nonneg {d : ℕ} {θ L : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hL : 0 ≤ L) :
    0 ≤ squeezingDimBound d θ L := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h_num : 0 ≤ Real.log (1 + 8 * L / (1 - θ)) :=
    Real.log_nonneg (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hL) h1θ.le])
  have h_den : 0 < -Real.log ((1 + θ) / 2) :=
    neg_pos.mpr (Real.log_neg (by linarith [hθ.1]) (by linarith [hθ.2]))
  exact mul_nonneg (Nat.cast_nonneg d) (div_nonneg h_num h_den.le)

/-- For $d > 0$, $\theta \in [0, 1)$, and $L > 0$, `Dynamics.Semigroup.squeezingDimBound` is
strictly positive. -/
lemma squeezingDimBound_pos {d : ℕ} {θ L : ℝ} (hd : 0 < d) (hθ : θ ∈ Ico (0 : ℝ) 1) (hL : 0 < L) :
    0 < squeezingDimBound d θ L := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h_num : 0 < Real.log (1 + 8 * L / (1 - θ)) :=
    Real.log_pos (by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hL) h1θ])
  have h_den : 0 < -Real.log ((1 + θ) / 2) :=
    neg_pos.mpr (Real.log_neg (by linarith [hθ.1]) (by linarith [hθ.2]))
  exact mul_pos (Nat.cast_pos.mpr hd) (div_pos h_num h_den)

end SqueezingDimBound

/-! ### Haar volume-packing bound on closed balls -/

section HaarBallPacking

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- In any finite-dimensional real normed space $F$, the $\delta$-packing number of
$\overline{B}_F(w_0, R)$ ($R \ge 0$, $\delta > 0$) satisfies
`((Metric.packingNumber δ.toNNReal (Metric.closedBall w₀ R)).toNat : ℝ) ≤
  (1 + 2 * R / δ) ^ Module.finrank ℝ F`. -/
lemma packingNumber_closedBall_le_pow_finrank (w₀ : F) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ((packingNumber δ.toNNReal (closedBall w₀ R)).toNat : ℝ) ≤
      (1 + 2 * R / δ) ^ Module.finrank ℝ F := by
  borelize F
  have htb : TotallyBounded (closedBall w₀ R) := (isCompact_closedBall w₀ R).totallyBounded
  rcases exists_finset_isSeparated_card_eq_packingNumber htb hδ with ⟨G, hG_sub, hG_sep, hcard⟩
  rw [← hcard]
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hrad : 0 < R + δ / 2 := by positivity
  let μ : Measure F := addHaar
  have hv₀0 : μ (ball (0 : F) 1) ≠ 0 := (measure_ball_pos μ (0 : F) zero_lt_one).ne'
  have hv₀top : μ (ball (0 : F) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (G : Set F).PairwiseDisjoint (fun y ↦ ball y (δ / 2)) := fun y hy z hz hyz ↦ by
    have hsep_yz : δ < dist y z := by
      have h : (δ.toNNReal : ℝ≥0∞) < edist y z := hG_sep hy hz hyz
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ hδ.le] at h
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hyz)).mp h
    exact ball_disjoint_ball (by linarith)
  have hsub : (⋃ y ∈ G, ball y (δ / 2)) ⊆ ball w₀ (R + δ / 2) := fun u hu ↦ by
    rcases mem_iUnion₂.mp hu with ⟨y, hyG, huy⟩
    rw [mem_ball] at huy ⊢
    linarith [dist_triangle u y w₀, mem_closedBall.mp (hG_sub hyG)]
  have hvol : (G.card : ℝ≥0∞) * (ENNReal.ofReal ((δ / 2) ^ Module.finrank ℝ F) * μ (ball 0 1)) ≤
      ENNReal.ofReal ((R + δ / 2) ^ Module.finrank ℝ F) * μ (ball 0 1) := by
    calc (G.card : ℝ≥0∞) * _ = ∑ y ∈ G, μ (ball y (δ / 2)) := by
          simp [addHaar_ball_of_pos μ _ hδ2]
      _ = μ (⋃ y ∈ G, ball y (δ / 2)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ μ (ball w₀ (R + δ / 2)) := measure_mono hsub
      _ = _ := addHaar_ball_of_pos μ w₀ hrad
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hv₀0 hv₀top, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have h_alg : 1 + 2 * R / δ = (R + δ / 2) / (δ / 2) := by field_simp [hδ.ne']; ring
  rw [h_alg, div_pow]
  exact (le_div_iff₀ (pow_pos hδ2 _)).mpr hvol

end HaarBallPacking

/-! ### Iterative cover refinement and box-counting dimension on pseudometric spaces -/

section PseudoMetricSqueezing

open Set Topology Bornology Metric

variable {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private lemma le_add_of_sq_le_mul_sq_add_sq {a b c θ₂ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1) (h_sq : a ^ 2 ≤ θ₂ * b ^ 2 + c ^ 2) :
    a ≤ Real.sqrt θ₂ * b + c := by
  have h_rhs : 0 ≤ Real.sqrt θ₂ * b + c := by positivity
  have h_sq' : a ^ 2 ≤ (Real.sqrt θ₂ * b + c) ^ 2 := by
    nlinarith [Real.sq_sqrt hθ₂.1, mul_nonneg (mul_nonneg (Real.sqrt_nonneg θ₂) hb) hc]
  exact (le_abs_self a).trans ((sq_le_sq.mp h_sq').trans_eq (abs_of_nonneg h_rhs))

/-- Under finite-dimensional squeezing, a diameter-$r$ cover of $K \subseteq S_*(K)$ by $n$ bounded
sets refines to a diameter-$((1 + \theta)/2) r$ cover of $K$ by
$n \lfloor (1 + 8L/(1 - \theta))^{\dim_{\mathbb{R}} F} \rfloor$ bounded sets. -/
lemma hasDiamCover_mul_of_squeezing {K : Set E} {S_star : E → E} (hK_sub : K ⊆ S_star '' K)
    {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : HasDiamCover r K n) :
    HasDiamCover (((1 + θ) / 2) * r) K (n * ⌊(1 + 8 * L / (1 - θ)) ^ Module.finrank ℝ F⌋₊) := by
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hdiam⟩
  let ε₀ : ℝ := (1 - θ) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith [hθ.2]
  let M : ℕ := ⌊(1 + 8 * L / (1 - θ)) ^ Module.finrank ℝ F⌋₊
  have hW_ex : ∀ i : Fin n, ∃ W : Fin M → Set F,
      Ψ '' (U i ∩ K) ⊆ ⋃ j, W j ∧ ∀ j, IsBounded (W j) ∧ Metric.diam (W j) ≤ ε₀ * r := fun i ↦ by
    rcases (U i ∩ K).eq_empty_or_nonempty with h_emp | ⟨z₀, hz₀U, hz₀K⟩
    · exact ⟨fun _ ↦ ∅, by simp [h_emp], fun _ ↦ ⟨isBounded_empty, by simp [(mul_pos hε₀ hr).le]⟩⟩
    · have h_sub_ball : Ψ '' (U i ∩ K) ⊆ closedBall (Ψ z₀) (L * r) := by
        rintro _ ⟨z, ⟨hzU, hzK⟩, rfl⟩
        rw [mem_closedBall, dist_eq_norm]
        exact (hΨ z hzK z₀ hz₀K).trans (mul_le_mul_of_nonneg_left
          ((Metric.dist_le_diam_of_mem (hdiam i).1 hzU hz₀U).trans (hdiam i).2) hL)
      have htb := (isCompact_closedBall (Ψ z₀) (L * r)).totallyBounded
      have h_δ : 0 < ε₀ * r / 2 := half_pos (mul_pos hε₀ hr)
      have h_cov_le : diamCoveringNumber (ε₀ * r) (closedBall (Ψ z₀) (L * r)) ≤ M := by
        have h1 : diamCoveringNumber (ε₀ * r) (closedBall (Ψ z₀) (L * r)) ≤
            (packingNumber (ε₀ * r / 2).toNNReal (closedBall (Ψ z₀) (L * r))).toNat := by
          have h_two : ε₀ * r = 2 * (ε₀ * r / 2) := by ring
          conv_lhs => rw [h_two]
          exact diamCoveringNumber_two_mul_le_packingNumber htb h_δ
        refine h1.trans (Nat.le_floor ?_)
        have h_pack := packingNumber_closedBall_le_pow_finrank (Ψ z₀) (mul_nonneg hL hr.le) h_δ
        have h_rat : 1 + 2 * (L * r) / (ε₀ * r / 2) = 1 + 8 * L / (1 - θ) := by
          dsimp [ε₀]
          field_simp [hr.ne', (sub_pos.mpr hθ.2).ne']
          ring
        rwa [h_rat] at h_pack
      rcases hasDiamCover_iff.mp
          ((hasDiamCover_diamCoveringNumber_of_totallyBounded htb (mul_pos hε₀ hr)).mono_set
            h_sub_ball) with ⟨V, hV_cov, hV_diam⟩
      refine ⟨fun j ↦ if hj : j.val < diamCoveringNumber (ε₀ * r) (closedBall (Ψ z₀) (L * r))
          then V ⟨j.val, hj⟩ else ∅, fun x hx ↦ ?_, fun j ↦ ?_⟩
      · rcases mem_iUnion.mp (hV_cov hx) with ⟨k, hk⟩
        exact mem_iUnion.mpr ⟨⟨k.val, k.isLt.trans_le h_cov_le⟩, by simp [k.isLt, hk]⟩
      · dsimp only
        split_ifs with hj
        · exact hV_diam ⟨j.val, hj⟩
        · exact ⟨isBounded_empty, by simp [(mul_pos hε₀ hr).le]⟩
  choose W hW_cov hW_diam using hW_ex
  let Q : Fin (n * M) → Set E := fun p ↦
    let ij := finProdFinEquiv.symm p
    S_star '' {z : E | z ∈ U ij.1 ∩ K ∧ Ψ z ∈ W ij.1 ij.2}
  rw [hasDiamCover_iff]
  refine ⟨Q, fun y hy ↦ ?_, fun p ↦ ?_⟩
  · rcases hK_sub hy with ⟨z, hzK, rfl⟩
    rcases mem_iUnion.mp (hU hzK) with ⟨i, hzU⟩
    rcases mem_iUnion.mp (hW_cov i ⟨z, ⟨hzU, hzK⟩, rfl⟩) with ⟨j, hΨz⟩
    refine mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Q]
    rw [Equiv.symm_apply_apply]
    exact ⟨z, ⟨⟨hzU, hzK⟩, hΨz⟩, rfl⟩
  · let ij := finProdFinEquiv.symm p
    have h_dist : ∀ a ∈ Q p, ∀ b ∈ Q p, dist a b ≤ ((1 + θ) / 2) * r := by
      rintro _ ⟨z₁, ⟨⟨hz₁U, hz₁K⟩, hΨ₁⟩, rfl⟩ _ ⟨z₂, ⟨⟨hz₂U, hz₂K⟩, hΨ₂⟩, rfl⟩
      have hd₁₂ := (Metric.dist_le_diam_of_mem (hdiam ij.1).1 hz₁U hz₂U).trans (hdiam ij.1).2
      have hΨ₁₂ : ‖Ψ z₁ - Ψ z₂‖ ≤ ε₀ * r := by
        rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem (hW_diam ij.1 ij.2).1 hΨ₁ hΨ₂).trans
          (hW_diam ij.1 ij.2).2
      dsimp [ε₀] at hΨ₁₂
      linarith [h_sqz z₁ hz₁K z₂ hz₂K, mul_le_mul_of_nonneg_left hd₁₂ hθ.1]
    exact ⟨Metric.isBounded_iff.mpr ⟨((1 + θ) / 2) * r, h_dist⟩,
      Metric.diam_le_of_forall_dist_le (mul_nonneg (by linarith [hθ.1]) hr.le) h_dist⟩

/-- Under finite-dimensional squeezing, for every $k \in \mathbb{N}$, a bounded set
$K \subseteq S_*(K)$ is covered by
$\lfloor (1 + 8L/(1 - \theta))^{\dim_{\mathbb{R}} F} \rfloor^k$ bounded sets of diameter at most
$((1 + \theta)/2)^k (\mathrm{diam}(K) + 1)$. -/
lemma hasDiamCover_pow_of_squeezing {K : Set E} (hK_bdd : IsBounded K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖)
    (k : ℕ) : HasDiamCover (((1 + θ) / 2) ^ k * (Metric.diam K + 1)) K
      (⌊(1 + 8 * L / (1 - θ)) ^ Module.finrank ℝ F⌋₊ ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, hasDiamCover_iff]
    exact ⟨fun _ ↦ K, fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
      fun _ ↦ ⟨hK_bdd, le_add_of_nonneg_right zero_le_one⟩⟩
  | succ k ih =>
    have h_pos : 0 < ((1 + θ) / 2) ^ k * (Metric.diam K + 1) :=
      mul_pos (pow_pos (by linarith [hθ.1]) k) (by linarith [Metric.diam_nonneg (s := K)])
    have h_step := hasDiamCover_mul_of_squeezing hK_sub hL hθ hΨ h_sqz h_pos ih
    have h_scale : ((1 + θ) / 2) ^ (k + 1) * (Metric.diam K + 1) =
        ((1 + θ) / 2) * (((1 + θ) / 2) ^ k * (Metric.diam K + 1)) := by ring
    rwa [h_scale, pow_succ]

/-- Power-law diameter-cover growth bound $m \le C r^{-D_{\mathrm{sqz}}}$ for small scales $r > 0$
on a bounded set $K \subseteq S_*(K)$ satisfying finite-dimensional squeezing. -/
lemma exists_hasDiamCover_rpow_of_squeezing {K : Set E} (hK_bdd : IsBounded K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m ∧
      (m : ℝ) ≤ C * r ^ (-squeezingDimBound (Module.finrank ℝ F) θ L) := by
  let d := Module.finrank ℝ F
  let σ : ℝ := (1 + θ) / 2
  have hσ0 : 0 < σ := by dsimp [σ]; linarith [hθ.1]
  have hσ1 : σ < 1 := by dsimp [σ]; linarith [hθ.2]
  have h_log_neg : Real.log σ < 0 := Real.log_neg hσ0 hσ1
  have h_nlog_pos : 0 < -Real.log σ := neg_pos.mpr h_log_neg
  let B : ℝ := (1 + 8 * L / (1 - θ)) ^ d
  have hB1 : 1 ≤ B := one_le_pow₀
    (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hL) (sub_pos.mpr hθ.2).le])
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  let M : ℕ := ⌊B⌋₊
  let s : ℝ := squeezingDimBound d θ L
  have hs_eq : Real.log B = s * (-Real.log σ) := by
    dsimp only [B, s, σ]
    rw [Real.log_pow, squeezingDimBound_apply, mul_assoc, div_mul_cancel₀ _ h_nlog_pos.ne']
  let R₀ : ℝ := Metric.diam K + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith [Metric.diam_nonneg (s := K)]
  refine ⟨B * R₀ ^ s, mul_pos hB_pos (Real.rpow_pos_of_pos hR₀ s), R₀, hR₀, fun r hr0 hrR₀ ↦ ?_⟩
  have h_ratio_pos : 0 < r / R₀ := div_pos hr0 hR₀
  let u : ℝ := -Real.log (r / R₀) / -Real.log σ
  have hu_pos : 0 < u :=
    div_pos (neg_pos.mpr (Real.log_neg h_ratio_pos ((div_lt_one hR₀).mpr hrR₀))) h_nlog_pos
  let k : ℕ := ⌊u⌋₊ + 1
  have hk_cast : (k : ℝ) = (⌊u⌋₊ : ℝ) + 1 := by simp [k]
  have hu_lt_k : u < (k : ℝ) := hk_cast ▸ Nat.lt_floor_add_one u
  have hk_le_u : (k : ℝ) ≤ u + 1 := by linarith [Nat.floor_le hu_pos.le]
  have h_scale_le : σ ^ k * R₀ ≤ r := by
    have h_log_lt : Real.log (σ ^ k) < Real.log (r / R₀) := by
      have h1 : -Real.log (r / R₀) < (k : ℝ) * -Real.log σ := (div_lt_iff₀ h_nlog_pos).mp hu_lt_k
      rw [Real.log_pow]
      linarith
    have h_pow_lt : σ ^ k < r / R₀ := by
      rw [← Real.exp_log (pow_pos hσ0 k), ← Real.exp_log h_ratio_pos]
      exact Real.exp_lt_exp.mpr h_log_lt
    exact ((lt_div_iff₀ hR₀).mp h_pow_lt).le
  refine ⟨M ^ k, (hasDiamCover_pow_of_squeezing hK_bdd hK_sub hL hθ hΨ h_sqz k).mono_scale
    h_scale_le, ?_⟩
  calc ((M ^ k : ℕ) : ℝ) = (M : ℝ) ^ k := Nat.cast_pow M k
    _ ≤ B ^ k := pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.floor_le hB_pos.le) k
    _ = Real.exp ((k : ℝ) * Real.log B) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm]
    _ ≤ Real.exp ((u + 1) * Real.log B) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le_u (Real.log_nonneg hB1))
    _ = (B * R₀ ^ s) * r ^ (-s) := by
        have h_exp : (u + 1) * Real.log B = Real.log B + Real.log R₀ * s + Real.log r * (-s) := by
          dsimp [u]
          rw [hs_eq, Real.log_div hr0.ne' hR₀.ne']
          field_simp [h_log_neg.ne]
          ring
        rw [h_exp, Real.exp_add, Real.exp_add, Real.exp_log hB_pos,
          ← Real.rpow_def_of_pos hR₀, ← Real.rpow_def_of_pos hr0]

/-- If a compact set $K \subseteq S_*(K)$ satisfies a contraction inequality up to an $L$-Lipschitz
map into a finite-dimensional real normed space $F$, then $K$ has finite upper box-counting
dimension (`Metric.HasFiniteUpperBoxDim`). -/
theorem hasFiniteUpperBoxDim_of_squeezing {K : Set E} (hK : IsCompact K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    HasFiniteUpperBoxDim K := by
  rcases exists_hasDiamCover_rpow_of_squeezing hK.isBounded hK_sub hL hθ hΨ h_sqz with
    ⟨C, hC, r₀, hr₀, h_cov⟩
  exact hasFiniteUpperBoxDim_of_hasDiamCover_rpow hC (squeezingDimBound_nonneg hθ hL) hr₀ h_cov

/-- Under a contraction factor $\theta \in [0, 1)$ up to an $L$-Lipschitz map $\Psi : E \to F$ into
a finite-dimensional real normed space $F$ on a compact set $K \subseteq S_*(K)$,
`Metric.eUpperBoxDim K` is bounded above by `Dynamics.Semigroup.squeezingDimBound` at
$d = \dim_{\mathbb{R}} F$. -/
theorem eUpperBoxDim_le_squeezingDimBound {K : Set E} (hK : IsCompact K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    eUpperBoxDim K ≤ (squeezingDimBound (Module.finrank ℝ F) θ L : EReal) := by
  rcases exists_hasDiamCover_rpow_of_squeezing hK.isBounded hK_sub hL hθ hΨ h_sqz with
    ⟨C, hC, r₀, hr₀, h_cov⟩
  exact eUpperBoxDim_le_of_hasDiamCover_rpow hC (squeezingDimBound_nonneg hθ hL) hr₀ h_cov

/-- If a compact set $K \subseteq S_*(K)$ satisfies a contraction inequality up to an $L$-Lipschitz
map into a finite-dimensional real normed space $F$, then `Metric.eUpperBoxDim K < ⊤`. -/
theorem eUpperBoxDim_lt_top_of_squeezing {K : Set E} (hK : IsCompact K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    eUpperBoxDim K < ⊤ :=
  (hasFiniteUpperBoxDim_of_squeezing hK hK_sub hL hθ hΨ h_sqz).eUpperBoxDim_lt_top

/-- Under finite-dimensional squeezing on a compact set $K \subseteq S_*(K)$,
`Metric.realUpperBoxDim K` is bounded above by `Dynamics.Semigroup.squeezingDimBound` at
$d = \dim_{\mathbb{R}} F$. -/
theorem upperBoxDim_le_squeezingDimBound {K : Set E} (hK : IsCompact K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    realUpperBoxDim K ≤ squeezingDimBound (Module.finrank ℝ F) θ L := by
  rcases exists_hasDiamCover_rpow_of_squeezing hK.isBounded hK_sub hL hθ hΨ h_sqz with
    ⟨C, hC, r₀, hr₀, h_cov⟩
  exact realUpperBoxDim_le_of_hasDiamCover_rpow hC (squeezingDimBound_nonneg hθ hL) hr₀ h_cov

/-- Under finite-dimensional squeezing on a compact set $K \subseteq S_*(K)$, coercing
`Metric.realUpperBoxDim K` to `EReal` recovers `Metric.eUpperBoxDim K` without $+\infty \mapsto 0$
truncation. -/
theorem coe_upperBoxDim_eq_eUpperBoxDim_of_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ : ℝ} (hL : 0 ≤ L)
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K, dist (S_star z₁) (S_star z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    (realUpperBoxDim K : EReal) = eUpperBoxDim K :=
  (hasFiniteUpperBoxDim_of_squeezing hK hK_sub hL hθ hΨ h_sqz).coe_realUpperBoxDim

/-- If a compact set $K \subseteq S_*(K)$ satisfies the squared squeezing inequality
$d(S_* z_1, S_* z_2)^2 \le \theta_2 d(z_1, z_2)^2 + \|\Psi z_1 - \Psi z_2\|^2$ with
$\theta_2 \in [0, 1)$ and $L$-Lipschitz $\Psi : E \to F$, then $K$ has finite upper box-counting
dimension. -/
theorem hasFiniteUpperBoxDim_of_sq_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ₂ : ℝ} (hL : 0 ≤ L)
    (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1) (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      dist (S_star z₁) (S_star z₂) ^ 2 ≤ θ₂ * dist z₁ z₂ ^ 2 + ‖Ψ z₁ - Ψ z₂‖ ^ 2) :
    HasFiniteUpperBoxDim K :=
  hasFiniteUpperBoxDim_of_squeezing hK hK_sub hL
    ⟨Real.sqrt_nonneg θ₂, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hθ₂.1 hθ₂.2⟩ hΨ
    fun z₁ hz₁ z₂ hz₂ ↦
      le_add_of_sq_le_mul_sq_add_sq dist_nonneg (norm_nonneg _) hθ₂ (h_sqz z₁ hz₁ z₂ hz₂)

/-- If a compact set $K \subseteq S_*(K)$ satisfies the squared squeezing inequality
$d(S_* z_1, S_* z_2)^2 \le \theta_2 d(z_1, z_2)^2 + \|\Psi z_1 - \Psi z_2\|^2$ with
$\theta_2 \in [0, 1)$ and $L$-Lipschitz $\Psi : E \to F$, then `Metric.eUpperBoxDim K < ⊤`. -/
theorem eUpperBoxDim_lt_top_of_sq_squeezing {K : Set E} (hK : IsCompact K)
    {S_star : E → E} (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ₂ : ℝ} (hL : 0 ≤ L)
    (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1) (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      dist (S_star z₁) (S_star z₂) ^ 2 ≤ θ₂ * dist z₁ z₂ ^ 2 + ‖Ψ z₁ - Ψ z₂‖ ^ 2) :
    eUpperBoxDim K < ⊤ :=
  (hasFiniteUpperBoxDim_of_sq_squeezing hK hK_sub hL hθ₂ hΨ h_sqz).eUpperBoxDim_lt_top

/-- If a compact set $K \subseteq S_*(K)$ satisfies the squared squeezing inequality with
$\theta_2 \in [0, 1)$ and $L$-Lipschitz $\Psi : E \to F$, then `Metric.realUpperBoxDim K` is bounded
above by $D_{\mathrm{sqz}}(\dim_{\mathbb{R}} F, \sqrt{\theta_2}, L)$. -/
theorem upperBoxDim_le_of_sq_squeezing {K : Set E} (hK : IsCompact K) {S_star : E → E}
    (hK_sub : K ⊆ S_star '' K) {Ψ : E → F} {L θ₂ : ℝ} (hL : 0 ≤ L) (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1)
    (hΨ : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂) (h_sqz : ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      dist (S_star z₁) (S_star z₂) ^ 2 ≤ θ₂ * dist z₁ z₂ ^ 2 + ‖Ψ z₁ - Ψ z₂‖ ^ 2) :
    realUpperBoxDim K ≤ squeezingDimBound (Module.finrank ℝ F) (Real.sqrt θ₂) L :=
  upperBoxDim_le_squeezingDimBound hK hK_sub hL
    ⟨Real.sqrt_nonneg θ₂, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hθ₂.1 hθ₂.2⟩ hΨ
    fun z₁ hz₁ z₂ hz₂ ↦
      le_add_of_sq_le_mul_sq_add_sq dist_nonneg (norm_nonneg _) hθ₂ (h_sqz z₁ hz₁ z₂ hz₂)

/-- An $L$-Lipschitz map $\Psi : E \to F$ on a bounded set $X \subseteq E$ into a
finite-dimensional real normed space $F$ induces a sequentially precompact pseudometric
$(z_1, z_2) \mapsto \|\Psi z_1 - \Psi z_2\|$ on $X$. -/
lemma isPrecompactPseudometricOn_norm_sub_of_lipschitz {X : Set E} (hX_bdd : IsBounded X)
    {Ψ : E → F} {L : ℝ} (hL : 0 ≤ L) (hΨ : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂) :
    IsPrecompactPseudometricOn (fun z₁ z₂ ↦ ‖Ψ z₁ - Ψ z₂‖) X := by
  have h_bdd_img : IsBounded (Ψ '' X) := by
    rcases Metric.isBounded_iff.mp hX_bdd with ⟨M, hM⟩
    refine Metric.isBounded_iff.mpr ⟨L * max M 0, ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    rw [dist_eq_norm]
    exact (hΨ z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_left ((hM hz₁ hz₂).trans (le_max_left M 0)) hL)
  simpa only [one_mul, dist_eq_norm] using
    isPrecompactPseudometricOn_const_mul_dist_of_isCompact_closure h_bdd_img.isCompact_closure
      zero_le_one

end PseudoMetricSqueezing

/-! ### Global attractors and finite-dimensionality on complete metric spaces -/

section CompleteMetricSqueezingAttractor

open Set Filter Topology Bornology Metric

variable {E F : Type*} [MetricSpace E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- If $S$ is a semiflow on a bounded closed eventually self-absorbing subset $X$ of a complete
metric space $E$, and at some $T > 0$ satisfies a finite-dimensional squeezing inequality on $X$,
then $A = \omega(X) \subseteq X$ is the compact global attractor of $S$ relative to $X$. -/
theorem isCompactGlobalAttractorOn_omegaLimit_of_squeezing {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T L θ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F} (hΨ : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    IsCompactGlobalAttractorOn S X (omegaLimit atTop S X) :=
  isCompactGlobalAttractorOn_omegaLimit_of_precompactPseudometric hS hX_bdd hX_closed ht₀ h_abs
    hT hθ (isPrecompactPseudometricOn_norm_sub_of_lipschitz hX_bdd hL hΨ) h_sqz

/-- If $S$ is a semiflow on a connected bounded closed eventually self-absorbing subset $X$ of a
complete metric space $E$ satisfying a finite-dimensional squeezing inequality at some $T > 0$,
then $\omega(X)$ is connected. -/
theorem isConnected_omegaLimit_of_squeezing {S : ℝ → E → E} {X : Set E} (hS : IsSemiflowOn S X)
    (hX_conn : IsConnected X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T L θ : ℝ} (hT : 0 < T)
    (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F}
    (hΨ : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    IsConnected (omegaLimit atTop S X) :=
  isConnected_omegaLimit_of_precompactPseudometric hS hX_conn hX_bdd hX_closed ht₀ h_abs hT hθ
    (isPrecompactPseudometricOn_norm_sub_of_lipschitz hX_bdd hL hΨ) h_sqz

/-- If precompact-pseudometric contraction on $X$ yields the global attractor $\omega(X)$ and
finite-dimensional squeezing holds on $\omega(X)$ at time $T_2 \ge 0$, then $\omega(X)$ has finite
upper box-counting dimension. -/
theorem hasFiniteUpperBoxDim_omegaLimit_of_precompact_squeezing {S : ℝ → E → E}
    {X : Set E} (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T₁ η : ℝ} (hT₁ : 0 < T₁)
    (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T₁ z₁) (S T₁ z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂)
    {T₂ L θ : ℝ} (hT₂ : 0 ≤ T₂) (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F}
    (hΨ : ∀ z₁ ∈ omegaLimit atTop S X, ∀ z₂ ∈ omegaLimit atTop S X,
      ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ omegaLimit atTop S X, ∀ z₂ ∈ omegaLimit atTop S X,
      dist (S T₂ z₁) (S T₂ z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    HasFiniteUpperBoxDim (omegaLimit atTop S X) := by
  have hA := isCompactGlobalAttractorOn_omegaLimit_of_precompactPseudometric hS hX_bdd hX_closed
    ht₀ h_abs hT₁ hη hd_T h_est
  exact hasFiniteUpperBoxDim_of_squeezing hA.isCompact
    (isStrictlyInvariant_iff.mp hA.isStrictlyInvariant hT₂).ge hL hθ hΨ h_sqz

/-- If precompact-pseudometric contraction on $X$ yields the global attractor $\omega(X)$ and
finite-dimensional squeezing holds on $\omega(X)$ at time $T_2 \ge 0$, then
`Metric.eUpperBoxDim (omegaLimit atTop S X) < ⊤`. -/
theorem eUpperBoxDim_omegaLimit_lt_top_of_precompact_squeezing {S : ℝ → E → E}
    {X : Set E} (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T₁ η : ℝ} (hT₁ : 0 < T₁)
    (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T₁ z₁) (S T₁ z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂)
    {T₂ L θ : ℝ} (hT₂ : 0 ≤ T₂) (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F}
    (hΨ : ∀ z₁ ∈ omegaLimit atTop S X, ∀ z₂ ∈ omegaLimit atTop S X,
      ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ omegaLimit atTop S X, ∀ z₂ ∈ omegaLimit atTop S X,
      dist (S T₂ z₁) (S T₂ z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    eUpperBoxDim (omegaLimit atTop S X) < ⊤ :=
  (hasFiniteUpperBoxDim_omegaLimit_of_precompact_squeezing hS hX_bdd hX_closed ht₀ h_abs hT₁ hη
    hd_T h_est hT₂ hL hθ hΨ h_sqz).eUpperBoxDim_lt_top

/-- If contractive-plus-precompact attraction holds on $X$ at time $T_1 > 0$ and finite-dimensional
squeezing holds on $\omega(X)$ at time $T_2 \ge 0$, then `Metric.realUpperBoxDim` of $\omega(X)$ is
bounded above by `Dynamics.Semigroup.squeezingDimBound` at $d = \dim_{\mathbb{R}} F$. -/
theorem upperBoxDim_omegaLimit_le_of_precompact_squeezing {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T₁ η : ℝ} (hT₁ : 0 < T₁)
    (hη : η ∈ Ico (0 : ℝ) 1) {d_T : E → E → ℝ} (hd_T : IsPrecompactPseudometricOn d_T X)
    (h_est : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T₁ z₁) (S T₁ z₂) ≤ η * dist z₁ z₂ + d_T z₁ z₂)
    {T₂ L θ : ℝ} (hT₂ : 0 ≤ T₂) (hL : 0 ≤ L) (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F}
    (hΨ : ∀ z₁ ∈ omegaLimit atTop S X, ∀ z₂ ∈ omegaLimit atTop S X,
      ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ omegaLimit atTop S X, ∀ z₂ ∈ omegaLimit atTop S X,
      dist (S T₂ z₁) (S T₂ z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    realUpperBoxDim (omegaLimit atTop S X) ≤ squeezingDimBound (Module.finrank ℝ F) θ L := by
  have hA := isCompactGlobalAttractorOn_omegaLimit_of_precompactPseudometric hS hX_bdd hX_closed
    ht₀ h_abs hT₁ hη hd_T h_est
  exact upperBoxDim_le_squeezingDimBound hA.isCompact
    (isStrictlyInvariant_iff.mp hA.isStrictlyInvariant hT₂).ge hL hθ hΨ h_sqz

/-- If $S$ is a semiflow on a bounded closed eventually self-absorbing subset $X$ of a complete
metric space $E$ satisfying a finite-dimensional squeezing inequality at some $T > 0$, then
$\omega(X)$ has finite upper box-counting dimension. -/
theorem hasFiniteUpperBoxDim_omegaLimit_of_squeezing {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T L θ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F} (hΨ : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    HasFiniteUpperBoxDim (omegaLimit atTop S X) :=
  have hsub := omegaLimit_subset_of_eventually_mapsTo hX_closed ht₀ h_abs
  hasFiniteUpperBoxDim_omegaLimit_of_precompact_squeezing hS hX_bdd hX_closed ht₀ h_abs hT
    hθ (isPrecompactPseudometricOn_norm_sub_of_lipschitz hX_bdd hL hΨ) h_sqz hT.le hL hθ
    (fun z₁ hz₁ z₂ hz₂ ↦ hΨ z₁ (hsub hz₁) z₂ (hsub hz₂))
    (fun z₁ hz₁ z₂ hz₂ ↦ h_sqz z₁ (hsub hz₁) z₂ (hsub hz₂))

/-- If $S$ is a semiflow on a bounded closed eventually self-absorbing subset $X$ of a complete
metric space $E$ satisfying a finite-dimensional squeezing inequality at some $T > 0$, then
`Metric.eUpperBoxDim (omegaLimit atTop S X) < ⊤`. -/
theorem eUpperBoxDim_omegaLimit_lt_top_of_squeezing {S : ℝ → E → E} {X : Set E}
    (hS : IsSemiflowOn S X) (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T L θ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F} (hΨ : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    eUpperBoxDim (omegaLimit atTop S X) < ⊤ :=
  (hasFiniteUpperBoxDim_omegaLimit_of_squeezing hS hX_bdd hX_closed ht₀ h_abs hT hL hθ hΨ
    h_sqz).eUpperBoxDim_lt_top

/-- If $S$ is a semiflow on a bounded closed eventually self-absorbing subset $X$ of a complete
metric space $E$ satisfying a finite-dimensional squeezing inequality at $T > 0$ with
$\Psi : E \to F$, then $\overline{\dim}_{\mathrm{B}}(\omega(X)) \le
D_{\mathrm{sqz}}(\dim_{\mathbb{R}} F, \theta, L)$. -/
theorem upperBoxDim_omegaLimit_le_of_squeezing {S : ℝ → E → E} {X : Set E} (hS : IsSemiflowOn S X)
    (hX_bdd : IsBounded X) (hX_closed : IsClosed X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h_abs : ∀ ⦃t : ℝ⦄, t₀ ≤ t → MapsTo (S t) X X) {T L θ : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hθ : θ ∈ Ico (0 : ℝ) 1) {Ψ : E → F} (hΨ : ∀ z₁ ∈ X, ∀ z₂ ∈ X, ‖Ψ z₁ - Ψ z₂‖ ≤ L * dist z₁ z₂)
    (h_sqz : ∀ z₁ ∈ X, ∀ z₂ ∈ X, dist (S T z₁) (S T z₂) ≤ θ * dist z₁ z₂ + ‖Ψ z₁ - Ψ z₂‖) :
    realUpperBoxDim (omegaLimit atTop S X) ≤ squeezingDimBound (Module.finrank ℝ F) θ L :=
  have hsub := omegaLimit_subset_of_eventually_mapsTo hX_closed ht₀ h_abs
  upperBoxDim_omegaLimit_le_of_precompact_squeezing hS hX_bdd hX_closed ht₀ h_abs hT hθ
    (isPrecompactPseudometricOn_norm_sub_of_lipschitz hX_bdd hL hΨ) h_sqz hT.le hL hθ
    (fun z₁ hz₁ z₂ hz₂ ↦ hΨ z₁ (hsub hz₁) z₂ (hsub hz₂))
    (fun z₁ hz₁ z₂ hz₂ ↦ h_sqz z₁ (hsub hz₁) z₂ (hsub hz₂))

end CompleteMetricSqueezingAttractor

/-! ### Concrete positive-dimensional witnesses on $[0, 1] \subseteq \mathbb{R}$ -/

section SqueezingWitnesses

open Set Metric

/-- Concrete positive-dimensional witness: the unit interval $[0, 1] \subseteq \mathbb{R}$ satisfies
the hypotheses of `Dynamics.Semigroup.hasFiniteUpperBoxDim_of_squeezing` under $S_* = \mathrm{id}$,
$\Psi = \mathrm{id}_{\mathbb{R}}$, $\theta = 0$, and $L = 1$. -/
theorem hasFiniteUpperBoxDim_Icc_zero_one_squeezing :
    HasFiniteUpperBoxDim (Icc (0 : ℝ) 1) :=
  hasFiniteUpperBoxDim_of_squeezing (S_star := id) (Ψ := (id : ℝ → ℝ)) isCompact_Icc (by simp)
    zero_le_one (mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩)
    (fun z₁ _ z₂ _ ↦ by simp [dist_eq_norm])
    (fun z₁ _ z₂ _ ↦ by simp [dist_eq_norm])

/-- Applying `Dynamics.Semigroup.upperBoxDim_le_squeezingDimBound` on the positive-dimensional
compact interval $[0, 1] \subseteq \mathbb{R}$ ($\overline{\dim}_{\mathrm{B}}([0, 1]) = 1$) yields
$1 \le D_{\mathrm{sqz}}(1, 0, 1)$. -/
theorem one_le_squeezingDimBound_one_zero_one :
    (1 : ℝ) ≤ squeezingDimBound 1 0 1 := by
  have h := upperBoxDim_le_squeezingDimBound (K := Icc (0 : ℝ) 1) (S_star := id) (Ψ := id)
    isCompact_Icc (by simp) zero_le_one (mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩)
    (fun z₁ _ z₂ _ ↦ by simp [dist_eq_norm])
    (fun z₁ _ z₂ _ ↦ by simp [dist_eq_norm])
  rwa [realUpperBoxDim_Icc zero_lt_one, Module.finrank_self] at h

end SqueezingWitnesses

end Dynamics.Semigroup
