/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczGrowth

/-!
# Polyak–Łojasiewicz Quadratic Growth and Smooth Maximum Envelopes

Global minimizer existence, quadratic growth, and gradient error bounds for smooth functions
satisfying the Polyak–Łojasiewicz (PL) inequality on complete real inner product spaces via
discrete gradient-descent trajectory telescoping (Karimi–Nutini–Schmidt), together with Fréchet
differentiability, asymmetric quadratic sandwich bounds, and sharp gradient Lipschitzness for
pointwise maximum envelopes `Φ(x) = sup_y J(x, y)` under a one-sided PL condition
(Nouiehed–Sanjabi–Lee–Razaviyayn; Yang–Kiyavash–He).

## Main declarations

* `Optimization.exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt`,
  `Optimization.exists_eq_of_isPolyakLojasiewicz`,
  `Optimization.hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_lt`:
  for any `L`-smooth `ν`-PL pair `(f, g)` on a complete real inner product space `Y` and any
  `ν' ∈ (0, ν)`, discrete gradient descent from `y₀` converges to a stationary global minimizer
  `yStar` satisfying `(ν' / 2) * ‖y₀ - yStar‖ ^ 2 ≤ f y₀ - fStar`, yielding global `ν'`-quadratic
  growth on `Set.univ`.
* `Optimization.infDist_sq_le_of_isPolyakLojasiewicz`,
  `Optimization.mul_infDist_le_norm_of_isPolyakLojasiewicz`:
  sharp `Metric.infDist` quadratic growth `(ν / 2) * infDist y₀ S ^ 2 ≤ f y₀ - fStar` and global
  error bound `ν * infDist y₀ S ≤ ‖g y₀‖` on arbitrary complete inner product spaces.
* `Optimization.exists_eq_and_half_mul_norm_sub_sq_le_of_isPolyakLojasiewicz`,
  `Optimization.hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz`:
  exact attainment of the sharp `ν`-quadratic growth bound on proper inner product spaces.
* `Optimization.plMaxEnvelope`, `Optimization.plMaxEnvelope_def`, `Optimization.le_plMaxEnvelope`,
  `Optimization.plMaxEnvelope_eq_of_isMaxOn`, `Optimization.isMaxOn_of_eq_plMaxEnvelope`:
  pointwise supremum envelope `Φ(x) = sSup (Set.range (J x))` and basic order API.
* `Optimization.exists_eq_plMaxEnvelope`,
  `Optimization.neg_half_mul_norm_sub_sq_le_plMaxEnvelope_sub`,
  `Optimization.plMaxEnvelope_sub_le_half_mul_norm_sub_sq`:
  maximizer attainment and asymmetric quadratic sandwich bounds for `plMaxEnvelope J`.
* `Optimization.hasFDerivAt_plMaxEnvelope`, `Optimization.hasGradientAt_plMaxEnvelope`,
  `Optimization.grad_eq_of_eq_plMaxEnvelope`, `Optimization.hasLipschitzGrad_plMaxEnvelope_sqrt`,
  `Optimization.hasLipschitzGrad_plMaxEnvelope`, `Optimization.norm_grad_plMaxEnvelope_sub_sq_le`:
  envelope Fréchet/Hilbert differentiability, invariance of `gx x yStar` across maximizers,
  `L_f * √(1 + (L_f / ν) ^ 2)`- and `(L_f + (L_f / ν) * L_f)`-smoothness of `plMaxEnvelope J`,
  and squared gradient approximation error controlled by dual suboptimality.
* `Optimization.plMaxEnvelope_quadratic_witness`,
  `Optimization.not_hasLipschitzGrad_plMaxEnvelope_half_kappa_witness`:
  concrete quadratic saddle witness on `ℝ` verifying all hypotheses and refuting the halved
  condition-number constant `L_f + (L_f / ν) * L_f / 2`.

## References

* Haoyuan Cai, Sulaiman A. Alghunaim, Ali H. Sayed, *DAMA: A Unified Accelerated Approach for
  Decentralized Nonconvex Minimax Optimization-Part I: Algorithm Development and Results*,
  arXiv:2512.13920 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn hasQuadraticGrowthOn_iff)

/-! ### Algebraic limit helper and discrete PL gradient-descent step -/

section Helpers

private lemma mul_le_of_forall_lt {ν A B : ℝ} (hν : 0 < ν) (hB : 0 ≤ B)
    (h : ∀ ν' : ℝ, 0 < ν' → ν' < ν → ν' * A ≤ B) : ν * A ≤ B := by
  by_contra! hlt
  have hApos : 0 < A := by nlinarith
  have hlt_div : B / A < ν := (div_lt_iff₀ hApos).2 hlt
  have hle := h ((ν + B / A) / 2) (by positivity) (by linarith)
  have hdiv : B / A * A = B := div_mul_cancel₀ B hApos.ne'
  linarith

private lemma sqrt_sub_step_of_isPolyakLojasiewicz
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {L' ν fStar η : ℝ} {f : Y → ℝ} {g : Y → Y}
    (hs : TauCeti.HasLipschitzGrad L' f g)
    (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g)
    (hη : 0 < η) (hfac : 0 < 1 - L' * η / 2) (u : Y) :
    (1 - L' * η / 2) * Real.sqrt (ν / 2) * ‖(u - η • g u) - u‖ ≤
      Real.sqrt (f u - fStar) - Real.sqrt (f (u - η • g u) - fStar) := by
  set u' : Y := u - η • g u
  have hν : 0 < ν := hpl.pos
  have hsm := hs.apply_le_add_inner_add_div_norm_sq u u'
  have hdiff : u' - u = -(η • g u) := sub_sub_cancel_left u (η • g u)
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hsm
  have hdesc : η * (1 - L' * η / 2) * ‖g u‖ ^ 2 ≤ f u - f u' := by nlinarith
  have hdesc_nn : 0 ≤ η * (1 - L' * η / 2) * ‖g u‖ ^ 2 := by positivity
  set a : ℝ := Real.sqrt (f u - fStar)
  set b : ℝ := Real.sqrt (f u' - fStar)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = f u - fStar := Real.sq_sqrt (hpl.sub_nonneg u)
  have hb_sq : b ^ 2 = f u' - fStar := Real.sq_sqrt (hpl.sub_nonneg u')
  have hb_le_a : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hnorm_step : ‖u' - u‖ = η * ‖g u‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
  rcases (add_nonneg ha_nn hb_nn).eq_or_lt with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hfu_le : f u - f u' ≤ 0 := by nlinarith [hpl.sub_nonneg u', ha_sq, ha0]
    have hgu_sq : ‖g u‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (hdesc.trans hfu_le) (mul_pos hη hfac)
    have hgu0 : ‖g u‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (g u)]) (norm_nonneg _)
    change (1 - L' * η / 2) * Real.sqrt (ν / 2) * ‖u' - u‖ ≤ a - b
    rw [hnorm_step, hgu0, ha0, hb0]
    simp
  · have hab_sq : (Real.sqrt (ν / 2) * (a + b)) ^ 2 ≤ ‖g u‖ ^ 2 :=
      calc (Real.sqrt (ν / 2) * (a + b)) ^ 2
          ≤ (Real.sqrt (ν / 2) * (2 * a)) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) 2
        _ = Real.sqrt (ν / 2) ^ 2 * (4 * a ^ 2) := by ring
        _ = 2 * ν * (f u - fStar) := by rw [Real.sq_sqrt (by positivity), ha_sq]; ring
        _ ≤ ‖g u‖ ^ 2 := hpl.two_mul_sub_le_norm_sq u
    have hab_le_g : Real.sqrt (ν / 2) * (a + b) ≤ ‖g u‖ := by
      nlinarith [norm_nonneg (g u), mul_nonneg (Real.sqrt_nonneg (ν / 2)) hab_pos.le]
    have hmul_ab :
        ((1 - L' * η / 2) * Real.sqrt (ν / 2) * ‖u' - u‖) * (a + b) ≤ (a - b) * (a + b) := by
      rw [hnorm_step]
      calc ((1 - L' * η / 2) * Real.sqrt (ν / 2) * (η * ‖g u‖)) * (a + b)
          = (1 - L' * η / 2) * η * ‖g u‖ * (Real.sqrt (ν / 2) * (a + b)) := by ring
        _ ≤ (1 - L' * η / 2) * η * ‖g u‖ * ‖g u‖ :=
            mul_le_mul_of_nonneg_left hab_le_g (by positivity)
        _ = η * (1 - L' * η / 2) * ‖g u‖ ^ 2 := by ring
        _ ≤ f u - f u' := hdesc
        _ = a ^ 2 - b ^ 2 := by linarith
        _ = (a - b) * (a + b) := by ring
    exact le_of_mul_le_mul_right hmul_ab hab_pos

end Helpers

/-! ### Karimi–Nutini–Schmidt quadratic growth and error bounds under Polyak–Łojasiewicz -/

section PolyakLojasiewiczComplete

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {L ν fStar : ℝ} {f : Y → ℝ} {g : Y → Y}

/-- **Karimi–Nutini–Schmidt discrete gradient-descent attainment and quadratic growth** for strict
sub-moduli `0 < ν' < ν`: on a complete real inner product space `Y`, if `(f, g)` is `L`-smooth and
satisfies `IsPolyakLojasiewicz ν fStar f g`, then for every `y₀ : Y` there exists `yStar : Y` such
that `f yStar = fStar`, `g yStar = 0`, and `(ν' / 2) * ‖y₀ - yStar‖ ^ 2 ≤ f y₀ - fStar`. -/
theorem exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g)
    {ν' : ℝ} (hν'pos : 0 < ν') (hν'lt : ν' < ν) (y₀ : Y) :
    ∃ yStar : Y, f yStar = fStar ∧ g yStar = 0 ∧ ν' / 2 * ‖y₀ - yStar‖ ^ 2 ≤ f y₀ - fStar := by
  have hν : 0 < ν := hpl.pos
  set L' : ℝ := max L 1
  have hL'pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hs' : TauCeti.HasLipschitzGrad L' f g := hs.mono (le_max_left L 1)
  set r : ℝ := Real.sqrt (ν' / ν)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hν'pos hν)
  have hr_lt_one : r < 1 :=
    (Real.sqrt_lt' zero_lt_one).2 (by simpa using (div_lt_one hν).2 hν'lt)
  set η : ℝ := (1 - r) / L'
  have hη_pos : 0 < η := div_pos (sub_pos.2 hr_lt_one) hL'pos
  have hL'η : L' * η = 1 - r := mul_div_cancel₀ (1 - r) hL'pos.ne'
  have hfac_pos : 0 < 1 - L' * η / 2 := by linarith
  have hr_le_fac : r ≤ 1 - L' * η / 2 := by linarith
  set c : ℝ := (1 - L' * η / 2) * Real.sqrt (ν / 2)
  have hc_pos : 0 < c := mul_pos hfac_pos (Real.sqrt_pos.2 (half_pos hν))
  let step : Y → Y := fun u ↦ u - η • g u
  let y : ℕ → Y := fun n ↦ step^[n] y₀
  let φ : ℕ → ℝ := fun n ↦ Real.sqrt (f (y n) - fStar)
  have hstep_le : ∀ k : ℕ, c * ‖y k - y (k + 1)‖ ≤ φ k - φ (k + 1) := by
    intro k
    have hy_succ : y (k + 1) = y k - η • g (y k) := Function.iterate_succ_apply' step k y₀
    change c * ‖y k - y (k + 1)‖ ≤ Real.sqrt (f (y k) - fStar) - Real.sqrt (f (y (k + 1)) - fStar)
    rw [norm_sub_rev (y k) (y (k + 1)), hy_succ]
    exact sqrt_sub_step_of_isPolyakLojasiewicz hs' hpl hη_pos hfac_pos (y k)
  have htel : ∀ {m n : ℕ}, m ≤ n → c * ‖y m - y n‖ ≤ φ m - φ n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have htri : ‖y m - y (k + 1)‖ ≤ ‖y m - y k‖ + ‖y k - y (k + 1)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y m - y k) (y k - y (k + 1))
      linarith [mul_le_mul_of_nonneg_left htri hc_pos.le, hstep_le k]
  have hφ_anti : Antitone φ := antitone_nat_of_succ_le fun k ↦ by
    linarith [hstep_le k, mul_nonneg hc_pos.le (norm_nonneg (y k - y (k + 1)))]
  have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.sqrt_nonneg _⟩
  have hφ_cauchy : CauchySeq φ := (tendsto_atTop_ciInf hφ_anti hφ_bdd).cauchySeq
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hφ_cauchy (c * (ε / 2)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ k : ℕ, N ≤ k → dist (y k) (y N) < ε / 2 := fun k hk ↦ by
      have h1 : c * dist (y k) (y N) ≤ φ N - φ k := by rw [dist_comm, dist_eq_norm]; exact htel hk
      have hd := hN N le_rfl k hk
      rw [Real.dist_eq] at hd
      have h2 : φ N - φ k < c * (ε / 2) := (le_abs_self _).trans_lt hd
      exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hc_pos.le
    calc dist (y m) (y n)
        ≤ dist (y m) (y N) + dist (y n) (y N) := by
          simpa only [dist_comm (y N) (y n)] using dist_triangle (y m) (y N) (y n)
      _ < ε / 2 + ε / 2 := add_lt_add (hbound m hm) (hbound n hn)
      _ = ε := add_halves ε
  obtain ⟨yStar, htend⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hg_zero : g yStar = 0 := by
    have hsub_tend : Tendsto (fun n ↦ y n - y (n + 1)) atTop (𝓝 (yStar - yStar)) :=
      htend.sub (htend.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hsub_tend
    have heq_step : (fun n ↦ y n - y (n + 1)) = (fun n ↦ η • g (y n)) := by
      ext n
      rw [show y (n + 1) = y n - η • g (y n) from Function.iterate_succ_apply' step n y₀,
        sub_sub_cancel]
    rw [heq_step] at hsub_tend
    have hg_tend : Tendsto (fun n ↦ η • g (y n)) atTop (𝓝 (η • g yStar)) :=
      ((hs.continuous_grad.tendsto yStar).comp htend).const_smul η
    exact (smul_eq_zero.1 (tendsto_nhds_unique hg_tend hsub_tend)).resolve_left hη_pos.ne'
  have hc_norm : c * ‖y₀ - yStar‖ ≤ Real.sqrt (f y₀ - fStar) := by
    refine le_of_tendsto' (((tendsto_const_nhds.sub htend).norm).const_mul c) fun n ↦ ?_
    have h0 := htel (Nat.zero_le n)
    have hφn : 0 ≤ φ n := Real.sqrt_nonneg _
    change c * ‖y₀ - y n‖ ≤ Real.sqrt (f y₀ - fStar) - φ n at h0
    linarith
  have hr_norm : r * Real.sqrt (ν / 2) * ‖y₀ - yStar‖ ≤ Real.sqrt (f y₀ - fStar) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le_fac (Real.sqrt_nonneg _))
      (norm_nonneg _)).trans hc_norm
  have hsq := pow_le_pow_left₀ (by positivity) hr_norm 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hν'pos.le hν.le),
    Real.sq_sqrt (half_pos hν).le, Real.sq_sqrt (hpl.sub_nonneg y₀)] at hsq
  have hcancel : ν' / ν * (ν / 2) = ν' / 2 := by have := hν.ne'; field_simp
  rw [hcancel] at hsq
  exact ⟨yStar, hpl.apply_eq_of_eq_zero hg_zero, hg_zero, hsq⟩

/-- On a complete real inner product space `Y`, every `L`-smooth `ν`-Polyak–Łojasiewicz function
attains its optimal value `fStar` at a stationary point `g yStar = 0`. -/
theorem exists_eq_of_isPolyakLojasiewicz
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g) :
    ∃ yStar : Y, f yStar = fStar ∧ g yStar = 0 := by
  obtain ⟨yStar, hf, hg, -⟩ := exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt hs hpl
    (half_pos hpl.pos) (half_lt_self hpl.pos) 0
  exact ⟨yStar, hf, hg⟩

/-- On a complete real inner product space `Y`, any `L`-smooth `ν`-Polyak–Łojasiewicz function
satisfies `HasQuadraticGrowthOn f Set.univ ν'` for every `0 < ν' < ν`. -/
theorem hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_lt
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g)
    {ν' : ℝ} (hν'pos : 0 < ν') (hν'lt : ν' < ν) :
    HasQuadraticGrowthOn f univ ν' := by
  rw [hasQuadraticGrowthOn_iff]
  refine ⟨hν'pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun y₀ _ ↦ ?_⟩
  obtain ⟨yStar, hyf, -, hbd⟩ :=
    exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt hs hpl hν'pos hν'lt y₀
  exact ⟨yStar, mem_univ yStar, fun y _ ↦ hyf ▸ hpl.le_apply y, hyf ▸ hbd⟩

/-- **Sharp Polyak–Łojasiewicz quadratic growth in metric distance**: on any complete real inner
product space `Y`, `(ν / 2) * Metric.infDist y₀ {yStar | f yStar = fStar} ^ 2 ≤ f y₀ - fStar`. -/
theorem infDist_sq_le_of_isPolyakLojasiewicz
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g)
    (y₀ : Y) :
    ν / 2 * Metric.infDist y₀ {yStar : Y | f yStar = fStar} ^ 2 ≤ f y₀ - fStar := by
  set S : Set Y := {yStar : Y | f yStar = fStar}
  set d : ℝ := Metric.infDist y₀ S
  have hmul : ν * (d ^ 2 / 2) ≤ f y₀ - fStar := by
    refine mul_le_of_forall_lt hpl.pos (hpl.sub_nonneg y₀) fun ν' hν'pos hν'lt ↦ ?_
    obtain ⟨yStar, hyf, -, hbd⟩ :=
      exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt hs hpl hν'pos hν'lt y₀
    have hyS : yStar ∈ S := hyf
    have hd_le : d ≤ ‖y₀ - yStar‖ := by
      simpa only [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := y₀) hyS
    have hd_sq : d ^ 2 ≤ ‖y₀ - yStar‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
    calc ν' * (d ^ 2 / 2)
        = ν' / 2 * d ^ 2 := by ring
      _ ≤ ν' / 2 * ‖y₀ - yStar‖ ^ 2 := mul_le_mul_of_nonneg_left hd_sq (by positivity)
      _ ≤ f y₀ - fStar := hbd
  linarith

/-- **Global Polyak–Łojasiewicz error bound**: on any complete real inner product space `Y`,
`ν * Metric.infDist y₀ {yStar | f yStar = fStar} ≤ ‖g y₀‖`. -/
theorem mul_infDist_le_norm_of_isPolyakLojasiewicz
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g)
    (y₀ : Y) :
    ν * Metric.infDist y₀ {yStar : Y | f yStar = fStar} ≤ ‖g y₀‖ := by
  set d : ℝ := Metric.infDist y₀ {yStar : Y | f yStar = fStar}
  have hqg := infDist_sq_le_of_isPolyakLojasiewicz hs hpl y₀
  have hpl0 := hpl.two_mul_sub_le_norm_sq y₀
  have hsq : (ν * d) ^ 2 ≤ ‖g y₀‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hqg (mul_nonneg zero_le_two hpl.pos.le)
    linarith
  nlinarith [norm_nonneg (g y₀), mul_nonneg hpl.pos.le (Metric.infDist_nonneg (x := y₀)
    (s := {yStar : Y | f yStar = fStar}))]

end PolyakLojasiewiczComplete

section PolyakLojasiewiczProper

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [ProperSpace Y]
variable {L ν fStar : ℝ} {f : Y → ℝ} {g : Y → Y}

/-- **Sharp Polyak–Łojasiewicz quadratic-growth attainment on proper inner product spaces**: for
every `y₀ : Y`, there exists `yStar : Y` such that `f yStar = fStar`, `g yStar = 0`, and
`(ν / 2) * ‖y₀ - yStar‖ ^ 2 ≤ f y₀ - fStar`. -/
theorem exists_eq_and_half_mul_norm_sub_sq_le_of_isPolyakLojasiewicz
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz ν fStar f g)
    (y₀ : Y) :
    ∃ yStar : Y, f yStar = fStar ∧ g yStar = 0 ∧ ν / 2 * ‖y₀ - yStar‖ ^ 2 ≤ f y₀ - fStar := by
  have hν : 0 < ν := hpl.pos
  let νSeq : ℕ → ℝ := fun n ↦ ν * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hνSeq_pos : ∀ n : ℕ, 0 < νSeq n := fun n ↦ by dsimp only [νSeq]; positivity
  have hνSeq_lt : ∀ n : ℕ, νSeq n < ν := fun n ↦ by
    dsimp only [νSeq]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hνSeq_ge_half : ∀ n : ℕ, ν / 2 ≤ νSeq n := fun n ↦ by
    dsimp only [νSeq]
    rw [div_le_div_iff₀ zero_lt_two (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  choose z hzf hzg hzbd using fun n : ℕ ↦
    exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt hs hpl (hνSeq_pos n) (hνSeq_lt n) y₀
  set R : ℝ := Real.sqrt (4 * (f y₀ - fStar) / ν)
  have hz_mem : ∀ n : ℕ, z n ∈ closedBall y₀ R := fun n ↦ by
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    have h1 : ν / 4 * ‖y₀ - z n‖ ^ 2 ≤ f y₀ - fStar := by
      have hle := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hνSeq_ge_half n) zero_le_two) (sq_nonneg ‖y₀ - z n‖)
      linarith [hzbd n]
    have h2 : ‖y₀ - z n‖ ^ 2 ≤ R ^ 2 := by
      dsimp only [R]
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (hpl.sub_nonneg y₀)) hν.le),
        le_div_iff₀ hν]
      linarith
    nlinarith [norm_nonneg (y₀ - z n), Real.sqrt_nonneg (4 * (f y₀ - fStar) / ν)]
  obtain ⟨yStar, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall y₀ R).tendsto_subseq hz_mem
  have hf_eq : f yStar = fStar := by
    have hft : Tendsto (fun n ↦ f (z (φ n))) atTop (𝓝 (f yStar)) :=
      (hs.continuous.tendsto yStar).comp hφ_tend
    rw [show (fun n ↦ f (z (φ n))) = fun _ ↦ fStar from funext fun n ↦ hzf (φ n)] at hft
    exact tendsto_nhds_unique hft tendsto_const_nhds
  have hg_eq : g yStar = 0 := by
    have hgt : Tendsto (fun n ↦ g (z (φ n))) atTop (𝓝 (g yStar)) :=
      (hs.continuous_grad.tendsto yStar).comp hφ_tend
    rw [show (fun n ↦ g (z (φ n))) = fun _ ↦ 0 from funext fun n ↦ hzg (φ n)] at hgt
    exact tendsto_nhds_unique hgt tendsto_const_nhds
  have hνSeq_tend : Tendsto νSeq atTop (𝓝 ν) := by
    have heq : νSeq = fun n : ℕ ↦ ν - ν * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      ext n; dsimp only [νSeq]; push_cast
      have : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub (hinv.const_mul ν)
  have hlhs_tend :
      Tendsto (fun n ↦ νSeq (φ n) / 2 * ‖y₀ - z (φ n)‖ ^ 2) atTop
        (𝓝 (ν / 2 * ‖y₀ - yStar‖ ^ 2)) :=
    ((hνSeq_tend.comp hφ_mono.tendsto_atTop).div_const 2).mul
      (((tendsto_const_nhds.sub hφ_tend).norm).pow 2)
  exact ⟨yStar, hf_eq, hg_eq, le_of_tendsto' hlhs_tend fun n ↦ hzbd (φ n)⟩

end PolyakLojasiewiczProper

/-! ### Smooth one-sided Polyak–Łojasiewicz maximum envelope (`plMaxEnvelope`) -/

section EnvelopeDefs

/-- Pointwise maximum envelope `Φ(x) = sup_{y : Y} J(x, y)` of a bivariate objective
`J : X → Y → ℝ`. -/
def plMaxEnvelope {X Y : Type*} (J : X → Y → ℝ) (x : X) : ℝ :=
  sSup (range (J x))

/-- Defining formula for `Optimization.plMaxEnvelope`. -/
theorem plMaxEnvelope_def {X Y : Type*} (J : X → Y → ℝ) (x : X) :
    plMaxEnvelope J x = sSup (range (J x)) := rfl

/-- Upper bound `J x y ≤ plMaxEnvelope J x` whenever `Set.range (J x)` is bounded above. -/
theorem le_plMaxEnvelope {X Y : Type*} {J : X → Y → ℝ} {x : X}
    (hbdd : BddAbove (range (J x))) (y : Y) :
    J x y ≤ plMaxEnvelope J x :=
  le_csSup hbdd (mem_range_self y)

/-- At any global maximizer `yStar` of `J x` on `Set.univ`, `plMaxEnvelope J x = J x yStar`. -/
theorem plMaxEnvelope_eq_of_isMaxOn {X Y : Type*} {J : X → Y → ℝ} {x : X} {yStar : Y}
    (hmax : IsMaxOn (J x) univ yStar) :
    plMaxEnvelope J x = J x yStar :=
  IsGreatest.csSup_eq ⟨mem_range_self yStar, by rintro _ ⟨y, rfl⟩; exact hmax (mem_univ y)⟩

/-- Conversely, when `Set.range (J x)` is bounded above and `J x yStar = plMaxEnvelope J x`,
`yStar` globally maximizes `J x` on `Set.univ`. -/
theorem isMaxOn_of_eq_plMaxEnvelope {X Y : Type*} {J : X → Y → ℝ} {x : X} {yStar : Y}
    (hbdd : BddAbove (range (J x))) (hyStar : J x yStar = plMaxEnvelope J x) :
    IsMaxOn (J x) univ yStar := fun y _ ↦ by
  change J x y ≤ J x yStar
  rw [hyStar]
  exact le_plMaxEnvelope hbdd y

end EnvelopeDefs

section EnvelopeHelpers

private lemma hasLipschitzGrad_fst_of_sq
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
    {L_f : ℝ} {J : X → Y → ℝ} {gx : X → Y → X} (hLf : 0 ≤ L_f)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) (y : Y) :
    TauCeti.HasLipschitzGrad L_f (fun x ↦ J x y) (fun x ↦ gx x y) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hLf, fun x ↦ hdx x y, fun x₁ x₂ ↦ ?_⟩
  have hsq := hlip_x x₁ x₂ y y
  rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, ← mul_pow] at hsq
  nlinarith [norm_nonneg (gx x₁ y - gx x₂ y), mul_nonneg hLf (norm_nonneg (x₁ - x₂))]

private lemma hasLipschitzGrad_neg_snd_of_sq
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {L_f : ℝ} {J : X → Y → ℝ} {gy : X → Y → Y} (hLf : 0 ≤ L_f)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) (x : X) :
    TauCeti.HasLipschitzGrad L_f (fun y ↦ -J x y) (fun y ↦ -gy x y) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hLf, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · rw [map_neg]
    exact (hdy x y).neg
  · have hsq := hlip_y x x y₁ y₂
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← mul_pow] at hsq
    rw [neg_sub_neg, norm_sub_rev]
    nlinarith [norm_nonneg (gy x y₁ - gy x y₂), mul_nonneg hLf (norm_nonneg (y₁ - y₂))]

private lemma isPolyakLojasiewicz_neg_snd
    {X Y : Type*} [NormedAddCommGroup Y] {ν : ℝ} {J : X → Y → ℝ} {gy : X → Y → Y} (hν : 0 < ν)
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2) (x : X) :
    TauCeti.IsPolyakLojasiewicz ν (-plMaxEnvelope J x) (fun y ↦ -J x y) (fun y ↦ -gy x y) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hν, fun y ↦ ⟨neg_le_neg (le_plMaxEnvelope (hbdd x) y), ?_⟩⟩
  rw [norm_neg, show -J x y - -plMaxEnvelope J x = plMaxEnvelope J x - J x y by ring]
  exact hpl x y

end EnvelopeHelpers

section EnvelopeAttainmentAndLower

/-- **Attainment of the PL maximum envelope**: if `y ↦ J x y` is `L_f`-smooth and satisfies the
one-sided `ν`-Polyak–Łojasiewicz inequality on a complete real inner product space `Y`, then for
every `x : X` there exists `yStar : Y` such that `J x yStar = plMaxEnvelope J x` and
`gy x yStar = 0`. -/
theorem exists_eq_plMaxEnvelope
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L_f ν : ℝ} {J : X → Y → ℝ} {gy : X → Y → Y}
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2) (x : X) :
    ∃ yStar : Y, J x yStar = plMaxEnvelope J x ∧ gy x yStar = 0 := by
  obtain ⟨yStar, hf, hg⟩ := exists_eq_of_isPolyakLojasiewicz
    (hasLipschitzGrad_neg_snd_of_sq hLf hdy hlip_y x)
    (isPolyakLojasiewicz_neg_snd hν hbdd hpl x)
  exact ⟨yStar, neg_inj.1 hf, neg_eq_zero.1 hg⟩

/-- **Quadratic lower bound for `plMaxEnvelope`**: if `x ↦ J x yStar` is `L_f`-smooth and
`J x₁ yStar = plMaxEnvelope J x₁`, then
`-(L_f / 2) * ‖x₂ - x₁‖ ^ 2 ≤ plMaxEnvelope J x₂ - plMaxEnvelope J x₁ - ⟪gx x₁ yStar, x₂ - x₁⟫_ℝ`.
-/
theorem neg_half_mul_norm_sub_sq_le_plMaxEnvelope_sub
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
    {L_f : ℝ} {J : X → Y → ℝ} {gx : X → Y → X} (hLf : 0 ≤ L_f)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    {x₁ : X} {yStar : Y} (hyStar : J x₁ yStar = plMaxEnvelope J x₁) (x₂ : X) :
    -(L_f / 2) * ‖x₂ - x₁‖ ^ 2 ≤
      plMaxEnvelope J x₂ - plMaxEnvelope J x₁ - ⟪gx x₁ yStar, x₂ - x₁⟫_ℝ := by
  have hs := hasLipschitzGrad_fst_of_sq hLf hdx hlip_x yStar
  have hlow := (abs_le.1 (hs.abs_sub_sub_inner_le x₁ x₂)).1
  linarith [le_plMaxEnvelope (hbdd x₂) yStar]

end EnvelopeAttainmentAndLower

section EnvelopeDifferentiability

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {L_f ν : ℝ} {J : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}

/-- **Quadratic upper bound for `plMaxEnvelope`**: under joint `L_f`-Lipschitz partial gradients
and the one-sided `ν`-Polyak–Łojasiewicz inequality, if `J x₁ yStar = plMaxEnvelope J x₁`, then
`plMaxEnvelope J x₂ - plMaxEnvelope J x₁ - ⟪gx x₁ yStar, x₂ - x₁⟫_ℝ ≤
  (1 / 2) * (L_f + L_f ^ 2 / ν) * ‖x₂ - x₁‖ ^ 2`. -/
theorem plMaxEnvelope_sub_le_half_mul_norm_sub_sq
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {x₁ : X} {yStar : Y} (hyStar : J x₁ yStar = plMaxEnvelope J x₁) (x₂ : X) :
    plMaxEnvelope J x₂ - plMaxEnvelope J x₁ - ⟪gx x₁ yStar, x₂ - x₁⟫_ℝ ≤
      (1 / 2) * (L_f + L_f ^ 2 / ν) * ‖x₂ - x₁‖ ^ 2 := by
  have hs_x := hasLipschitzGrad_fst_of_sq hLf hdx hlip_x yStar
  have hs_y := hasLipschitzGrad_neg_snd_of_sq hLf hdy hlip_y x₁
  have hmin_y : IsMinOn (fun y ↦ -J x₁ y) univ yStar := fun y _ ↦ by
    change -J x₁ yStar ≤ -J x₁ y
    rw [hyStar]
    exact neg_le_neg (le_plMaxEnvelope (hbdd x₁) y)
  have hgy0 : gy x₁ yStar = 0 := neg_eq_zero.1 (hs_y.grad_eq_zero_of_isMin hmin_y)
  have hgy_x₂ : ‖gy x₂ yStar‖ ^ 2 ≤ L_f ^ 2 * ‖x₂ - x₁‖ ^ 2 := by
    simpa [hgy0] using hlip_y x₂ x₁ yStar yStar
  have hgap : plMaxEnvelope J x₂ - J x₂ yStar ≤ L_f ^ 2 / (2 * ν) * ‖x₂ - x₁‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos two_pos hν)]
    exact (hpl x₂ yStar).trans hgy_x₂
  have hupp := hs_x.apply_le_add_inner_add_div_norm_sq x₁ x₂
  have hrhs : L_f / 2 * ‖x₂ - x₁‖ ^ 2 + L_f ^ 2 / (2 * ν) * ‖x₂ - x₁‖ ^ 2 =
      (1 / 2) * (L_f + L_f ^ 2 / ν) * ‖x₂ - x₁‖ ^ 2 := by ring
  linarith

/-- **Danskin-type Fréchet differentiability of `plMaxEnvelope`**: if
`J x yStar = plMaxEnvelope J x`, then `HasFDerivAt (plMaxEnvelope J) (innerSL ℝ (gx x yStar)) x`. -/
theorem hasFDerivAt_plMaxEnvelope
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {x : X} {yStar : Y} (hyStar : J x yStar = plMaxEnvelope J x) :
    HasFDerivAt (plMaxEnvelope J) (innerSL ℝ (gx x yStar)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set C : ℝ := (1 / 2) * (L_f + L_f ^ 2 / ν)
  have hC_ge : L_f / 2 ≤ C := by dsimp only [C]; linarith [show 0 ≤ L_f ^ 2 / ν by positivity]
  have hC_nn : 0 ≤ C := (div_nonneg hLf zero_le_two).trans hC_ge
  set δ : ℝ := ε / (C + 1)
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by positivity) : 0 < δ)] with x' hx'
  have hx'_lt : ‖x' - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
  have hlow := neg_half_mul_norm_sub_sq_le_plMaxEnvelope_sub hLf hdx hlip_x hbdd hyStar x'
  have hupp :=
    plMaxEnvelope_sub_le_half_mul_norm_sub_sq hLf hν hdx hdy hlip_x hlip_y hbdd hpl hyStar x'
  have habs :
      |plMaxEnvelope J x' - plMaxEnvelope J x - ⟪gx x yStar, x' - x⟫_ℝ| ≤ C * ‖x' - x‖ ^ 2 :=
    abs_le.2 ⟨by linarith [mul_le_mul_of_nonneg_right hC_ge (sq_nonneg ‖x' - x‖)], hupp⟩
  have hCδ : C * δ ≤ ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  calc |plMaxEnvelope J x' - plMaxEnvelope J x - ⟪gx x yStar, x' - x⟫_ℝ|
      ≤ C * ‖x' - x‖ * ‖x' - x‖ := by simpa only [sq, mul_assoc] using habs
    _ ≤ C * δ * ‖x' - x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'_lt.le hC_nn) (norm_nonneg _)
    _ ≤ ε * ‖x' - x‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg _)

/-- **Invariance of the partial `x`-gradient across PL maximizers**: if both `y₁` and `y₂` attain
`plMaxEnvelope J x`, then `gx x y₁ = gx x y₂`. -/
theorem grad_eq_of_eq_plMaxEnvelope
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {x : X} {y₁ y₂ : Y}
    (hy₁ : J x y₁ = plMaxEnvelope J x) (hy₂ : J x y₂ = plMaxEnvelope J x) :
    gx x y₁ = gx x y₂ := by
  have hd₁ := hasFDerivAt_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl hy₁
  have hd₂ := hasFDerivAt_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl hy₂
  have heq := DFunLike.congr_fun (hd₁.unique hd₂) (gx x y₁ - gx x y₂)
  simp only [innerSL_apply_apply] at heq
  have hsq : ‖gx x y₁ - gx x y₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, heq, sub_self]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))

end EnvelopeDifferentiability

/-- **Hilbert-space `HasGradientAt` of `plMaxEnvelope`**: when `X` is complete and
`J x yStar = plMaxEnvelope J x`, `HasGradientAt (plMaxEnvelope J) (gx x yStar) x`. -/
theorem hasGradientAt_plMaxEnvelope
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {L_f ν : ℝ} {J : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {x : X} {yStar : Y} (hyStar : J x yStar = plMaxEnvelope J x) :
    HasGradientAt (plMaxEnvelope J) (gx x yStar) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl hyStar)

section EnvelopeSmoothness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {L_f ν : ℝ} {J : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}

/-- **Sharp Euclidean-norm Lipschitz gradient of `plMaxEnvelope`**
(Nouiehed–Sanjabi–Lee–Razaviyayn; Yang–Kiyavash–He): for any maximizer selection `yStar : X → Y`
satisfying `∀ x, J x (yStar x) = plMaxEnvelope J x` on a complete inner product space `Y`,
`plMaxEnvelope J` has `L_f * √(1 + (L_f / ν) ^ 2)`-Lipschitz gradient `x ↦ gx x (yStar x)`. -/
theorem hasLipschitzGrad_plMaxEnvelope_sqrt
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {yStar : X → Y} (hyStar : ∀ x, J x (yStar x) = plMaxEnvelope J x) :
    TauCeti.HasLipschitzGrad (L_f * Real.sqrt (1 + (L_f / ν) ^ 2))
      (plMaxEnvelope J) (fun x ↦ gx x (yStar x)) := by
  set L_env : ℝ := L_f * Real.sqrt (1 + (L_f / ν) ^ 2)
  have hL_env_nn : 0 ≤ L_env := mul_nonneg hLf (Real.sqrt_nonneg _)
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL_env_nn, fun x ↦ hasFDerivAt_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl
    (hyStar x), fun x₁ x₂ ↦ ?_⟩
  have hs_y₁ := hasLipschitzGrad_neg_snd_of_sq hLf hdy hlip_y x₁
  have hmin_y₁ : IsMinOn (fun y ↦ -J x₁ y) univ (yStar x₁) := fun y _ ↦ by
    change -J x₁ (yStar x₁) ≤ -J x₁ y
    rw [hyStar x₁]
    exact neg_le_neg (le_plMaxEnvelope (hbdd x₁) y)
  have hgy₁ : gy x₁ (yStar x₁) = 0 := neg_eq_zero.1 (hs_y₁.grad_eq_zero_of_isMin hmin_y₁)
  have hgap_x₂ : 2 * ν * (plMaxEnvelope J x₂ - J x₂ (yStar x₁)) ≤ L_f ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    have hsq := hlip_y x₂ x₁ (yStar x₁) (yStar x₁)
    rw [hgy₁, sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
      norm_sub_rev x₂ x₁] at hsq
    exact (hpl x₂ (yStar x₁)).trans hsq
  have hlim_sq :
      ν * (ν * ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₂)‖ ^ 2) ≤
        (ν ^ 2 * L_f ^ 2 + L_f ^ 4) * ‖x₁ - x₂‖ ^ 2 := by
    refine mul_le_of_forall_lt hν (by positivity) fun ν' hν'pos hν'lt ↦ ?_
    obtain ⟨y₂', hy₂'f, -, hy₂'bd⟩ := exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt
      (hasLipschitzGrad_neg_snd_of_sq hLf hdy hlip_y x₂)
      (isPolyakLojasiewicz_neg_snd hν hbdd hpl x₂) hν'pos hν'lt (yStar x₁)
    have hgx_eq : gx x₂ (yStar x₂) = gx x₂ y₂' :=
      grad_eq_of_eq_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl (hyStar x₂)
        (neg_inj.1 hy₂'f)
    have hy_dist : ν * ν' * ‖yStar x₁ - y₂'‖ ^ 2 ≤ L_f ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hy₂'bd (mul_nonneg zero_le_two hν.le)
      rw [show -J x₂ (yStar x₁) - -plMaxEnvelope J x₂ = plMaxEnvelope J x₂ - J x₂ (yStar x₁)
        by ring] at hmul
      linarith
    have hgx_sq : ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₂)‖ ^ 2 ≤
        L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖yStar x₁ - y₂'‖ ^ 2) := by
      rw [hgx_eq]; exact hlip_x x₁ x₂ (yStar x₁) y₂'
    have hmul_gx := mul_le_mul_of_nonneg_left hgx_sq (mul_pos hν'pos hν).le
    have hν'_le : ν' * ν * L_f ^ 2 * ‖x₁ - x₂‖ ^ 2 ≤ ν * ν * L_f ^ 2 * ‖x₁ - x₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hν'lt.le hν.le) (sq_nonneg L_f))
        (sq_nonneg ‖x₁ - x₂‖)
    have hdist_mul := mul_le_mul_of_nonneg_left hy_dist (sq_nonneg L_f)
    linarith
  have hrhs_eq :
      (ν ^ 2 * L_f ^ 2 + L_f ^ 4) * ‖x₁ - x₂‖ ^ 2 = (ν * (L_env * ‖x₁ - x₂‖)) ^ 2 := by
    dsimp only [L_env]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hνne : ν ≠ 0 := hν.ne'
    field_simp
  rw [show ν * (ν * ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₂)‖ ^ 2) =
    (ν * ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₂)‖) ^ 2 by ring, hrhs_eq] at hlim_sq
  have hmul_le : ν * ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₂)‖ ≤ ν * (L_env * ‖x₁ - x₂‖) := by
    nlinarith [mul_nonneg hν.le (norm_nonneg (gx x₁ (yStar x₁) - gx x₂ (yStar x₂))),
      mul_nonneg hν.le (mul_nonneg hL_env_nn (norm_nonneg (x₁ - x₂)))]
  exact le_of_mul_le_mul_left hmul_le hν

/-- **Additive condition-number Lipschitz gradient of `plMaxEnvelope`**: under the hypotheses of
`hasLipschitzGrad_plMaxEnvelope_sqrt`, `plMaxEnvelope J` has `(L_f + (L_f / ν) * L_f)`-Lipschitz
gradient `x ↦ gx x (yStar x)`. -/
theorem hasLipschitzGrad_plMaxEnvelope
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {yStar : X → Y} (hyStar : ∀ x, J x (yStar x) = plMaxEnvelope J x) :
    TauCeti.HasLipschitzGrad (L_f + (L_f / ν) * L_f)
      (plMaxEnvelope J) (fun x ↦ gx x (yStar x)) := by
  refine (hasLipschitzGrad_plMaxEnvelope_sqrt hLf hν hdx hdy hlip_x hlip_y hbdd hpl hyStar).mono ?_
  have hκ : 0 ≤ L_f / ν := div_nonneg hLf hν.le
  have hsqrt : Real.sqrt (1 + (L_f / ν) ^ 2) ≤ 1 + L_f / ν := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + L_f / ν)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc L_f * Real.sqrt (1 + (L_f / ν) ^ 2)
      ≤ L_f * (1 + L_f / ν) := mul_le_mul_of_nonneg_left hsqrt hLf
    _ = L_f + (L_f / ν) * L_f := by ring

/-- **Envelope gradient approximation error via dual suboptimality**: whenever
`J x yStar = plMaxEnvelope J x`, every point `y : Y` satisfies
`‖gx x yStar - gx x y‖ ^ 2 ≤ (2 * L_f ^ 2 / ν) * (plMaxEnvelope J x - J x y)`. -/
theorem norm_grad_plMaxEnvelope_sub_sq_le
    (hLf : 0 ≤ L_f) (hν : 0 < ν)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hbdd : ∀ x, BddAbove (range (J x)))
    (hpl : ∀ x y, 2 * ν * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2)
    {x : X} {yStar : Y} (hyStar : J x yStar = plMaxEnvelope J x) (y : Y) :
    ‖gx x yStar - gx x y‖ ^ 2 ≤ (2 * L_f ^ 2 / ν) * (plMaxEnvelope J x - J x y) := by
  have hgap_nn : 0 ≤ plMaxEnvelope J x - J x y := sub_nonneg.2 (le_plMaxEnvelope (hbdd x) y)
  have hlim : ν * ‖gx x yStar - gx x y‖ ^ 2 ≤ 2 * L_f ^ 2 * (plMaxEnvelope J x - J x y) := by
    refine mul_le_of_forall_lt hν (by positivity) fun ν' hν'pos hν'lt ↦ ?_
    obtain ⟨yStar', hyStar'f, -, hyStar'bd⟩ :=
      exists_eq_and_norm_sub_sq_le_of_isPolyakLojasiewicz_lt
        (hasLipschitzGrad_neg_snd_of_sq hLf hdy hlip_y x)
        (isPolyakLojasiewicz_neg_snd hν hbdd hpl x) hν'pos hν'lt y
    have hgx_eq : gx x yStar = gx x yStar' :=
      grad_eq_of_eq_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl hyStar (neg_inj.1 hyStar'f)
    have hsq := hlip_x x x yStar' y
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, norm_sub_rev yStar' y,
      ← hgx_eq] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hν'pos.le
    rw [show -J x y - -plMaxEnvelope J x = plMaxEnvelope J x - J x y by ring] at hyStar'bd
    nlinarith [sq_nonneg L_f]
  rw [div_mul_eq_mul_div, le_div_iff₀' hν]
  exact hlim

end EnvelopeSmoothness

/-! ### Concrete quadratic saddle witness and condition-number sharpness on `ℝ` -/

section Witnesses

/-- Concrete quadratic saddle witness `J(x, y) = 10 x y - (1 / 2) y ^ 2` on `ℝ` with `L_f = √101`
and `ν = 1`: all smooth one-sided PL envelope hypotheses hold, `plMaxEnvelope J x = 50 * x ^ 2`,
and `plMaxEnvelope J` has `(√101 + 101)`-Lipschitz gradient `x ↦ 100 * x`. -/
theorem plMaxEnvelope_quadratic_witness :
    let J : ℝ → ℝ → ℝ := fun x y ↦ 10 * x * y - (1 / 2) * y ^ 2
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ 10 * y
    let gy : ℝ → ℝ → ℝ := fun x y ↦ 10 * x - y
    (∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x) ∧
    (∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y) ∧
    (∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ Real.sqrt 101 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
    (∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ Real.sqrt 101 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
    (∀ x, BddAbove (range (J x))) ∧
    (∀ x y, 2 * 1 * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2) ∧
    (∀ x, plMaxEnvelope J x = 50 * x ^ 2) ∧
    TauCeti.HasLipschitzGrad (Real.sqrt 101 + 101) (plMaxEnvelope J) (fun x ↦ 100 * x) := by
  dsimp only
  let J : ℝ → ℝ → ℝ := fun x y ↦ 10 * x * y - (1 / 2) * y ^ 2
  let gx : ℝ → ℝ → ℝ := fun _ y ↦ 10 * y
  let gy : ℝ → ℝ → ℝ := fun x y ↦ 10 * x - y
  have hdx : ∀ x y : ℝ, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x := fun x y ↦ by
    have hd : HasDerivAt (fun x' : ℝ ↦ 10 * x' * y - (1 / 2) * y ^ 2) (10 * y) x := by
      have hlin := (hasDerivAt_id' x).mul_const (10 * y)
      rw [show (fun x' : ℝ ↦ x' * (10 * y)) = (fun x' : ℝ ↦ 10 * x' * y) by ext; ring,
        one_mul] at hlin
      exact hlin.sub_const ((1 / 2) * y ^ 2)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [gx]
  have hdy : ∀ x y : ℝ, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y := fun x y ↦ by
    have hd : HasDerivAt (fun y' : ℝ ↦ 10 * x * y' - (1 / 2) * y' ^ 2) (10 * x - y) y := by
      have h1 := (hasDerivAt_id' y).const_mul (10 * x)
      have h2 := (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)
      exact (h1.sub h2).congr_deriv (by push_cast; ring)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [gy]
  have hlip_x : ∀ x₁ x₂ y₁ y₂ : ℝ,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ Real.sqrt 101 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ x₂ y₁ y₂ ↦ by
      simp only [gx, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101)]
      nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
  have hlip_y : ∀ x₁ x₂ y₁ y₂ : ℝ,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ Real.sqrt 101 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ x₂ y₁ y₂ ↦ by
      simp only [gy, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101)]
      nlinarith [sq_nonneg ((x₁ - x₂) + 10 * (y₁ - y₂))]
  have hmax : ∀ x : ℝ, IsMaxOn (J x) univ (10 * x) := fun x y _ ↦ by
    change J x y ≤ J x (10 * x); dsimp only [J]; nlinarith [sq_nonneg (y - 10 * x)]
  have hbdd : ∀ x : ℝ, BddAbove (range (J x)) := fun x ↦
    ⟨50 * x ^ 2, by rintro _ ⟨y, rfl⟩; dsimp only [J]; nlinarith [sq_nonneg (y - 10 * x)]⟩
  have henv : ∀ x : ℝ, plMaxEnvelope J x = 50 * x ^ 2 := fun x ↦ by
    rw [plMaxEnvelope_eq_of_isMaxOn (hmax x)]; dsimp only [J]; ring
  have hpl : ∀ x y : ℝ, 2 * 1 * (plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2 := fun x y ↦ by
    rw [henv x, Real.norm_eq_abs, sq_abs]; dsimp only [J, gy]; linarith [sq_nonneg (10 * x - y)]
  have hsmooth :
      TauCeti.HasLipschitzGrad (Real.sqrt 101 + 101) (plMaxEnvelope J) (fun x ↦ 100 * x) := by
    have hs := hasLipschitzGrad_plMaxEnvelope (Real.sqrt_nonneg 101) zero_lt_one
      hdx hdy hlip_x hlip_y hbdd hpl (yStar := fun x ↦ 10 * x) (fun x ↦ by
        rw [henv x]; dsimp only [J]; ring)
    have hconst : Real.sqrt 101 + (Real.sqrt 101 / 1) * Real.sqrt 101 = Real.sqrt 101 + 101 := by
      rw [div_one, ← sq, Real.sq_sqrt (by norm_num)]
    rwa [hconst, show (fun x : ℝ ↦ gx x (10 * x)) = (fun x : ℝ ↦ 100 * x) by ext; simp [gx]; ring]
      at hs
  exact ⟨hdx, hdy, hlip_x, hlip_y, hbdd, hpl, henv, hsmooth⟩

/-- **Sharpness against halving the `κ L_f` term**: for `J(x, y) = 10 x y - (1 / 2) y ^ 2` on `ℝ`
(`L_f = √101`, `ν = 1`, `κ L_f = 101`), the envelope `plMaxEnvelope J` with gradient
`x ↦ 100 * x` fails `HasLipschitzGrad (√101 + 101 / 2)`. -/
theorem not_hasLipschitzGrad_plMaxEnvelope_half_kappa_witness :
    ¬ TauCeti.HasLipschitzGrad (Real.sqrt 101 + 101 / 2)
        (plMaxEnvelope (fun x y : ℝ ↦ 10 * x * y - (1 / 2) * y ^ 2)) (fun x ↦ 100 * x) := by
  intro h
  have hlip := h.lipschitz 1 0
  simp only [mul_one, mul_zero, sub_zero, Real.norm_eq_abs] at hlip
  rw [show |(100 : ℝ)| = 100 by norm_num, show |(1 : ℝ)| = 1 by norm_num, mul_one] at hlip
  have hsqrt_le : Real.sqrt 101 ≤ 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

end Witnesses

end Optimization

end
