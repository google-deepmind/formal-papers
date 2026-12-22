module
public import PaperLib.Analysis.Holder.SmoothCovering
public import PaperLib.MeasureTheory.OptimalTransport.SubgaussianEntropic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Derivative Bounds for Compact and Subgaussian Entropic Potentials
Faà di Bruno derivative bounds on compact and subgaussian domains for normalized quadratic
Schrödinger potentials and small-`σ` sharpness of shifted derivative estimates.

## Main declarations
- `MeasureTheory.IsNormalizedSchroedingerPair.oscillation_and_deriv_bounds_of_compact`:
  `D_Ω`-Lipschitz continuity, uniform `(3/2) D_Ω²` bound, and `(1 + D_Ω)^k` partial derivative
  bounds on `convexHull ℝ Ω` for compactly supported probability measures.
- `MeasureTheory.IsNormalizedSchroedingerPair.shifted_le_subgaussian`,
  `MeasureTheory.IsNormalizedSchroedingerPair.shifted_and_deriv_bounds_subgaussian`:
  one-sided linear upper bound and piecewise polynomial and derivative bounds for `f - ‖·‖²/2` and
  `g - ‖·‖²/2` under `IsEuclideanSubgaussian σ` across all `σ > 0`.
- `MeasureTheory.IsNormalizedSchroedingerPair.polynomial_and_deriv_bounds_subgaussian`:
  global polynomial growth bounds `|f x| ≤ C₀ (1 + σ⁴)(1 + ‖x‖²)` and
  `|D^α f x| ≤ C_k (1 + σ^(3k))(1 + ‖x‖^k)` (`1 ≤ |α| ≤ k`) across all `σ > 0`.
- `MeasureTheory.not_uniform_small_sigma_shifted_deriv_bound`: two-Dirac counterexample at `d = 1`,
  `k = 1` refuting uniform `σ(σ + σ²)` / `σ(√(σ|x|) + σ|x|)` bounds as `σ → 0⁺`.

## References

* Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed, *An
  improved central limit theorem and fast convergence rates for entropic transportation costs*,
  arXiv:2204.09105 (2023) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
namespace MeasureTheory
open Filter ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
/-! ### 1. Iterated Derivatives of `-log` and Laplace Kernels -/
private lemma eqOn_iteratedDeriv_neg_log :
    ∀ n : ℕ, EqOn (iteratedDeriv (n + 1) (fun t : ℝ ↦ -Real.log t))
      (fun t : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * (t⁻¹) ^ (n + 1)) (Ioi 0)
  | 0 => fun t ht ↦ by
    have ht0 : t ≠ 0 := (mem_Ioi.1 ht).ne'
    have hd0 : HasDerivAt (fun u : ℝ ↦ -Real.log u) (-t⁻¹) t := (Real.hasDerivAt_log ht0).neg
    rw [iteratedDeriv_one, hd0.deriv]; simp
  | n + 1 => fun t ht ↦ by
    have ht0 : t ≠ 0 := (mem_Ioi.1 ht).ne'
    have hev : iteratedDeriv (n + 1) (fun u : ℝ ↦ -Real.log u) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * (u⁻¹) ^ (n + 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) (eqOn_iteratedDeriv_neg_log n)
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq]
    have hd_inv : HasDerivAt (fun u : ℝ ↦ (u⁻¹) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (t⁻¹) ^ n * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht0).pow (n + 1)
    rw [(hd_inv.const_mul ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ))).deriv,
      show (t ^ 2)⁻¹ = (t⁻¹) ^ 2 from (inv_pow t 2).symm, Nat.factorial_succ]
    push_cast; ring

private lemma norm_iteratedFDerivWithin_neg_log_one_le (k i : ℕ) (hik : i ≤ k) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ ↦ -Real.log t) (Ioi (0 : ℝ)) 1‖ ≤ (k.factorial : ℝ) := by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 zero_lt_one)]
  rcases i with _ | n
  · simp
  · rw [eqOn_iteratedDeriv_neg_log n (mem_Ioi.2 zero_lt_one)]
    simp only [inv_one, one_pow, mul_one, norm_mul, norm_pow, norm_neg, norm_one, one_mul,
      Real.norm_natCast]
    exact_mod_cast Nat.factorial_le (Nat.le_of_succ_le hik)

private lemma norm_iteratedFDeriv_half_norm_sq_le {d : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ i (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) u‖ ≤ (1 + ‖u‖) ^ i := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hq_eq : q = fun x : E ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2 := by ext x; dsimp only [q]; ring
  have hfderiv_q : fderiv ℝ q = fun x : E ↦ innerSL ℝ x := by
    ext x v
    have hd : HasFDerivAt q ((2⁻¹ : ℝ) • (2 • innerSL ℝ x)) x := by
      rw [hq_eq]; exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2⁻¹ : ℝ)
    rw [hd.fderiv]; simp
  have hfderiv2_q : fderiv ℝ (fderiv ℝ q) = fun _ : E ↦ innerSL ℝ (E := E) := by
    ext x v w; rw [hfderiv_q, (innerSL ℝ (E := E)).hasFDerivAt.fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  match i with
  | 0 => omega
  | 1 =>
    rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := q) (x := u) w,
      iteratedFDeriv_zero_apply, hfderiv_q]
    simp only [Fin.last, innerSL_apply_apply, Real.norm_eq_abs, Fin.prod_univ_one, pow_one]
    exact (abs_real_inner_le_norm u (w 0)).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) (norm_nonneg _))
  | 2 =>
    have hval : iteratedFDeriv ℝ 2 q u w = ⟪w 0, w 1⟫ := by
      rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 1) (f := q) (x := u) w,
        iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := fderiv ℝ q) (x := u) (Fin.init w),
        iteratedFDeriv_zero_apply, hfderiv2_q]
      simp only [Fin.init, Fin.last]; rfl
    rw [hval, Real.norm_eq_abs, Fin.prod_univ_two]
    exact (abs_real_inner_le_norm (w 0) (w 1)).trans (le_mul_of_one_le_left
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by nlinarith [norm_nonneg u]))
  | m + 3 =>
    have hconst : iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q)) u = 0 := by
      rw [hfderiv2_q]
      exact congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero m)
        (innerSL ℝ (E := E))) u
    have hval : iteratedFDeriv ℝ (m + 3) q u w = 0 := by
      rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 2) (f := q) (x := u) w,
        iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := fderiv ℝ q) (x := u)
          (Fin.init w), hconst]; rfl
    rw [hval, norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma norm_iteratedFDeriv_exp_inner_le {d : ℕ} (j : ℕ) (y x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp ⟪y, z⟫) x‖ ≤
      (j.factorial : ℝ) * Real.exp ⟪y, x⟫ * ‖y‖ ^ j := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ y
  have hL_c : ContDiff ℝ (⊤ : ℕ∞) L := L.contDiff
  have hexp_c : ContDiff ℝ (⊤ : ℕ∞) Real.exp := Real.contDiff_exp
  have hL_norm : ‖L‖ ≤ ‖y‖ :=
    L.opNorm_le_bound (norm_nonneg y) fun v ↦ by simpa [L] using abs_real_inner_le_norm y v
  have hexp_deriv : ∀ m : ℕ, ‖iteratedFDeriv ℝ m Real.exp (L x)‖ ≤ Real.exp ⟪y, x⟫ := fun m ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
    have hit : deriv^[m] Real.exp = Real.exp := by
      induction m with
      | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
    rw [hit, Real.norm_of_nonneg (Real.exp_nonneg _)]; rfl
  have hL_deriv : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i L x‖ ≤ ‖y‖ ^ i := by
    intro i hi1 _
    match i with
    | 0 => omega
    | 1 => rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]; exact hL_norm
    | m + 2 =>
      rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ (L : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
      positivity
  exact norm_iteratedFDeriv_comp_le hexp_c hL_c (WithTop.coe_le_coe.2 le_top) x
    (fun m _ ↦ hexp_deriv m) hL_deriv

private lemma continuous_iteratedFDeriv_exp_inner {d : ℕ} (i : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ i (fun z ↦ Real.exp ⟪y, z⟫) x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : ∀ (y z : E) (v : Fin i → E),
      iteratedFDeriv ℝ i (fun w ↦ Real.exp ⟪y, w⟫) z v =
        Real.exp ⟪y, z⟫ * ∏ r : Fin i, ⟪y, v r⟫ := by
    intro y
    induction i with
    | zero => intro z v; simp
    | succ m ih =>
      intro z v
      have hfun : (fun w : E ↦ iteratedFDeriv ℝ m (fun u ↦ Real.exp ⟪y, u⟫) w (Fin.tail v)) =
          fun w ↦ (∏ r : Fin m, ⟪y, Fin.tail v r⟫) * Real.exp ⟪y, w⟫ := by
        ext w; rw [ih w (Fin.tail v), mul_comm]
      have h_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun u : E ↦ Real.exp ⟪y, u⟫) :=
        Real.contDiff_exp.comp (innerSL ℝ y).contDiff
      have hdiff : DifferentiableAt ℝ
          (iteratedFDeriv ℝ m (fun u : E ↦ Real.exp ⟪y, u⟫)) z :=
        h_smooth.differentiable_iteratedFDeriv (m := m)
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)) z
      rw [hdiff.iteratedFDeriv_succ_apply_left', hfun]
      have hd_in : HasFDerivAt (fun w : E ↦ Real.exp ⟪y, w⟫)
          (Real.exp ⟪y, z⟫ • innerSL ℝ y) z :=
        (Real.hasDerivAt_exp ((innerSL ℝ y) z)).comp_hasFDerivAt z (innerSL ℝ y).hasFDerivAt
      rw [(hd_in.const_mul (∏ r : Fin m, ⟪y, Fin.tail v r⟫)).fderiv]
      simp [Fin.prod_univ_succ, Fin.tail, mul_assoc, mul_left_comm, mul_comm]
  have hmap : (fun y : E ↦ iteratedFDeriv ℝ i (fun z ↦ Real.exp ⟪y, z⟫) x) =
      fun y ↦ Real.exp ⟪y, x⟫ •
        ContinuousMultilinearMap.compContinuousLinearMapLRight
          (ContinuousMultilinearMap.mkPiRing ℝ (Fin i) (1 : ℝ))
          (fun _ ↦ innerSL ℝ y) := by
    ext y v
    rw [heq y x v, smul_apply, ContinuousMultilinearMap.compContinuousLinearMapLRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply]
    simp
  rw [hmap]
  exact (Real.continuous_exp.comp (continuous_id.inner continuous_const)).smul
    ((map_continuous (ContinuousMultilinearMap.compContinuousLinearMapLRight _)).comp
      (continuous_pi fun _ ↦ (innerSL ℝ).continuous))

private lemma laplace_smooth_and_deriv {d : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_m : Measurable ψ)
    (hdom : ∀ R : ℝ, 0 ≤ R → ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable φ Q ∧ ∀ᵐ y ∂Q, Real.exp (ψ y + R * ‖y‖) ≤ φ y) :
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, Real.exp (ψ y + ⟪x, y⟫) ∂Q
    ContDiff ℝ (⊤ : ℕ∞) W ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ),
        ‖iteratedFDeriv ℝ j W x₀‖ ≤
          ∫ y, Real.exp (ψ y + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j) ∂Q := by
  intro W
  let E := EuclideanSpace ℝ (Fin d)
  let F : E → E → ℝ := fun x y ↦ Real.exp (ψ y) • Real.exp ⟪y, x⟫
  have hW_F : W = fun x ↦ ∫ y, F x y ∂Q := by
    ext x; dsimp only [W, F, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [real_inner_comm y x, ← Real.exp_add]
  have hp_eq : ∀ (x y : E) (i : ℕ),
      iteratedFDeriv ℝ i (F · y) x =
        Real.exp (ψ y) • iteratedFDeriv ℝ i (fun z ↦ Real.exp ⟪y, z⟫) x := fun x y i ↦ by
    have hc_at : ContDiffAt ℝ i (fun z ↦ Real.exp ⟪y, z⟫) x :=
      ((Real.contDiff_exp.comp (innerSL ℝ y).contDiff : ContDiff ℝ (⊤ : ℕ∞) _).contDiffAt).of_le
        (WithTop.coe_le_coe.2 le_top)
    exact iteratedFDeriv_const_smul_apply (a := Real.exp (ψ y)) hc_at
  have hp_meas : ∀ (x : E) (i : ℕ),
      AEStronglyMeasurable (fun y ↦ ftaylorSeries ℝ (F · y) x i) Q := fun x i ↦ by
    change AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ i (F · y) x) Q
    simp_rw [hp_eq x _ i]
    exact (hψ_m.exp.aestronglyMeasurable).smul
      (continuous_iteratedFDeriv_exp_inner i x).aestronglyMeasurable
  have hpt_F : ∀ (x y : E) (i : ℕ), ‖ftaylorSeries ℝ (F · y) x i‖ ≤
      Real.exp (ψ y + ⟪x, y⟫) * ((i.factorial : ℝ) * ‖y‖ ^ i) := fun x y i ↦ by
    change ‖iteratedFDeriv ℝ i (F · y) x‖ ≤ _
    rw [hp_eq x y i, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_exp_inner_le i y x)
      (Real.exp_nonneg _)).trans_eq (by rw [real_inner_comm y x, Real.exp_add]; ring)
  have hpow_exp : ∀ (y : E) (i : ℕ), ‖y‖ ^ i ≤ (i.factorial : ℝ) * Real.exp (i * ‖y‖) :=
    fun y i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp
      · have h1 := Real.pow_div_factorial_le_exp (i * ‖y‖) (by positivity) i
        rw [div_le_iff₀ (by positivity), mul_pow, mul_comm (Real.exp _) _] at h1
        exact (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (by exact_mod_cast (Nat.succ_le_of_lt hi_pos) : (1 : ℝ) ≤ i))).trans h1
  choose φ hφ_int hφ_ae using fun R : ℝ ↦ hdom (max 0 R) (le_max_left _ _)
  have hball_ft : ∀ z₀ : E,
      HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ ∫ y, F x y ∂Q)
        (fun x i ↦ ∫ y, ftaylorSeries ℝ (F · y) x i ∂Q) (Metric.ball z₀ 1) := fun z₀ ↦ by
    let bound : ℕ → E → ℝ := fun i y ↦ (i.factorial : ℝ) ^ 2 * φ (‖z₀‖ + 1 + i) y
    have hae_all : ∀ᵐ y ∂Q, ∀ i : ℕ,
        Real.exp (ψ y + (‖z₀‖ + 1 + i) * ‖y‖) ≤ φ (‖z₀‖ + 1 + i) y :=
      ae_all_iff.2 fun i ↦ by
        have hm : max 0 (‖z₀‖ + 1 + i) = ‖z₀‖ + 1 + i := max_eq_right (by positivity)
        simpa [hm] using hφ_ae (‖z₀‖ + 1 + i)
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound) Metric.isOpen_ball
      (fun x _ i _ ↦ hp_meas x i) (hae_all.mono fun y hy x hx i _ ↦ ?_)
      (fun i _ ↦ (hφ_int (‖z₀‖ + 1 + i)).const_mul ((i.factorial : ℝ) ^ 2))
      (ae_of_all _ fun y ↦ ((Real.contDiff_exp.comp (innerSL ℝ y).contDiff).const_smul
        (Real.exp (ψ y))).ftaylorSeries.hasFTaylorSeriesUpToOn _)
    have hx_n : ‖x‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖x - z₀‖ < 1 := by simpa [dist_eq_norm] using hx
      linarith [norm_sub_norm_le x z₀]
    refine (hpt_F x y i).trans ?_
    have hexp_xy : Real.exp (ψ y + ⟪x, y⟫) * Real.exp (i * ‖y‖) ≤ φ (‖z₀‖ + 1 + i) y := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.2 ?_).trans (hy i)
      have hin : ⟪x, y⟫ ≤ (‖z₀‖ + 1) * ‖y‖ :=
        (real_inner_le_norm x y).trans
          (by linarith [mul_le_mul_of_nonneg_right hx_n (norm_nonneg y)])
      linarith
    calc Real.exp (ψ y + ⟪x, y⟫) * ((i.factorial : ℝ) * ‖y‖ ^ i)
      _ ≤ Real.exp (ψ y + ⟪x, y⟫) *
            ((i.factorial : ℝ) * ((i.factorial : ℝ) * Real.exp (i * ‖y‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hpow_exp y i) (by positivity)) (Real.exp_nonneg _)
      _ = (i.factorial : ℝ) ^ 2 * (Real.exp (ψ y + ⟪x, y⟫) * Real.exp (i * ‖y‖)) := by ring
      _ ≤ bound i y := mul_le_mul_of_nonneg_left hexp_xy (by positivity)
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W := by
    rw [hW_F, contDiff_iff_contDiffAt]; intro z₀
    have hz₀_m : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self zero_lt_one
    have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ∫ y, F x y ∂Q) (Metric.ball z₀ 1) :=
      fun x hx _ _ ↦ ⟨Metric.ball z₀ 1,
        (insert_eq_of_mem hx).symm ▸ self_mem_nhdsWithin, _, (hball_ft z₀).of_le (by simp)⟩
    exact (hcd_on z₀ hz₀_m).contDiffAt (Metric.isOpen_ball.mem_nhds hz₀_m)
  refine ⟨hW_smooth, fun x₀ j ↦ ?_⟩
  have hx₀_m : x₀ ∈ Metric.ball x₀ 1 := Metric.mem_ball_self zero_lt_one
  have hft_eq : (∫ y, ftaylorSeries ℝ (F · y) x₀ j ∂Q) = iteratedFDeriv ℝ j W x₀ := by
    rw [hW_F]
    exact ((hball_ft x₀).eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp)
      Metric.isOpen_ball.uniqueDiffOn hx₀_m).trans
      (iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hx₀_m)
  have hrhs_int : Integrable (fun y ↦
      Real.exp (ψ y + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j)) Q := by
    have hm : max 0 (‖x₀‖ + j) = ‖x₀‖ + j := max_eq_right (by positivity)
    have hae := hφ_ae (‖x₀‖ + j)
    rw [hm] at hae
    refine ((hφ_int (‖x₀‖ + j)).const_mul ((j.factorial : ℝ) ^ 2)).mono'
      (((hψ_m.add (continuous_const.inner continuous_id).measurable).exp.mul
        (by fun_prop : Measurable fun y : E ↦ (j.factorial : ℝ) * ‖y‖ ^ j)).aestronglyMeasurable)
      (hae.mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]
    calc Real.exp (ψ y + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j)
      _ ≤ Real.exp (ψ y + ⟪x₀, y⟫) *
            ((j.factorial : ℝ) * ((j.factorial : ℝ) * Real.exp (j * ‖y‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hpow_exp y j) (by positivity)) (Real.exp_nonneg _)
      _ = (j.factorial : ℝ) ^ 2 * Real.exp (ψ y + ⟪x₀, y⟫ + j * ‖y‖) := by
          rw [Real.exp_add (ψ y + ⟪x₀, y⟫) (j * ‖y‖)]; ring
      _ ≤ (j.factorial : ℝ) ^ 2 * φ (‖x₀‖ + j) y :=
          mul_le_mul_of_nonneg_left
            ((Real.exp_le_exp.2 (by linarith [real_inner_le_norm x₀ y])).trans hy) (by positivity)
  rw [← hft_eq]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (hrhs_int.mono' (hp_meas x₀ j).norm (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_F x₀ y j)) hrhs_int (hpt_F x₀ · j))

private lemma IsSchroedingerPotentialPair.swap {d : ℕ} {ε : ℝ≥0}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsSchroedingerPotentialPair ε P Q f g) :
    IsSchroedingerPotentialPair ε Q P g f := by
  rcases h with ⟨hf_m, hg_m, hf_i, hg_i, hrow, hcol⟩
  refine ⟨hg_m, hf_m, hg_i, hf_i, fun y ↦ ?_, fun x ↦ ?_⟩
  · have heq : (fun x ↦ Real.exp ((g y + f x - ‖y - x‖ ^ 2 / 2) / ε)) =
        fun x ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) := by
      ext x; rw [norm_sub_rev]; congr 2; ring
    rw [heq]; exact hcol y
  · have heq : (fun y ↦ Real.exp ((g y + f x - ‖y - x‖ ^ 2 / 2) / ε)) =
        fun y ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) := by
      ext y; rw [norm_sub_rev]; congr 2; ring
    rw [heq]; exact hrow x

private lemma IsNormalizedSchroedingerPair.swap {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsNormalizedSchroedingerPair ε P Q f g) :
    IsNormalizedSchroedingerPair ε Q P g f := by
  have hswap := h.1.swap
  have heq1 := (h.1.entropicTransportCost_toReal_eq hε).2
  have heq2 := (hswap.entropicTransportCost_toReal_eq hε).2
  have hcost : (TauCeti.entropicTransportCost quadraticTransportCost ε Q P).toReal =
      (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal := by linarith
  exact ⟨hswap, hcost ▸ h.2.2, hcost ▸ h.2.1⟩

private lemma euclidPartialDeriv_add {d : ℕ} (α : Fin d → ℕ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) f₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (fun z ↦ f₁ z + f₂ z) x =
      Analysis.euclideanPartialDeriv α f₁ x + Analysis.euclideanPartialDeriv α f₂ x := by
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
    Analysis.euclideanPartialDeriv_def]
  change iteratedFDeriv ℝ (∑ i, α i) (f₁ + f₂) x _ = _
  rw [iteratedFDeriv_add_apply
      (h₁.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (h₂.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    add_apply]

private lemma euclidPartialDeriv_sub {d : ℕ} (α : Fin d → ℕ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) f₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (fun z ↦ f₁ z - f₂ z) x =
      Analysis.euclideanPartialDeriv α f₁ x - Analysis.euclideanPartialDeriv α f₂ x := by
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
    Analysis.euclideanPartialDeriv_def]
  change iteratedFDeriv ℝ (∑ i, α i) (f₁ - f₂) x _ = _
  rw [iteratedFDeriv_sub_apply
      (h₁.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (h₂.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    sub_apply]

private lemma euclidPartialDeriv_const_add {d : ℕ} {α : Fin d → ℕ} (hα : 1 ≤ ∑ i, α i)
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (fun z ↦ c + f z) x =
      Analysis.euclideanPartialDeriv α f x := by
  have hne : ∑ i, α i ≠ 0 := by omega
  rw [euclidPartialDeriv_add α contDiff_const hf x, Analysis.euclideanPartialDeriv_const]
  simp [hne]

/-! ### 2. Compact-Support Oscillation and Derivative Bounds -/
private lemma compact_potential_bounds_left {d : ℕ} (k : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsNormalizedSchroedingerPair 1 P Q f g) :
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x ∈ convexHull ℝ Ω, ∀ x' ∈ convexHull ℝ Ω,
        |f x - f x'| ≤ Metric.diam Ω * ‖x - x'‖) ∧
      (∀ x ∈ convexHull ℝ Ω, |f x| ≤ (3 / 2 : ℝ) * Metric.diam Ω ^ 2) ∧
      (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
        ∀ x ∈ convexHull ℝ Ω,
          |Analysis.euclideanPartialDeriv α f x| ≤
            ((k.factorial : ℝ) ^ (k + 2) + 1) * (1 + Metric.diam Ω) ^ k) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hdiam_conv : ∀ x ∈ convexHull ℝ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D := fun x hx y hy ↦ by
    have hsub : Ω ⊆ Metric.closedBall y D := fun z hz ↦
      Metric.mem_closedBall.2 (Metric.dist_le_diam_of_mem hΩ.isBounded hz hy)
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      convexHull_min hsub (convex_closedBall y D) hx
  have hQ_ae_Ω : ∀ᵐ y ∂Q, y ∈ Ω := ae_iff.2 hQΩ
  have hP_ae_Ω : ∀ᵐ x ∂P, x ∈ Ω := ae_iff.2 hPΩ
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  let R_bdd : ℝ := max 1 (‖y₀‖ + D)
  have hy_Rbdd : ∀ y ∈ Ω, ‖y‖ ≤ R_bdd := fun y hy ↦ by
    have hd1 : ‖y - y₀‖ ≤ D := Metric.dist_le_diam_of_mem hΩ.isBounded hy hy₀
    exact (by linarith [norm_sub_norm_le y y₀] : ‖y‖ ≤ ‖y₀‖ + D).trans (le_max_right _ _)
  have hrow1 : ∀ x : E, Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
      ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := fun x ↦ by
    simpa using hfg.1.2.2.2.2.1 x
  have hcol1 : ∀ y : E, Integrable (fun x ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) P ∧
      ∫ x, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂P = 1 := fun y ↦ by
    simpa using hfg.1.2.2.2.2.2 y
  have hg_up_ae : ∀ᵐ y ∂Q, g y ≤ D ^ 2 / 2 := by
    refine hQ_ae_Ω.mono fun y hy ↦ ?_
    have hint_sq : Integrable (fun x ↦ ‖x - y‖ ^ 2 / 2) P :=
      (integrable_const (D ^ 2 / 2)).mono' (by fun_prop) (hP_ae_Ω.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _)
            (Metric.dist_le_diam_of_mem hΩ.isBounded hx hy) 2) zero_le_two)
    have hint_fg : Integrable (fun x ↦ f x + g y) P := hfg.1.2.2.1.add (integrable_const (g y))
    have hint_x : Integrable (fun x ↦ f x + g y - ‖x - y‖ ^ 2 / 2) P := hint_fg.sub hint_sq
    have h1 : ∫ x, (1 + (f x + g y - ‖x - y‖ ^ 2 / 2)) ∂P ≤ 1 :=
      (integral_mono ((integrable_const 1).add hint_x) (hcol1 y).1 fun x ↦ by
        simp only [Pi.add_apply]
        linarith [Real.add_one_le_exp (f x + g y - ‖x - y‖ ^ 2 / 2)]).trans_eq (hcol1 y).2
    have hi1 : ∫ x, (1 + (f x + g y - ‖x - y‖ ^ 2 / 2)) ∂P =
        1 + ((∫ x, f x ∂P + g y) - ∫ x, ‖x - y‖ ^ 2 / 2 ∂P) := by
      rw [integral_add (integrable_const 1) hint_x, integral_sub hint_fg hint_sq,
        integral_add hfg.1.2.2.1 (integrable_const (g y)), integral_const, integral_const]
      simp
    have hfP_nn : 0 ≤ ∫ x, f x ∂P := by rw [hfg.2.1]; positivity
    have hsq_le : ∫ x, (‖x - y‖ ^ 2 / 2) ∂P ≤ D ^ 2 / 2 :=
      (integral_mono_ae hint_sq (integrable_const _) (hP_ae_Ω.mono fun x hx ↦
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _)
            (Metric.dist_le_diam_of_mem hΩ.isBounded hx hy) 2) zero_le_two)).trans_eq
        (by rw [integral_const]; simp; rfl)
    linarith
  have hshift_lap : ∀ x₀ : E,
      (∀ x, ∫ u, Real.exp ((f x₀ + g (u + x₀) - ‖u‖ ^ 2 / 2) + ⟪x - x₀, u⟫)
        ∂Q.map (fun y ↦ y - x₀) = Real.exp (f x₀ - f x + ‖x - x₀‖ ^ 2 / 2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∫ u, Real.exp ((f x₀ + g (u + x₀) - ‖u‖ ^ 2 / 2) + ⟪z, u⟫)
        ∂Q.map (fun y ↦ y - x₀)) ∧
      ∀ j : ℕ, ‖iteratedFDeriv ℝ j
          (fun z ↦ ∫ u, Real.exp ((f x₀ + g (u + x₀) - ‖u‖ ^ 2 / 2) + ⟪z, u⟫)
            ∂Q.map (fun y ↦ y - x₀)) 0‖ ≤
        ∫ y, Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) *
          ((j.factorial : ℝ) * ‖y - x₀‖ ^ j) ∂Q := by
    intro x₀
    let Q' := Q.map (fun y ↦ y - x₀)
    let ψ : E → ℝ := fun u ↦ f x₀ + g (u + x₀) - ‖u‖ ^ 2 / 2
    have hT_m : Measurable (fun y : E ↦ y - x₀) := measurable_id.sub measurable_const
    have hψ_m : Measurable ψ :=
      ((measurable_const.add (hfg.1.2.1.comp (measurable_id.add measurable_const))).sub
        (((measurable_norm).pow_const 2).div_const 2))
    have hdom' : ∀ R : ℝ, 0 ≤ R → ∃ φ : E → ℝ,
        Integrable φ Q' ∧ ∀ᵐ u ∂Q', Real.exp (ψ u + R * ‖u‖) ≤ φ u := fun R hR ↦ by
      have : IsProbabilityMeasure Q' :=
        (Measure.isProbabilityMeasure_map_iff hT_m.aemeasurable).2 inferInstance
      refine ⟨fun _ ↦ Real.exp (f x₀ + D ^ 2 / 2 + R * (R_bdd + ‖x₀‖)), integrable_const _, ?_⟩
      dsimp only [Q']
      have hm_le : MeasurableSet {u : E |
          Real.exp (ψ u + R * ‖u‖) ≤ Real.exp (f x₀ + D ^ 2 / 2 + R * (R_bdd + ‖x₀‖))} :=
        measurableSet_le
          ((hψ_m.add (measurable_const.mul measurable_norm)).exp) measurable_const
      rw [ae_map_iff hT_m.aemeasurable hm_le]
      filter_upwards [hQ_ae_Ω, hg_up_ae] with y hy hy_up
      have hy_mem : y ∈ Ω := hy
      have hy_g : g y ≤ D ^ 2 / 2 := hy_up
      dsimp only [ψ]
      rw [sub_add_cancel]
      refine Real.exp_le_exp.2 ?_
      have h1 : R * ‖y - x₀‖ ≤ R * (R_bdd + ‖x₀‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_sub_le y x₀, hy_Rbdd y hy_mem]) hR
      linarith [sq_nonneg ‖y - x₀‖]
    obtain ⟨hW_smooth, hW_der⟩ := laplace_smooth_and_deriv hψ_m hdom'
    have hW_val : ∀ x : E, ∫ u, Real.exp (ψ u + ⟪x - x₀, u⟫) ∂Q' =
        Real.exp (f x₀ - f x + ‖x - x₀‖ ^ 2 / 2) := fun x ↦ by
      dsimp only [Q']
      have hm1 : AEStronglyMeasurable (fun u : E ↦ Real.exp (ψ u + ⟪x - x₀, u⟫))
          (Q.map (fun y ↦ y - x₀)) :=
        ((hψ_m.add (innerSL ℝ (x - x₀)).continuous.measurable).exp).aestronglyMeasurable
      rw [integral_map hT_m.aemeasurable hm1]
      have hfn : (fun y : E ↦ Real.exp (ψ (y - x₀) + ⟪x - x₀, y - x₀⟫)) =
          fun y ↦ Real.exp (f x₀ - f x + ‖x - x₀‖ ^ 2 / 2) *
            Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) := by
        ext y; dsimp only [ψ]; rw [sub_add_cancel, ← Real.exp_add]; congr 1
        have hxy : x - x₀ - (y - x₀) = x - y := by abel
        have hns : ‖x - y‖ ^ 2 = ‖x - x₀‖ ^ 2 - 2 * ⟪x - x₀, y - x₀⟫ + ‖y - x₀‖ ^ 2 := by
          rw [← hxy]; exact norm_sub_sq_real (x - x₀) (y - x₀)
        linarith
      rw [hfn, integral_const_mul, (hrow1 x).2, mul_one]
    refine ⟨hW_val, hW_smooth, fun j ↦ (hW_der 0 j).trans_eq ?_⟩
    dsimp only [Q']
    have hm2 : AEStronglyMeasurable
        (fun u : E ↦ Real.exp (ψ u + ⟪(0 : E), u⟫) * ((j.factorial : ℝ) * ‖u‖ ^ j))
        (Q.map (fun y ↦ y - x₀)) :=
      (((hψ_m.add (innerSL ℝ (0 : E)).continuous.measurable).exp).mul
        (by fun_prop : Measurable fun u : E ↦ (j.factorial : ℝ) * ‖u‖ ^ j)).aestronglyMeasurable
    rw [integral_map hT_m.aemeasurable hm2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [ψ]; rw [sub_add_cancel, inner_zero_left, add_zero, norm_sub_rev x₀ y]
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    obtain ⟨hW0_eq, hW0_smooth, -⟩ := hshift_lap 0
    let W₀ : E → ℝ := fun z ↦
      ∫ u, Real.exp ((f 0 + g (u + 0) - ‖u‖ ^ 2 / 2) + ⟪z, u⟫) ∂Q.map (fun y ↦ y - 0)
    have hW₀_val : ∀ x : E, W₀ x = Real.exp (f 0 - f x + ‖x‖ ^ 2 / 2) := fun x ↦ by
      have h := hW0_eq x; rw [sub_zero] at h; exact h
    have hf_eq : f = fun x ↦ f 0 + ‖x‖ ^ 2 / 2 - Real.log (W₀ x) := by
      ext x; rw [hW₀_val x, Real.log_exp]; ring
    rw [hf_eq]
    exact (contDiff_const.add ((contDiff_norm_sq ℝ).div_const 2)).sub
      (hW0_smooth.log fun x ↦ by change W₀ x ≠ 0; rw [hW₀_val x]; exact (Real.exp_pos _).ne')
  have hlip_step : ∀ x ∈ convexHull ℝ Ω, ∀ x' ∈ convexHull ℝ Ω,
      f x' - f x ≤ D * ‖x - x'‖ := fun x hx x' hx' ↦ by
    have hae : (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) ≤ᵐ[Q]
        fun y ↦ Real.exp (f x - f x' + D * ‖x - x'‖) *
          Real.exp (f x' + g y - ‖x' - y‖ ^ 2 / 2) := by
      filter_upwards [hQ_ae_Ω] with y hy
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hxy : ‖x - y‖ ≤ D := hdiam_conv x hx y hy
      have hx'y : ‖x' - y‖ ≤ D := hdiam_conv x' hx' y hy
      have hdiff_n : ‖x' - y‖ - ‖x - y‖ ≤ ‖x' - x‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (x' - y) (x - y)
      have hsq_diff : ‖x' - y‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 2 ≤ D * ‖x - x'‖ := by
        rw [norm_sub_rev x x']
        calc ‖x' - y‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 2
          _ = ((‖x' - y‖ + ‖x - y‖) / 2) * (‖x' - y‖ - ‖x - y‖) := by ring
          _ ≤ ((‖x' - y‖ + ‖x - y‖) / 2) * ‖x' - x‖ :=
              mul_le_mul_of_nonneg_left hdiff_n (by positivity)
          _ ≤ D * ‖x' - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    have h1 : (1 : ℝ) ≤ Real.exp (f x - f x' + D * ‖x - x'‖) := by
      calc (1 : ℝ) = ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q := ((hrow1 x).2).symm
        _ ≤ ∫ y, Real.exp (f x - f x' + D * ‖x - x'‖) *
              Real.exp (f x' + g y - ‖x' - y‖ ^ 2 / 2) ∂Q :=
            integral_mono_ae (hrow1 x).1 ((hrow1 x').1.const_mul _) hae
        _ = Real.exp (f x - f x' + D * ‖x - x'‖) := by
            rw [integral_const_mul, (hrow1 x').2, mul_one]
    linarith [Real.exp_le_exp.1 (Real.exp_zero.symm ▸ h1)]
  have hlip : ∀ x ∈ convexHull ℝ Ω, ∀ x' ∈ convexHull ℝ Ω, |f x - f x'| ≤ D * ‖x - x'‖ :=
    fun x hx x' hx' ↦ abs_sub_le_iff.2 ⟨by rw [norm_sub_rev]; exact hlip_step x' hx' x hx,
      hlip_step x hx x' hx'⟩
  have hsup : ∀ x ∈ convexHull ℝ Ω, |f x| ≤ (3 / 2 : ℝ) * D ^ 2 := fun x hx ↦ by
    have hdiff_int : Integrable (fun u ↦ |f x - f u|) P :=
      (integrable_const (D ^ 2)).mono'
        ((continuous_const.sub hf_smooth.continuous).abs.aestronglyMeasurable)
        (hP_ae_Ω.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact (hlip x hx u (subset_convexHull ℝ Ω hu)).trans
            ((mul_le_mul_of_nonneg_left (hdiam_conv x hx u hu) hD_nn).trans_eq (sq D).symm))
    have hfx_abs : |f x| ≤ ∫ u, |f x - f u| ∂P + |∫ u, f u ∂P| := by
      have h1 : f x = ∫ u, (f x - f u) ∂P + ∫ u, f u ∂P := by
        rw [integral_sub (integrable_const (f x)) hfg.1.2.2.1, integral_const]; simp
      calc |f x| = |∫ u, (f x - f u) ∂P + ∫ u, f u ∂P| := congr_arg abs h1
        _ ≤ |∫ u, (f x - f u) ∂P| + |∫ u, f u ∂P| := abs_add_le _ _
        _ ≤ ∫ u, |f x - f u| ∂P + |∫ u, f u ∂P| := by gcongr; exact abs_integral_le_integral_abs
    have hint_diff_le : ∫ u, |f x - f u| ∂P ≤ D ^ 2 :=
      (integral_mono_ae hdiff_int (integrable_const _)
        (hP_ae_Ω.mono fun u hu ↦ (hlip x hx u (subset_convexHull ℝ Ω hu)).trans
          ((mul_le_mul_of_nonneg_left (hdiam_conv x hx u hu) hD_nn).trans_eq
            (sq D).symm))).trans_eq (by simp)
    have hint_f_le : |∫ u, f u ∂P| ≤ D ^ 2 / 2 := by
      have hf_nn : 0 ≤ ∫ u, f u ∂P := by rw [hfg.2.1]; positivity
      have hg_le : ∫ y, g y ∂Q ≤ D ^ 2 / 2 :=
        (integral_mono_ae hfg.1.2.2.2.1 (integrable_const _) hg_up_ae).trans_eq
          (by rw [integral_const]; simp)
      rw [abs_of_nonneg hf_nn, hfg.2.1, ← hfg.2.2]
      exact hg_le
    linarith
  refine ⟨hf_smooth, hlip, hsup, fun hk α hα1 hαk x₀ hx₀ ↦ ?_⟩
  obtain ⟨hW_eq, hW_smooth, hW_der⟩ := hshift_lap x₀
  let W : E → ℝ := fun z ↦
    ∫ u, Real.exp ((f x₀ + g (u + x₀) - ‖u‖ ^ 2 / 2) + ⟪z, u⟫) ∂Q.map (fun y ↦ y - x₀)
  let W_sh : E → ℝ := fun x ↦ W (x - x₀)
  let q_sh : E → ℝ := fun x ↦ ‖x - x₀‖ ^ 2 / 2
  have hW_sh_c : ContDiff ℝ (⊤ : ℕ∞) W_sh := hW_smooth.comp (contDiff_id.sub contDiff_const)
  have hq_sh_c : ContDiff ℝ (⊤ : ℕ∞) q_sh :=
    ((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const)
  have hW_sh_val : ∀ x, W_sh x = Real.exp (f x₀ - f x + ‖x - x₀‖ ^ 2 / 2) := hW_eq
  have hW_sh_pos : ∀ x, 0 < W_sh x := fun x ↦ by rw [hW_sh_val x]; exact Real.exp_pos _
  have hW_sh_range : range W_sh ⊆ Ioi (0 : ℝ) := by rintro _ ⟨x, rfl⟩; exact hW_sh_pos x
  have hW_sh_x₀ : W_sh x₀ = 1 := by rw [hW_sh_val x₀, sub_self, sub_self, norm_zero]; norm_num
  have hcomp_c : ContDiff ℝ (⊤ : ℕ∞) ((fun t : ℝ ↦ -Real.log t) ∘ W_sh) :=
    (hW_sh_c.log fun x ↦ (hW_sh_pos x).ne').neg
  have hf_W : f = fun x ↦ f x₀ + (((fun t : ℝ ↦ -Real.log t) ∘ W_sh) x + q_sh x) := by
    ext x; dsimp only [Function.comp_apply, q_sh]; rw [hW_sh_val x, Real.log_exp]; ring
  let m := ∑ i, α i
  have hW_j_bd : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j W_sh x₀‖ ≤ ((k.factorial : ℝ) * (1 + D)) ^ j := fun j hj1 hjm ↦ by
    have hjk : j ≤ k := hjm.trans hαk
    have hsh_eq : iteratedFDeriv ℝ j W_sh x₀ = iteratedFDeriv ℝ j W 0 := by
      dsimp only [W_sh]; rw [iteratedFDeriv_comp_sub (f := W) j x₀ x₀, sub_self]
    rw [hsh_eq]
    have hae_j : (fun y ↦ Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) *
        ((j.factorial : ℝ) * ‖y - x₀‖ ^ j)) ≤ᵐ[Q]
        fun y ↦ ((j.factorial : ℝ) * (1 + D) ^ j) *
          Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) :=
      hQ_ae_Ω.mono fun y hy ↦ by
        dsimp only
        rw [mul_comm, norm_sub_rev y x₀]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hdiam_conv x₀ hx₀ y hy]) j)
          (by positivity)) (Real.exp_nonneg _)
    have hint_lhs : Integrable (fun y ↦ Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) *
        ((j.factorial : ℝ) * ‖y - x₀‖ ^ j)) Q :=
      ((hrow1 x₀).1.const_mul ((j.factorial : ℝ) * (1 + D) ^ j)).mono'
        (((hrow1 x₀).1.aestronglyMeasurable).mul
          (by fun_prop : Continuous fun y : E ↦
            (j.factorial : ℝ) * ‖y - x₀‖ ^ j).aestronglyMeasurable)
        (hae_j.mono fun y hy ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]; exact hy)
    have h1 : ‖iteratedFDeriv ℝ j W 0‖ ≤ (j.factorial : ℝ) * (1 + D) ^ j :=
      (hW_der j).trans <| (integral_mono_ae hint_lhs ((hrow1 x₀).1.const_mul _) hae_j).trans_eq <|
        by rw [integral_const_mul, (hrow1 x₀).2, mul_one]
    have hfac_pow : (j.factorial : ℝ) ≤ (k.factorial : ℝ) ^ j :=
      (by exact_mod_cast Nat.factorial_le hjk : (j.factorial : ℝ) ≤ k.factorial).trans
        (le_self_pow₀ (by exact_mod_cast Nat.factorial_pos k) (by omega))
    exact h1.trans ((mul_le_mul_of_nonneg_right hfac_pow (by positivity)).trans_eq
      (mul_pow _ _ _).symm)
  have hlog_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ -Real.log t) (Ioi 0) :=
    (Real.contDiffOn_log.mono
      fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ mem_compl_singleton_iff.2 (mem_Ioi.1 ht).ne').neg
  have hcomp := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hW_sh_range
    isOpen_Ioi.uniqueDiffOn hlog_smooth hW_sh_c (by simp) x₀
    (C := (k.factorial : ℝ)) (D := (k.factorial : ℝ) * (1 + D))
    (fun i him ↦ by
      rw [hW_sh_x₀]; exact norm_iteratedFDerivWithin_neg_log_one_le k i (him.trans hαk))
    hW_j_bd
  have hq_bd : |Analysis.euclideanPartialDeriv α q_sh x₀| ≤ (1 + D) ^ k := by
    refine (Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α q_sh x₀).trans ?_
    have hsh : iteratedFDeriv ℝ m q_sh x₀ =
        iteratedFDeriv ℝ m (fun z : E ↦ ‖z‖ ^ 2 / 2) 0 := by
      dsimp only [q_sh]
      rw [iteratedFDeriv_comp_sub (f := fun z : E ↦ ‖z‖ ^ 2 / 2) m x₀ x₀, sub_self]
    rw [hsh]
    exact (norm_iteratedFDeriv_half_norm_sq_le m hα1 0).trans
      (by simp only [norm_zero, add_zero, one_pow]; exact one_le_pow₀ (by linarith))
  rw [hf_W, euclidPartialDeriv_const_add hα1 (f x₀) (hcomp_c.add hq_sh_c) x₀,
    euclidPartialDeriv_add α hcomp_c hq_sh_c x₀]
  have hlog_bd : |Analysis.euclideanPartialDeriv α ((fun t : ℝ ↦ -Real.log t) ∘ W_sh) x₀| ≤
      ((k.factorial : ℝ) ^ (k + 2)) * (1 + D) ^ k := by
    refine (Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α _ x₀).trans
      (hcomp.trans ?_)
    rw [mul_pow]
    have hm_fac : (m.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hαk
    have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hk_pow : (k.factorial : ℝ) ^ m ≤ (k.factorial : ℝ) ^ k := pow_le_pow_right₀ hk1 hαk
    have hD_pow : (1 + D) ^ m ≤ (1 + D) ^ k := pow_le_pow_right₀ (by linarith) hαk
    calc (m.factorial : ℝ) * (k.factorial : ℝ) * ((k.factorial : ℝ) ^ m * (1 + D) ^ m)
      _ ≤ (k.factorial : ℝ) * (k.factorial : ℝ) * ((k.factorial : ℝ) ^ k * (1 + D) ^ k) := by gcongr
      _ = ((k.factorial : ℝ) ^ (k + 2)) * (1 + D) ^ k := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- **Compact-Support Oscillation and Derivative Bounds** for normalized quadratic Schrödinger
potentials at unit temperature `ε = 1` on `convexHull ℝ Ω`. -/
theorem IsNormalizedSchroedingerPair.oscillation_and_deriv_bounds_of_compact
    {d : ℕ} (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → Ω.Nonempty →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsNormalizedSchroedingerPair 1 P Q f g →
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x ∈ convexHull ℝ Ω, ∀ x' ∈ convexHull ℝ Ω,
          |f x - f x'| ≤ Metric.diam Ω * ‖x - x'‖ ∧
          |g x - g x'| ≤ Metric.diam Ω * ‖x - x'‖) ∧
        (∀ x ∈ convexHull ℝ Ω,
          |f x| ≤ (3 / 2 : ℝ) * Metric.diam Ω ^ 2 ∧
          |g x| ≤ (3 / 2 : ℝ) * Metric.diam Ω ^ 2) ∧
        (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
          ∀ x ∈ convexHull ℝ Ω,
            |Analysis.euclideanPartialDeriv α f x| ≤ C * (1 + Metric.diam Ω) ^ k ∧
            |Analysis.euclideanPartialDeriv α g x| ≤ C * (1 + Metric.diam Ω) ^ k) := by
  refine ⟨(k.factorial : ℝ) ^ (k + 2) + 1, by positivity,
    fun {Ω} hΩ hΩ_ne {P Q} _ _ hPΩ hQΩ {f g} hfg ↦ ?_⟩
  obtain ⟨hf_c, hf_lip, hf_sup, hf_der⟩ := compact_potential_bounds_left k hΩ hΩ_ne hPΩ hQΩ hfg
  obtain ⟨hg_c, hg_lip, hg_sup, hg_der⟩ :=
    compact_potential_bounds_left k hΩ hΩ_ne hQΩ hPΩ (hfg.swap one_ne_zero)
  exact ⟨hf_c, hg_c, fun x hx x' hx' ↦ ⟨hf_lip x hx x' hx', hg_lip x hx x' hx'⟩,
    fun x hx ↦ ⟨hf_sup x hx, hg_sup x hx⟩,
    fun hk α hα1 hαk x hx ↦ ⟨hf_der hk α hα1 hαk x hx, hg_der hk α hα1 hαk x hx⟩⟩

/-! ### 3. Subgaussian Polynomial and Shifted Derivative Bounds -/
private lemma norm_pow_le_factorial_mul_exp_eighth {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    (j : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ j ≤ (j.factorial : ℝ) * (4 * Real.sqrt d * σ) ^ j *
      Real.exp (‖y‖ ^ 2 / (8 * (d : ℝ) * σ ^ 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  let s : ℝ := 4 * Real.sqrt d * σ
  have hs_pos : 0 < s := by positivity
  let v : ℝ := ‖y‖ / s
  have hv_nn : 0 ≤ v := div_nonneg (norm_nonneg y) hs_pos.le
  have harg : 2 * v ^ 2 = ‖y‖ ^ 2 / (8 * (d : ℝ) * σ ^ 2) := by
    dsimp only [v, s]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne', hσ.ne']; ring
  have hv_pow : v ^ j ≤ (j.factorial : ℝ) * Real.exp (2 * v ^ 2) := by
    by_cases hv1 : v ≤ 1
    · calc v ^ j ≤ 1 ^ j := pow_le_pow_left₀ hv_nn hv1 j
        _ = 1 := one_pow j
        _ ≤ (j.factorial : ℝ) * Real.exp (2 * v ^ 2) := by
            have hf1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
            have he1 : (1 : ℝ) ≤ Real.exp (2 * v ^ 2) := Real.one_le_exp (by positivity)
            nlinarith
    · push Not at hv1
      calc v ^ j ≤ (2 * v ^ 2) ^ j := pow_le_pow_left₀ hv_nn (by nlinarith) j
        _ ≤ (j.factorial : ℝ) * Real.exp (2 * v ^ 2) := by
            have hdiv := Real.pow_div_factorial_le_exp (2 * v ^ 2) (by positivity) j
            rw [div_le_iff₀ (by positivity)] at hdiv; linarith
  have hmul := mul_le_mul_of_nonneg_left hv_pow (pow_nonneg hs_pos.le j)
  have hlhs : s ^ j * v ^ j = ‖y‖ ^ j := by
    dsimp only [v]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero j hs_pos.ne')]
  rw [hlhs, harg] at hmul; linarith

private lemma shifted_upper_bound {d : ℕ} [NeZero d] {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsNormalizedSchroedingerPair 1 P Q f g) (x : EuclideanSpace ℝ (Fin d)) :
    f x - ‖x‖ ^ 2 / 2 ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖x‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let fbar := f x - ‖x‖ ^ 2 / 2
  let gbar : E → ℝ := fun y ↦ g y - ‖y‖ ^ 2 / 2
  have hσ := hQ.sigma_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hsqrt_2d : Real.sqrt (2 * (d : ℝ)) ≤ 2 * (d : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hrow1 : Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
      ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := by simpa using hfg.1.2.2.2.2.1 x
  have hint_gbar : Integrable gbar Q := hfg.1.2.2.2.1.sub ((hQ.integrable_norm_pow 2).div_const 2)
  have hint_in : Integrable (fun y : E ↦ ⟪x, y⟫) Q :=
    ((hQ.integrable_norm_pow 1).const_mul ‖x‖).mono' (innerSL ℝ x).continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; simpa [pow_one] using abs_real_inner_le_norm x y)
  have hint_fg : Integrable (fun y ↦ fbar + gbar y) Q := (integrable_const fbar).add hint_gbar
  have hint_sum : Integrable (fun y ↦ fbar + gbar y + ⟪x, y⟫) Q := hint_fg.add hint_in
  have h1 : ∫ y, (1 + (fbar + gbar y + ⟪x, y⟫)) ∂Q ≤ 1 :=
    (integral_mono ((integrable_const 1).add hint_sum) hrow1.1 fun y ↦ by
      simp only [Pi.add_apply]
      have hid : f x + g y - ‖x - y‖ ^ 2 / 2 = fbar + gbar y + ⟪x, y⟫ := by
        dsimp only [fbar, gbar]; linarith [norm_sub_sq_real x y]
      rw [hid]; linarith [Real.add_one_le_exp (fbar + gbar y + ⟪x, y⟫)]).trans_eq hrow1.2
  have hi1 : ∫ y, (1 + (fbar + gbar y + ⟪x, y⟫)) ∂Q =
      1 + ((fbar + ∫ y, gbar y ∂Q) + ∫ y, ⟪x, y⟫ ∂Q) := by
    rw [integral_add (integrable_const 1) hint_sum, integral_add hint_fg hint_in,
      integral_add (integrable_const fbar) hint_gbar, integral_const, integral_const]
    simp; rfl
  have hgbar_int : -(d : ℝ) * σ ^ 2 ≤ ∫ y, gbar y ∂Q := by
    dsimp only [gbar]
    rw [integral_sub hfg.1.2.2.2.1 ((hQ.integrable_norm_pow 2).div_const 2), integral_div]
    have hg_nn : 0 ≤ ∫ y, g y ∂Q := by rw [hfg.2.2]; positivity
    linarith [hQ.integral_norm_sq_le]
  have habs : |∫ y, ⟪x, y⟫ ∂Q| ≤ 2 * (d : ℝ) * σ * ‖x‖ := by
    calc |∫ y, ⟪x, y⟫ ∂Q|
      _ ≤ ∫ y, |⟪x, y⟫| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖x‖ * ‖y‖ ∂Q := integral_mono hint_in.abs
          ((by simpa using hQ.integrable_norm_pow 1 : Integrable (fun y ↦ ‖y‖) Q).const_mul ‖x‖)
          fun y ↦ abs_real_inner_le_norm x y
      _ = ‖x‖ * ∫ y, ‖y‖ ∂Q := integral_const_mul _ _
      _ ≤ ‖x‖ * (Real.sqrt (2 * (d : ℝ)) * σ) :=
          mul_le_mul_of_nonneg_left hQ.integral_norm_le (norm_nonneg x)
      _ ≤ ‖x‖ * (2 * (d : ℝ) * σ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_2d hσ.le) (norm_nonneg x)
      _ = 2 * (d : ℝ) * σ * ‖x‖ := by ring
  dsimp only [fbar] at hi1
  linarith [(abs_le.1 habs).1]

/-- One-sided linear growth bound `(f - ‖·‖²/2)(x) ≤ d σ² + 2 d σ ‖x‖` and
`(g - ‖·‖²/2)(y) ≤ d σ² + 2 d σ ‖y‖` for normalized quadratic Schrödinger potentials under
`IsEuclideanSubgaussian σ`. -/
theorem IsNormalizedSchroedingerPair.shifted_le_subgaussian {d : ℕ} [NeZero d] {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsNormalizedSchroedingerPair 1 P Q f g)
    (x : EuclideanSpace ℝ (Fin d)) :
    f x - ‖x‖ ^ 2 / 2 ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖x‖ ∧
      g x - ‖x‖ ^ 2 / 2 ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖x‖ :=
  ⟨shifted_upper_bound hQ hfg x, shifted_upper_bound hP (hfg.swap one_ne_zero) x⟩

private lemma shifted_zero_bounds_left {d : ℕ} [NeZero d] {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsNormalizedSchroedingerPair 1 P Q f g)
    (x : EuclideanSpace ℝ (Fin d)) :
    let fbar : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f z - ‖z‖ ^ 2 / 2
    (‖x‖ ≤ Real.sqrt d * σ → |fbar x| ≤ (10 * (d : ℝ) ^ 3) * (1 + σ ^ 4)) ∧
      (Real.sqrt d * σ ≤ ‖x‖ →
        |fbar x| ≤ (10 * (d : ℝ) ^ 3) * (1 + (1 + σ ^ 2) * ‖x‖ ^ 2)) := by
  intro fbar
  let E := EuclideanSpace ℝ (Fin d)
  let gbar : E → ℝ := fun y ↦ g y - ‖y‖ ^ 2 / 2
  have hσ : 0 < σ := hP.sigma_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hrow1 : Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
      ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := by
    simpa using hfg.1.2.2.2.2.1 x
  have hexp_id : ∀ y : E, f x + g y - ‖x - y‖ ^ 2 / 2 = fbar x + gbar y + ⟪x, y⟫ := fun y ↦ by
    dsimp only [fbar, gbar]; linarith [norm_sub_sq_real x y]
  have hfbar_up : fbar x ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖x‖ :=
    shifted_upper_bound hQ hfg x
  have hgbar_up : ∀ y : E, gbar y ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖y‖ :=
    shifted_upper_bound hP (hfg.swap one_ne_zero)
  have hlog2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_log zero_lt_two
      (by have := Real.add_one_le_exp (1 : ℝ); linarith)).trans_eq (Real.log_exp 1)
  have hfbar_low :
      -(1 + (d : ℝ) * σ ^ 2 + 4 * (d : ℝ) ^ 3 * σ ^ 4 + (d : ℝ) * σ ^ 2 * ‖x‖ ^ 2) ≤ fbar x := by
    have hfn : (fun y ↦ Real.exp (gbar y + ⟪x, y⟫)) =
        fun y ↦ Real.exp (-fbar x) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) := by
      ext y; rw [hexp_id y, ← Real.exp_add]; congr 1; ring
    have hint_rhs : Integrable (fun y ↦ Real.exp (gbar y + ⟪x, y⟫)) Q :=
      hfn ▸ hrow1.1.const_mul _
    have hexp_eq : Real.exp (-fbar x) = ∫ y, Real.exp (gbar y + ⟪x, y⟫) ∂Q := by
      rw [hfn, integral_const_mul, hrow1.2, mul_one]
    have hexp_le : Real.exp (-fbar x) ≤
        2 * Real.exp ((d : ℝ) * σ ^ 2 +
          (d : ℝ) * σ ^ 2 * (2 * (d : ℝ) * σ + ‖x‖) ^ 2 / 2) := by
      rw [hexp_eq]
      calc ∫ y, Real.exp (gbar y + ⟪x, y⟫) ∂Q
        _ ≤ ∫ y, Real.exp ((d : ℝ) * σ ^ 2) *
              Real.exp ((2 * (d : ℝ) * σ + ‖x‖) * ‖y‖) ∂Q :=
            integral_mono hint_rhs
              ((hQ.integrable_exp_mul_norm (2 * (d : ℝ) * σ + ‖x‖)).const_mul _) fun y ↦ by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith [hgbar_up y, real_inner_le_norm x y])
        _ = Real.exp ((d : ℝ) * σ ^ 2) *
              ∫ y, Real.exp ((2 * (d : ℝ) * σ + ‖x‖) * ‖y‖) ∂Q := integral_const_mul _ _
        _ ≤ Real.exp ((d : ℝ) * σ ^ 2) *
              (2 * Real.exp ((d : ℝ) * σ ^ 2 * (2 * (d : ℝ) * σ + ‖x‖) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left
              (hQ.integral_exp_mul_norm_le (2 * (d : ℝ) * σ + ‖x‖)) (Real.exp_nonneg _)
        _ = _ := by rw [Real.exp_add]; ring
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hsq : (2 * (d : ℝ) * σ + ‖x‖) ^ 2 / 2 ≤ 4 * (d : ℝ) ^ 2 * σ ^ 2 + ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * (d : ℝ) * σ - ‖x‖)]
    have hmul_sq : (d : ℝ) * σ ^ 2 * ((2 * (d : ℝ) * σ + ‖x‖) ^ 2 / 2) ≤
        4 * (d : ℝ) ^ 3 * σ ^ 4 + (d : ℝ) * σ ^ 2 * ‖x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    linarith
  have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by omega)
  have hd2_3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by omega)
  have habs : |fbar x| ≤ 1 + 2 * (d : ℝ) * σ ^ 2 + 4 * (d : ℝ) ^ 3 * σ ^ 4 +
      (d : ℝ) * (1 + σ ^ 2) * ‖x‖ ^ 2 := by
    rw [abs_le]
    have ham0 : 2 * σ * ‖x‖ ≤ σ ^ 2 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (σ - ‖x‖)]
    have ham : 2 * (d : ℝ) * σ * ‖x‖ ≤ (d : ℝ) * σ ^ 2 + (d : ℝ) * ‖x‖ ^ 2 :=
      (show 2 * (d : ℝ) * σ * ‖x‖ = (d : ℝ) * (2 * σ * ‖x‖) by ring) ▸
        (mul_le_mul_of_nonneg_left ham0 hd_pos.le).trans_eq (by ring)
    have hnn1 : 0 ≤ (d : ℝ) * ‖x‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ 4 * (d : ℝ) ^ 3 * σ ^ 4 := by positivity
    have hnn3 : 0 ≤ (d : ℝ) * σ ^ 2 * ‖x‖ ^ 2 := by positivity
    have hnn4 : 0 ≤ (d : ℝ) * σ ^ 2 := by positivity
    have hexp_d : (d : ℝ) * (1 + σ ^ 2) * ‖x‖ ^ 2 =
        (d : ℝ) * ‖x‖ ^ 2 + (d : ℝ) * σ ^ 2 * ‖x‖ ^ 2 := by ring
    exact ⟨by linarith [hfbar_low], by linarith [hfbar_up]⟩
  have hσ2_le : 2 * σ ^ 2 ≤ 1 + σ ^ 4 := by nlinarith [sq_nonneg (σ ^ 2 - 1)]
  have h1_d3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx2 : ‖x‖ ^ 2 ≤ (d : ℝ) * σ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg x) hx 2
      rwa [mul_pow, Real.sq_sqrt hd_pos.le] at hsq
    have h2dσ2 : 2 * (d : ℝ) * σ ^ 2 ≤ (d : ℝ) ^ 3 * (1 + σ ^ 4) :=
      (show 2 * (d : ℝ) * σ ^ 2 = (d : ℝ) * (2 * σ ^ 2) by ring) ▸
        (mul_le_mul hd3 hσ2_le (by positivity) (by positivity))
    have hterm1 : (d : ℝ) * (1 + σ ^ 2) * ‖x‖ ^ 2 ≤ (d : ℝ) ^ 2 * (σ ^ 2 + σ ^ 4) :=
      (mul_le_mul_of_nonneg_left hx2 (by positivity)).trans_eq (by ring)
    have hterm2 : (d : ℝ) ^ 2 * (σ ^ 2 + σ ^ 4) ≤ 2 * (d : ℝ) ^ 3 * (1 + σ ^ 4) :=
      (mul_le_mul hd2_3
        (by linarith [hσ2_le, pow_nonneg hσ.le 4] : σ ^ 2 + σ ^ 4 ≤ 2 * (1 + σ ^ 4))
        (by positivity) (by positivity)).trans_eq (by ring)
    have h4d3 : 4 * (d : ℝ) ^ 3 * σ ^ 4 ≤ 4 * (d : ℝ) ^ 3 * (1 + σ ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith : σ ^ 4 ≤ 1 + σ ^ 4) (by positivity)
    have h1_le : (1 : ℝ) ≤ (d : ℝ) ^ 3 * (1 + σ ^ 4) :=
      h1_d3.trans (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hσ.le 4]))
    linarith
  · have hx2 : (d : ℝ) * σ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hx 2
      rwa [mul_pow, Real.sq_sqrt hd_pos.le] at hsq
    have h1_rhs : 1 ≤ (d : ℝ) ^ 3 * (1 + σ ^ 2) :=
      h1_d3.trans (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg σ]))
    have h2dσ2 : 2 * (d : ℝ) * σ ^ 2 ≤ 2 * (d : ℝ) ^ 3 * (1 + σ ^ 2) * ‖x‖ ^ 2 := by
      have h_a : 2 * (d : ℝ) * σ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by linarith
      have h_b := mul_le_mul_of_nonneg_right
        (by linarith [h1_rhs] : (2 : ℝ) ≤ 2 * ((d : ℝ) ^ 3 * (1 + σ ^ 2))) (sq_nonneg ‖x‖)
      linarith [show 2 * ((d : ℝ) ^ 3 * (1 + σ ^ 2)) * ‖x‖ ^ 2 =
        2 * (d : ℝ) ^ 3 * (1 + σ ^ 2) * ‖x‖ ^ 2 by ring]
    have h4d3 : 4 * (d : ℝ) ^ 3 * σ ^ 4 ≤ 4 * (d : ℝ) ^ 3 * (1 + σ ^ 2) * ‖x‖ ^ 2 := by
      have h_a := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 4 * (d : ℝ) ^ 2 * σ ^ 2 by positivity)
      have h_b : 4 * (d : ℝ) ^ 2 * σ ^ 2 * ‖x‖ ^ 2 ≤ 4 * (d : ℝ) ^ 3 * σ ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : 4 * (d : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 3)
            (sq_nonneg σ)) (sq_nonneg ‖x‖)
      linarith [show 0 ≤ 4 * (d : ℝ) ^ 3 * ‖x‖ ^ 2 by positivity]
    have hdx2 : (d : ℝ) * (1 + σ ^ 2) * ‖x‖ ^ 2 ≤ (d : ℝ) ^ 3 * (1 + σ ^ 2) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd3 (by positivity)) (sq_nonneg ‖x‖)
    linarith [show 0 ≤ (d : ℝ) ^ 3 * (1 + σ ^ 2) * ‖x‖ ^ 2 by positivity]

private lemma shifted_deriv_bounds_left {d : ℕ} [NeZero d] (k : ℕ) {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsNormalizedSchroedingerPair 1 P Q f g) :
    let fbar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - ‖x‖ ^ 2 / 2
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
        ∀ x,
          let m := ∑ i, α i
          (‖x‖ ≤ Real.sqrt d * σ →
            |Analysis.euclideanPartialDeriv α fbar x| ≤
              ((k.factorial : ℝ) ^ (2 * k + 2) * (192 * (d : ℝ) ^ 3) ^ k) *
                σ ^ m * (1 + σ ^ 2) ^ m) ∧
          (Real.sqrt d * σ ≤ ‖x‖ →
            |Analysis.euclideanPartialDeriv α fbar x| ≤
              ((k.factorial : ℝ) ^ (2 * k + 2) * (192 * (d : ℝ) ^ 3) ^ k) *
                σ ^ m * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ m)) := by
  intro fbar
  let E := EuclideanSpace ℝ (Fin d)
  let gbar : E → ℝ := fun y ↦ g y - ‖y‖ ^ 2 / 2
  have hσ : 0 < σ := hP.sigma_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := le_self_pow₀ hd1 (by omega)
  have hrow1 : ∀ x : E, Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
      ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := fun x ↦ by
    simpa using hfg.1.2.2.2.2.1 x
  have hexp_id : ∀ x y : E,
      f x + g y - ‖x - y‖ ^ 2 / 2 = fbar x + gbar y + ⟪x, y⟫ := fun x y ↦ by
    dsimp only [fbar, gbar]; linarith [norm_sub_sq_real x y]
  have hfbar_up : ∀ x : E, fbar x ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖x‖ :=
    shifted_upper_bound hQ hfg
  have hgbar_up : ∀ y : E, gbar y ≤ (d : ℝ) * σ ^ 2 + 2 * (d : ℝ) * σ * ‖y‖ :=
    shifted_upper_bound hP (hfg.swap one_ne_zero)
  have hgbar_m : Measurable gbar := hfg.1.2.1.sub (((measurable_norm).pow_const 2).div_const 2)
  have hlap : ∀ x₀ : E,
      (∀ x, ∫ y, Real.exp ((fbar x₀ + gbar y) + ⟪x, y⟫) ∂Q = Real.exp (fbar x₀ - fbar x)) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ y, Real.exp ((fbar x₀ + gbar y) + ⟪x, y⟫) ∂Q) ∧
        ∀ j : ℕ, ‖iteratedFDeriv ℝ j
            (fun x ↦ ∫ y, Real.exp ((fbar x₀ + gbar y) + ⟪x, y⟫) ∂Q) x₀‖ ≤
          ∫ y, Real.exp ((fbar x₀ + gbar y) + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j) ∂Q := by
    intro x₀
    have hW_eq : ∀ x : E, ∫ y, Real.exp ((fbar x₀ + gbar y) + ⟪x, y⟫) ∂Q =
        Real.exp (fbar x₀ - fbar x) := fun x ↦ by
      have hfn : (fun y ↦ Real.exp ((fbar x₀ + gbar y) + ⟪x, y⟫)) =
          fun y ↦ Real.exp (fbar x₀ - fbar x) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) := by
        ext y; rw [hexp_id x y, ← Real.exp_add]; congr 1; ring
      rw [hfn, integral_const_mul, (hrow1 x).2, mul_one]
    obtain ⟨hW_c, hW_d⟩ := laplace_smooth_and_deriv (ψ := fun y ↦ fbar x₀ + gbar y)
      (measurable_const.add hgbar_m)
      fun R _ ↦ ⟨fun y ↦ Real.exp (fbar x₀ + (d : ℝ) * σ ^ 2) *
        Real.exp ((2 * (d : ℝ) * σ + R) * ‖y‖),
        (hQ.integrable_exp_mul_norm _).const_mul _, ae_of_all _ fun y ↦ by
          dsimp only; rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [hgbar_up y])⟩
    exact ⟨hW_eq, hW_c, hW_d x₀⟩
  have hfbar_smooth : ContDiff ℝ (⊤ : ℕ∞) fbar := by
    obtain ⟨hW0_eq, hW0_smooth, -⟩ := hlap 0
    have hfbar_eq : fbar = fun x ↦
        fbar 0 - Real.log (∫ y, Real.exp ((fbar 0 + gbar y) + ⟪x, y⟫) ∂Q) := by
      ext x; rw [hW0_eq x, Real.log_exp]; ring
    rw [hfbar_eq]
    exact contDiff_const.sub (hW0_smooth.log fun x ↦ by rw [hW0_eq x]; exact (Real.exp_pos _).ne')
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [show f = fun x ↦ fbar x + ‖x‖ ^ 2 / 2 by ext x; dsimp only [fbar]; ring]
    exact hfbar_smooth.add ((contDiff_norm_sq ℝ).div_const 2)
  refine ⟨hf_smooth, fun hk α hα1 hαk x₀ ↦ ?_⟩
  obtain ⟨hW_eq, hW_smooth, hW_der⟩ := hlap x₀
  let W : E → ℝ := fun x ↦ ∫ y, Real.exp ((fbar x₀ + gbar y) + ⟪x, y⟫) ∂Q
  have hW_val : ∀ x : E, W x = Real.exp (fbar x₀ - fbar x) := hW_eq
  have hfbar_W : fbar = fun x ↦ fbar x₀ + ((fun t : ℝ ↦ -Real.log t) ∘ W) x := by
    ext x; dsimp only [Function.comp_apply]; rw [hW_val x, Real.log_exp]; ring
  have hW_range : range W ⊆ Ioi (0 : ℝ) := by rintro _ ⟨x, rfl⟩; rw [hW_val x]; exact Real.exp_pos _
  have hW_x₀ : W x₀ = 1 := by rw [hW_val x₀, sub_self, Real.exp_zero]
  let M₀ : ℝ := 16 * (d : ℝ) ^ 2 * σ * (1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖)
  have hM₀_pos : 0 < M₀ := by positivity
  have h16d2σ_nn : 0 ≤ 16 * (d : ℝ) ^ 2 * σ := by positivity
  have h_rx₀ : 0 ≤ Real.sqrt (σ * ‖x₀‖) := Real.sqrt_nonneg _
  have h_σx₀ : 0 ≤ σ * ‖x₀‖ := by positivity
  have hd2_4 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by omega)
  have htail_exp : ∀ y : E, M₀ ≤ ‖y‖ →
      (fbar x₀ + gbar y) + ⟪x₀, y⟫ ≤ ‖y‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2) := fun y hyM ↦ by
    have hp1 : (2 * (d : ℝ) * σ + ‖x₀‖) * ‖y‖ ≤ ‖y‖ ^ 2 / (8 * (d : ℝ) * σ ^ 2) := by
      have h_t2 : 8 * (d : ℝ) * σ ^ 2 * ‖x₀‖ ≤ (16 * (d : ℝ) ^ 2 * σ) * (σ * ‖x₀‖) :=
        (show 8 * (d : ℝ) * σ ^ 2 * ‖x₀‖ = (8 * (d : ℝ)) * (σ * (σ * ‖x₀‖)) by ring) ▸
          (mul_le_mul_of_nonneg_right (by linarith : 8 * (d : ℝ) ≤ 16 * (d : ℝ) ^ 2)
            (by positivity)).trans_eq (by ring)
      have h_sub : σ ^ 2 + σ * ‖x₀‖ ≤ 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖ := by
        linarith
      have hle_M₀ : 8 * (d : ℝ) * σ ^ 2 * (2 * (d : ℝ) * σ + ‖x₀‖) ≤ M₀ :=
        (by linarith [show 8 * (d : ℝ) * σ ^ 2 * (2 * (d : ℝ) * σ) =
          (16 * (d : ℝ) ^ 2 * σ) * σ ^ 2 by ring] :
          8 * (d : ℝ) * σ ^ 2 * (2 * (d : ℝ) * σ + ‖x₀‖) ≤
            (16 * (d : ℝ) ^ 2 * σ) * (σ ^ 2 + σ * ‖x₀‖)).trans
          (mul_le_mul_of_nonneg_left h_sub h16d2σ_nn)
      rw [le_div_iff₀ (by positivity)]
      exact (by ring : (2 * (d : ℝ) * σ + ‖x₀‖) * ‖y‖ * (8 * (d : ℝ) * σ ^ 2) =
        (8 * (d : ℝ) * σ ^ 2 * (2 * (d : ℝ) * σ + ‖x₀‖)) * ‖y‖).le.trans
        ((mul_le_mul_of_nonneg_right (hle_M₀.trans hyM) (norm_nonneg y)).trans_eq (sq ‖y‖).symm)
    have hp2 : 2 * (d : ℝ) * σ ^ 2 ≤ ‖y‖ ^ 2 / (16 * (d : ℝ) * σ ^ 2) := by
      have hle_M₀ : 16 * (d : ℝ) ^ 2 * σ ^ 2 ≤ M₀ :=
        (show 16 * (d : ℝ) ^ 2 * σ ^ 2 = (16 * (d : ℝ) ^ 2 * σ) * σ by ring) ▸
          mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg σ] :
              σ ≤ 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) h16d2σ_nn
      have hy_sq := pow_le_pow_left₀ (by positivity) (hle_M₀.trans hyM) 2
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (by linarith : 32 * (d : ℝ) ^ 2 ≤ 256 * (d : ℝ) ^ 4)
        (pow_nonneg hσ.le 4)
      linarith [show (16 * (d : ℝ) ^ 2 * σ ^ 2) ^ 2 = 256 * (d : ℝ) ^ 4 * σ ^ 4 by ring,
        show 2 * (d : ℝ) * σ ^ 2 * (16 * (d : ℝ) * σ ^ 2) = 32 * (d : ℝ) ^ 2 * σ ^ 4 by ring]
    have hp3 : 2 * (d : ℝ) * σ * ‖x₀‖ ≤ ‖y‖ ^ 2 / (16 * (d : ℝ) * σ ^ 2) := by
      have hle_M₀ : 16 * (d : ℝ) ^ 2 * σ * Real.sqrt (σ * ‖x₀‖) ≤ M₀ :=
        mul_le_mul_of_nonneg_left
          (by linarith [sq_nonneg σ] :
            Real.sqrt (σ * ‖x₀‖) ≤ 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) h16d2σ_nn
      have hy_sq := pow_le_pow_left₀ (by positivity) (hle_M₀.trans hyM) 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hy_sq
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (by linarith : 32 * (d : ℝ) ^ 2 ≤ 256 * (d : ℝ) ^ 4)
        (by positivity : 0 ≤ σ ^ 3 * ‖x₀‖)
      linarith [show (16 * (d : ℝ) ^ 2 * σ) ^ 2 * (σ * ‖x₀‖) =
          256 * (d : ℝ) ^ 4 * (σ ^ 3 * ‖x₀‖) by ring,
        show 2 * (d : ℝ) * σ * ‖x₀‖ * (16 * (d : ℝ) * σ ^ 2) =
          32 * (d : ℝ) ^ 2 * (σ ^ 3 * ‖x₀‖) by ring]
    have hquarter : ‖y‖ ^ 2 / (8 * (d : ℝ) * σ ^ 2) +
        ‖y‖ ^ 2 / (16 * (d : ℝ) * σ ^ 2) + ‖y‖ ^ 2 / (16 * (d : ℝ) * σ ^ 2) =
        ‖y‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2) := by ring
    linarith [hfbar_up x₀, hgbar_up y, real_inner_le_norm x₀ y]
  let m := ∑ i, α i
  let D_x₀ : ℝ := (k.factorial : ℝ) ^ 2 * (3 * M₀)
  have hW_j_bd : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j W x₀‖ ≤ D_x₀ ^ j :=
    fun j hj1 hjm ↦ by
      have hjk : j ≤ k := hjm.trans hαk
      have h4sqrt_le : 4 * Real.sqrt d * σ ≤ M₀ := by
        have hsd : Real.sqrt d ≤ (d : ℝ) ^ 2 := (Real.sqrt_le_iff.2 ⟨by positivity, hd2⟩).trans hd2
        exact (mul_le_mul_of_nonneg_right (by linarith : 4 * Real.sqrt d ≤ 16 * (d : ℝ) ^ 2)
          hσ.le).trans ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left
          (by linarith [sq_nonneg σ] :
            1 ≤ 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) h16d2σ_nn))
      have hpt_j : ∀ y : E,
          Real.exp ((fbar x₀ + gbar y) + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j) ≤
            (j.factorial : ℝ) * M₀ ^ j * Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) +
              (j.factorial : ℝ) ^ 2 * M₀ ^ j *
                Real.exp (‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) := fun y ↦ by
        by_cases hyM : ‖y‖ ≤ M₀
        · refine (?_ : _ ≤ (j.factorial : ℝ) * M₀ ^ j *
            Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2)).trans (le_add_of_nonneg_right (by positivity))
          rw [hexp_id x₀ y, add_assoc, mul_comm _ (Real.exp _)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyM j) (by positivity))
            (Real.exp_nonneg _)
        · push Not at hyM
          have hexp_y := Real.exp_le_exp.2 (htail_exp y hyM.le)
          have hpow_y := (norm_pow_le_factorial_mul_exp_eighth hσ j y).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4sqrt_le j)
                (by positivity)) (Real.exp_nonneg _))
          refine (?_ : _ ≤ (j.factorial : ℝ) ^ 2 * M₀ ^ j *
            Real.exp (‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))).trans
              (le_add_of_nonneg_left (by positivity))
          calc Real.exp ((fbar x₀ + gbar y) + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j)
            _ ≤ Real.exp (‖y‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2)) *
                  ((j.factorial : ℝ) * ((j.factorial : ℝ) * M₀ ^ j *
                    Real.exp (‖y‖ ^ 2 / (8 * (d : ℝ) * σ ^ 2)))) :=
                mul_le_mul hexp_y (mul_le_mul_of_nonneg_left hpow_y (by positivity))
                  (by positivity) (by positivity)
            _ = (j.factorial : ℝ) ^ 2 * M₀ ^ j *
                  Real.exp ((3 / 4 : ℝ) * (‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) := by
                rw [show (3 / 4 : ℝ) * (‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) =
                  ‖y‖ ^ 2 / (4 * (d : ℝ) * σ ^ 2) + ‖y‖ ^ 2 / (8 * (d : ℝ) * σ ^ 2) by ring,
                  Real.exp_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
                have hnn : 0 ≤ ‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2) := by positivity
                linarith)) (by positivity)
      have heq_m : (fun y ↦ Real.exp ((fbar x₀ + gbar y) + ⟪x₀, y⟫)) =
          fun y ↦ Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) :=
        funext fun y ↦ by rw [hexp_id x₀ y, add_assoc]
      have hint_maj : Integrable (fun y ↦
          (j.factorial : ℝ) * M₀ ^ j * Real.exp (f x₀ + g y - ‖x₀ - y‖ ^ 2 / 2) +
            (j.factorial : ℝ) ^ 2 * M₀ ^ j * Real.exp (‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2))) Q :=
        ((hrow1 x₀).1.const_mul ((j.factorial : ℝ) * M₀ ^ j)).add
          (hQ.integrable_exp.const_mul ((j.factorial : ℝ) ^ 2 * M₀ ^ j))
      have hint_lhs : Integrable (fun y ↦
          Real.exp ((fbar x₀ + gbar y) + ⟪x₀, y⟫) * ((j.factorial : ℝ) * ‖y‖ ^ j)) Q :=
        hint_maj.mono'
          ((heq_m ▸ (hrow1 x₀).1.aestronglyMeasurable).mul
            (by fun_prop : Measurable fun y : E ↦
              (j.factorial : ℝ) * ‖y‖ ^ j).aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity))]
            exact hpt_j y)
      have h1 : ‖iteratedFDeriv ℝ j W x₀‖ ≤ 3 * (j.factorial : ℝ) ^ 2 * M₀ ^ j := by
        calc ‖iteratedFDeriv ℝ j W x₀‖
          _ ≤ _ := (hW_der j).trans (integral_mono hint_lhs hint_maj hpt_j)
          _ = (j.factorial : ℝ) * M₀ ^ j +
                (j.factorial : ℝ) ^ 2 * M₀ ^ j *
                  ∫ y, Real.exp (‖y‖ ^ 2 / (2 * (d : ℝ) * σ ^ 2)) ∂Q := by
              rw [integral_add ((hrow1 x₀).1.const_mul _) (hQ.integrable_exp.const_mul _),
                integral_const_mul, integral_const_mul, (hrow1 x₀).2, mul_one]
          _ ≤ (j.factorial : ℝ) ^ 2 * M₀ ^ j + (j.factorial : ℝ) ^ 2 * M₀ ^ j * 2 := by
              have hf1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
              have hf_sq : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 :=
                le_self_pow₀ hf1 (by decide)
              refine add_le_add (mul_le_mul_of_nonneg_right hf_sq (pow_nonneg hM₀_pos.le j))
                (mul_le_mul_of_nonneg_left hQ.integral_exp_le (by positivity))
          _ = 3 * (j.factorial : ℝ) ^ 2 * M₀ ^ j := by ring
      have h3_pow : (3 : ℝ) ≤ (3 : ℝ) ^ j := le_self_pow₀ (by norm_num) (by omega)
      have hk_pow : (j.factorial : ℝ) ^ 2 ≤ ((k.factorial : ℝ) ^ 2) ^ j := by
        have hjk_f : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hjk
        have hk1 : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
          nlinarith
        exact (pow_le_pow_left₀ (by positivity) hjk_f 2).trans (le_self_pow₀ hk1 (by omega))
      calc ‖iteratedFDeriv ℝ j W x₀‖
        _ ≤ 3 * (j.factorial : ℝ) ^ 2 * M₀ ^ j := h1
        _ ≤ (3 : ℝ) ^ j * ((k.factorial : ℝ) ^ 2) ^ j * M₀ ^ j :=
            mul_le_mul_of_nonneg_right (mul_le_mul h3_pow hk_pow (by positivity) (by positivity))
              (pow_nonneg hM₀_pos.le j)
        _ = D_x₀ ^ j := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            change 3 * (k.factorial : ℝ) ^ 2 * M₀ = (k.factorial : ℝ) ^ 2 * (3 * M₀)
            ring
  have hlog_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ -Real.log t) (Ioi 0) :=
    (Real.contDiffOn_log.mono
      fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ mem_compl_singleton_iff.2 (mem_Ioi.1 ht).ne').neg
  have hcomp := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hW_range
    isOpen_Ioi.uniqueDiffOn hlog_smooth hW_smooth (by simp) x₀
    (C := (k.factorial : ℝ)) (D := D_x₀)
    (fun i him ↦ by rw [hW_x₀]; exact norm_iteratedFDerivWithin_neg_log_one_le k i (him.trans hαk))
    hW_j_bd
  have hcomp_smooth : ContDiff ℝ (⊤ : ℕ∞) ((fun t : ℝ ↦ -Real.log t) ∘ W) :=
    (hW_smooth.log fun x ↦ by rw [hW_eq x]; exact (Real.exp_pos _).ne').neg
  have hderiv_le : |Analysis.euclideanPartialDeriv α fbar x₀| ≤
      (k.factorial : ℝ) ^ (2 * k + 2) * (3 * M₀) ^ m := by
    rw [hfbar_W, euclidPartialDeriv_const_add hα1 (fbar x₀) hcomp_smooth x₀]
    refine (Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α _ x₀).trans
      (hcomp.trans ?_)
    dsimp only [D_x₀]; rw [mul_pow, ← pow_mul]
    have hm_fac : (m.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hαk
    have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hk_pow : (k.factorial : ℝ) ^ (2 * m) ≤ (k.factorial : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ hk1 (by omega)
    calc (m.factorial : ℝ) * (k.factorial : ℝ) * ((k.factorial : ℝ) ^ (2 * m) * (3 * M₀) ^ m)
      _ ≤ (k.factorial : ℝ) * (k.factorial : ℝ) *
            ((k.factorial : ℝ) ^ (2 * k) * (3 * M₀) ^ m) := by gcongr
      _ = (k.factorial : ℝ) ^ (2 * k + 2) * (3 * M₀) ^ m := by ring
  have h192_ge1 : (1 : ℝ) ≤ 192 * (d : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
    linarith
  have h192_pow : (192 * (d : ℝ) ^ 3) ^ m ≤ (192 * (d : ℝ) ^ 3) ^ k :=
    pow_le_pow_right₀ h192_ge1 hαk
  refine ⟨fun hx₀ ↦ hderiv_le.trans ?_, fun hx₀ ↦ hderiv_le.trans ?_⟩
  · have h3M₀ : 3 * M₀ ≤ (192 * (d : ℝ) ^ 3) * σ * (1 + σ ^ 2) := by
      dsimp only [M₀]
      have hsd : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by positivity, hd2⟩
      have hsx : Real.sqrt (σ * ‖x₀‖) ≤ (d : ℝ) * σ := by
        have hmul : σ * ‖x₀‖ ≤ ((d : ℝ) * σ) ^ 2 := by
          calc σ * ‖x₀‖ ≤ σ * (Real.sqrt d * σ) := mul_le_mul_of_nonneg_left hx₀ hσ.le
            _ ≤ σ * ((d : ℝ) * σ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsd hσ.le) hσ.le
            _ = (d : ℝ) * σ ^ 2 := by ring
            _ ≤ ((d : ℝ) * σ) ^ 2 := by
                rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg σ)
        exact Real.sqrt_le_iff.2 ⟨by positivity, hmul⟩
      have hσx : σ * ‖x₀‖ ≤ (d : ℝ) * σ ^ 2 := by
        calc σ * ‖x₀‖ ≤ σ * (Real.sqrt d * σ) := mul_le_mul_of_nonneg_left hx₀ hσ.le
          _ ≤ σ * ((d : ℝ) * σ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsd hσ.le) hσ.le
          _ = (d : ℝ) * σ ^ 2 := by ring
      have h2σ : 2 * σ ≤ 1 + σ ^ 2 := by nlinarith [sq_nonneg (σ - 1)]
      have hd_mul := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ 1 + σ + σ ^ 2 by positivity)
      have hsum : 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖ ≤
          4 * (d : ℝ) * (1 + σ ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2σ (show 0 ≤ (d : ℝ) by positivity)
        linarith [mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sq_nonneg σ)]
      calc 3 * (16 * (d : ℝ) ^ 2 * σ * (1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖))
        _ ≤ 48 * (d : ℝ) ^ 2 * σ * (4 * (d : ℝ) * (1 + σ ^ 2)) := by
            linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 48 * (d : ℝ) ^ 2 * σ by positivity)]
        _ = (192 * (d : ℝ) ^ 3) * σ * (1 + σ ^ 2) := by ring
    calc (k.factorial : ℝ) ^ (2 * k + 2) * (3 * M₀) ^ m
      _ ≤ (k.factorial : ℝ) ^ (2 * k + 2) * ((192 * (d : ℝ) ^ 3) * σ * (1 + σ ^ 2)) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3M₀ m) (by positivity)
      _ = (k.factorial : ℝ) ^ (2 * k + 2) * (192 * (d : ℝ) ^ 3) ^ m * σ ^ m * (1 + σ ^ 2) ^ m := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr
  · have h3M₀ : 3 * M₀ ≤ (192 * (d : ℝ) ^ 3) * σ *
        (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) := by
      dsimp only [M₀]
      have hσ_le_x : σ ≤ ‖x₀‖ := (le_mul_of_one_le_left hσ.le (Real.one_le_sqrt.2 hd1)).trans hx₀
      have hσ_le_sx : σ ≤ Real.sqrt (σ * ‖x₀‖) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left hσ_le_x hσ.le)
      have hσ2_le_σx : σ ^ 2 ≤ σ * ‖x₀‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hσ_le_x hσ.le
      have hsum : 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖ ≤
          4 * (d : ℝ) * (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) := by
        have h_a : 1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖ ≤
            4 * (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) := by linarith
        exact h_a.trans ((mul_le_mul_of_nonneg_right
          (by linarith : (4 : ℝ) ≤ 4 * (d : ℝ))
          (by positivity)).trans_eq (by ring))
      calc 3 * (16 * (d : ℝ) ^ 2 * σ * (1 + σ + σ ^ 2 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖))
        _ ≤ 48 * (d : ℝ) ^ 2 * σ * (4 * (d : ℝ) * (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖)) := by
            linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 48 * (d : ℝ) ^ 2 * σ by positivity)]
        _ = (192 * (d : ℝ) ^ 3) * σ * (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) := by ring
    calc (k.factorial : ℝ) ^ (2 * k + 2) * (3 * M₀) ^ m
      _ ≤ (k.factorial : ℝ) ^ (2 * k + 2) *
            ((192 * (d : ℝ) ^ 3) * σ * (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖)) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3M₀ m) (by positivity)
      _ = (k.factorial : ℝ) ^ (2 * k + 2) * (192 * (d : ℝ) ^ 3) ^ m *
            σ ^ m * (1 + Real.sqrt (σ * ‖x₀‖) + σ * ‖x₀‖) ^ m := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr

/-- **Shifted Subgaussian Derivative Bounds** (repaired Mena–Niles-Weed Proposition 1 across all
`σ > 0`): piecewise polynomial and multi-index derivative bounds for `f - ‖·‖²/2` and `g - ‖·‖²/2`
at unit temperature `ε = 1`. -/
theorem IsNormalizedSchroedingerPair.shifted_and_deriv_bounds_subgaussian
    {d : ℕ} [NeZero d] (k : ℕ) :
    ∃ C₀ C_k : ℝ, 0 < C₀ ∧ 0 < C_k ∧
      ∀ {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsNormalizedSchroedingerPair 1 P Q f g →
        let fbar := fun x ↦ f x - ‖x‖ ^ 2 / 2
        let gbar := fun y ↦ g y - ‖y‖ ^ 2 / 2
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x,
          (‖x‖ ≤ Real.sqrt d * σ →
            |fbar x| ≤ C₀ * (1 + σ ^ 4) ∧ |gbar x| ≤ C₀ * (1 + σ ^ 4)) ∧
          (Real.sqrt d * σ ≤ ‖x‖ →
            |fbar x| ≤ C₀ * (1 + (1 + σ ^ 2) * ‖x‖ ^ 2) ∧
            |gbar x| ≤ C₀ * (1 + (1 + σ ^ 2) * ‖x‖ ^ 2))) ∧
        (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
          ∀ x,
            let m := ∑ i, α i
            (‖x‖ ≤ Real.sqrt d * σ →
              |Analysis.euclideanPartialDeriv α fbar x| ≤ C_k * σ ^ m * (1 + σ ^ 2) ^ m ∧
              |Analysis.euclideanPartialDeriv α gbar x| ≤ C_k * σ ^ m * (1 + σ ^ 2) ^ m) ∧
            (Real.sqrt d * σ ≤ ‖x‖ →
              |Analysis.euclideanPartialDeriv α fbar x| ≤
                C_k * σ ^ m * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ m ∧
              |Analysis.euclideanPartialDeriv α gbar x| ≤
                C_k * σ ^ m * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ m)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  refine ⟨10 * (d : ℝ) ^ 3, (k.factorial : ℝ) ^ (2 * k + 2) * (192 * (d : ℝ) ^ 3) ^ k,
    by positivity, by positivity, fun {σ P Q} _ _ hP hQ {f g} hfg ↦ ?_⟩
  have hf0 := shifted_zero_bounds_left hP hQ hfg
  have hg0 := shifted_zero_bounds_left hQ hP (hfg.swap one_ne_zero)
  obtain ⟨hf_c, hfk⟩ := shifted_deriv_bounds_left k hP hQ hfg
  obtain ⟨hg_c, hgk⟩ := shifted_deriv_bounds_left k hQ hP (hfg.swap one_ne_zero)
  exact ⟨hf_c, hg_c,
    fun x ↦ ⟨fun hx ↦ ⟨(hf0 x).1 hx, (hg0 x).1 hx⟩, fun hx ↦ ⟨(hf0 x).2 hx, (hg0 x).2 hx⟩⟩,
    fun hk α hα1 hαk x ↦ ⟨fun hx ↦ ⟨(hfk hk α hα1 hαk x).1 hx, (hgk hk α hα1 hαk x).1 hx⟩,
      fun hx ↦ ⟨(hfk hk α hα1 hαk x).2 hx, (hgk hk α hα1 hαk x).2 hx⟩⟩⟩

private lemma one_add_pow_le_two_pow_mul {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k ≤ (2 : ℝ) ^ k * (1 + t ^ k) := by
  by_cases h1 : t ≤ 1
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht k]))
  · push Not at h1
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + t ≤ 2 * t) k).trans
      ((mul_pow 2 t k).le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

/-- **Global Subgaussian Polynomial and Derivative Bounds** across all `σ > 0` and all
`x ∈ ℝ^d`. -/
theorem IsNormalizedSchroedingerPair.polynomial_and_deriv_bounds_subgaussian
    {d : ℕ} [NeZero d] (k : ℕ) :
    ∃ C₀ C_k : ℝ, 0 < C₀ ∧ 0 < C_k ∧
      ∀ {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsNormalizedSchroedingerPair 1 P Q f g →
        ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x,
          |f x| ≤ C₀ * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) ∧
          |g x| ≤ C₀ * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2)) ∧
        (1 ≤ k → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ k →
          ∀ x,
            |Analysis.euclideanPartialDeriv α f x| ≤ C_k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) ∧
            |Analysis.euclideanPartialDeriv α g x| ≤ C_k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k)) := by
  obtain ⟨B₀, B_k, hB₀, hB_k, hmain⟩ :=
    IsNormalizedSchroedingerPair.shifted_and_deriv_bounds_subgaussian (d := d) k
  refine ⟨2 * B₀ + 1, (12 : ℝ) ^ k * B_k + (2 : ℝ) ^ k, by positivity, by positivity,
    fun {σ P Q} _ _ hP hQ {f g} hfg ↦ ?_⟩
  have hσ := hP.sigma_pos
  obtain ⟨hf_c, hg_c, h0, hder⟩ := hmain hP hQ hfg
  let hq : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hhq_c : ContDiff ℝ (⊤ : ℕ∞) hq := (contDiff_norm_sq ℝ).div_const 2
  have h0_one : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      (‖x‖ ≤ Real.sqrt d * σ → |u x - hq x| ≤ B₀ * (1 + σ ^ 4)) →
      (Real.sqrt d * σ ≤ ‖x‖ → |u x - hq x| ≤ B₀ * (1 + (1 + σ ^ 2) * ‖x‖ ^ 2)) →
      |u x| ≤ (2 * B₀ + 1) * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) := fun u x hc1 hc2 ↦ by
    have htri : |u x| ≤ |u x - hq x| + ‖x‖ ^ 2 / 2 := by
      have : u x = (u x - hq x) + hq x := by ring
      have hhq_nn : 0 ≤ hq x := by dsimp only [hq]; positivity
      exact (congr_arg abs this).le.trans ((abs_add_le _ _).trans
        (by rw [abs_of_nonneg hhq_nn]))
    have hσ2 : 2 * σ ^ 2 ≤ 1 + σ ^ 4 := by nlinarith [sq_nonneg (σ ^ 2 - 1)]
    have h1_σ4 : 1 + σ ^ 2 ≤ 2 * (1 + σ ^ 4) := by linarith [sq_nonneg σ, pow_nonneg hσ.le 4]
    have hq_le : ‖x‖ ^ 2 / 2 ≤ 1 * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) := by
      rw [one_mul]
      exact (by linarith [sq_nonneg ‖x‖] : ‖x‖ ^ 2 / 2 ≤ 1 + ‖x‖ ^ 2).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [pow_nonneg hσ.le 4]))
    rcases le_total ‖x‖ (Real.sqrt d * σ) with hx | hx
    · have hB_nn : 0 ≤ B₀ * (1 + σ ^ 4) := by positivity
      have hb1 : |u x - hq x| ≤ 2 * B₀ * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) :=
        (hc1 hx).trans <| (le_mul_of_one_le_right hB_nn (by linarith [sq_nonneg ‖x‖])).trans <|
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    · have h_in : 1 + (1 + σ ^ 2) * ‖x‖ ^ 2 ≤ 2 * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_right h1_σ4 (sq_nonneg ‖x‖), pow_nonneg hσ.le 4]
      have hb2 : |u x - hq x| ≤ 2 * B₀ * (1 + σ ^ 4) * (1 + ‖x‖ ^ 2) :=
        (hc2 hx).trans ((mul_le_mul_of_nonneg_left h_in hB₀.le).trans_eq (by ring))
      linarith
  have hder_one : 1 ≤ k → ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      ∀ (α : Fin d → ℕ), 1 ≤ ∑ i, α i → ∑ i, α i ≤ k → ∀ x : EuclideanSpace ℝ (Fin d),
      let m := ∑ i, α i
      (‖x‖ ≤ Real.sqrt d * σ →
        |Analysis.euclideanPartialDeriv α (fun z ↦ u z - hq z) x| ≤
          B_k * σ ^ m * (1 + σ ^ 2) ^ m) →
      (Real.sqrt d * σ ≤ ‖x‖ →
        |Analysis.euclideanPartialDeriv α (fun z ↦ u z - hq z) x| ≤
          B_k * σ ^ m * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖) ^ m) →
      |Analysis.euclideanPartialDeriv α u x| ≤
        ((12 : ℝ) ^ k * B_k + (2 : ℝ) ^ k) * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) := by
    intro hk u hu_c α hα1 hαk x m hc1 hc2
    have htri : |Analysis.euclideanPartialDeriv α u x| ≤
        |Analysis.euclideanPartialDeriv α (fun z ↦ u z - hq z) x| +
          |Analysis.euclideanPartialDeriv α hq x| := by
      conv_lhs => rw [show u = fun z ↦ (u z - hq z) + hq z by ext z; ring]
      rw [euclidPartialDeriv_add α (hu_c.sub hhq_c) hhq_c x]; exact abs_add_le _ _
    have hhq_der : |Analysis.euclideanPartialDeriv α hq x| ≤
        (2 : ℝ) ^ k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) :=
      ((Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α hq x).trans
        (norm_iteratedFDeriv_half_norm_sq_le m hα1 x)).trans <|
        ((pow_le_pow_right₀ (by linarith [norm_nonneg x]) hαk).trans
          (one_add_pow_le_two_pow_mul (norm_nonneg x) k)).trans <|
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hσ.le (3 * k)]))
          (by positivity)
    have hσ_le : σ ≤ 1 + σ ^ 3 := by
      by_cases h1 : σ ≤ 1; · linarith [pow_nonneg hσ.le 3]
      · push Not at h1; nlinarith [sq_nonneg σ]
    have hσ2_le : σ ^ 2 ≤ 1 + σ ^ 3 := by
      by_cases h1 : σ ≤ 1; · nlinarith [pow_nonneg hσ.le 3]
      · push Not at h1; nlinarith [sq_nonneg σ]
    have hubar : |Analysis.euclideanPartialDeriv α (fun z ↦ u z - hq z) x| ≤
        (12 : ℝ) ^ k * B_k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) := by
      have hbase_le : ∀ A : ℝ, 0 ≤ A → A ≤ 3 * (1 + σ ^ 3) * (1 + ‖x‖) →
          B_k * A ^ m ≤ (12 : ℝ) ^ k * B_k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) :=
        fun A hA hAle ↦ by
          have hp1 : A ^ m ≤ (3 * (1 + σ ^ 3) * (1 + ‖x‖)) ^ k :=
            (pow_le_pow_left₀ hA hAle m).trans
              (pow_le_pow_right₀ (by nlinarith [norm_nonneg x, pow_nonneg hσ.le 3]) hαk)
          have hp2 : (3 * (1 + σ ^ 3) * (1 + ‖x‖)) ^ k ≤
              (12 : ℝ) ^ k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) := by
            rw [mul_pow, mul_pow]
            have hs3 := one_add_pow_le_two_pow_mul (pow_nonneg hσ.le 3) k
            rw [← pow_mul] at hs3
            have hx3 := one_add_pow_le_two_pow_mul (norm_nonneg x) k
            calc (3 : ℝ) ^ k * (1 + σ ^ 3) ^ k * (1 + ‖x‖) ^ k
              _ ≤ (3 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 + σ ^ (3 * k))) *
                    ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) := by gcongr
              _ = ((3 : ℝ) * 2 * 2) ^ k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) := by
                  rw [mul_pow, mul_pow]; ring
              _ = (12 : ℝ) ^ k * (1 + σ ^ (3 * k)) * (1 + ‖x‖ ^ k) := by norm_num
          exact (mul_le_mul_of_nonneg_left (hp1.trans hp2) hB_k.le).trans_eq (by ring)
      rcases le_total ‖x‖ (Real.sqrt d * σ) with hx | hx
      · rw [mul_assoc, ← mul_pow] at hc1
        exact (hc1 hx).trans (hbase_le (σ * (1 + σ ^ 2)) (by positivity)
          (by nlinarith [norm_nonneg x, pow_nonneg hσ.le 3]))
      · rw [mul_assoc, ← mul_pow] at hc2
        refine (hc2 hx).trans (hbase_le (σ * (1 + Real.sqrt (σ * ‖x‖) + σ * ‖x‖))
          (by positivity) ?_)
        have heq : σ * Real.sqrt (σ * ‖x‖) = Real.sqrt (σ ^ 3 * ‖x‖) :=
          ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
            (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)).symm
        have hab : σ ^ 3 * ‖x‖ ≤ (1 + σ ^ 3) * (1 + ‖x‖) := by
          nlinarith [norm_nonneg x, pow_nonneg hσ.le 3]
        have h1_ge : 1 ≤ (1 + σ ^ 3) * (1 + ‖x‖) := by
          nlinarith [norm_nonneg x, pow_nonneg hσ.le 3]
        have hsq_term : σ * Real.sqrt (σ * ‖x‖) ≤ (1 + σ ^ 3) * (1 + ‖x‖) :=
          heq ▸ Real.sqrt_le_iff.2 ⟨by positivity, hab.trans (le_self_pow₀ h1_ge (by decide))⟩
        nlinarith [norm_nonneg x, pow_nonneg hσ.le 3]
    linarith
  exact ⟨hf_c, hg_c,
    fun x ↦ ⟨h0_one f x (fun hx ↦ ((h0 x).1 hx).1) (fun hx ↦ ((h0 x).2 hx).1),
      h0_one g x (fun hx ↦ ((h0 x).1 hx).2) (fun hx ↦ ((h0 x).2 hx).2)⟩,
    fun hk α hα1 hαk x ↦
      ⟨hder_one hk f hf_c α hα1 hαk x
        (fun hx ↦ ((hder hk α hα1 hαk x).1 hx).1) (fun hx ↦ ((hder hk α hα1 hαk x).2 hx).1),
       hder_one hk g hg_c α hα1 hαk x
        (fun hx ↦ ((hder hk α hα1 hαk x).1 hx).2) (fun hx ↦ ((hder hk α hα1 hαk x).2 hx).2)⟩⟩

private lemma iteratedFDeriv_eq_of_eq_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : n = 1) (f : E → F) (x : E)
    (u : Fin n → E) (v : E) (hu : ∀ k, u k = v) :
    iteratedFDeriv ℝ n f x u = fderiv ℝ f x v := by
  subst hn; rw [iteratedFDeriv_one_apply, hu 0]

/-- **Small-`σ` Sharpness**: at `d = 1` and `k = 1`, no constant `M > 0` makes either
`|(f - ‖·‖²/2)'(x)| ≤ M σ (σ + σ²)` (`‖x‖ ≤ σ`) or
`|(f - ‖·‖²/2)'(x)| ≤ M σ (√(σ ‖x‖) + σ ‖x‖)` (`‖x‖ ≥ σ`) hold uniformly as `σ → 0⁺`. -/
theorem not_uniform_small_sigma_shifted_deriv_bound :
    ¬ ∃ M : ℝ, 0 < M ∧
      ∀ (σ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ (f g : EuclideanSpace ℝ (Fin 1) → ℝ), IsNormalizedSchroedingerPair 1 P Q f g →
        (∀ x, ‖x‖ ≤ σ →
          |Analysis.euclideanPartialDeriv (Pi.single 0 1) (fun z ↦ f z - ‖z‖ ^ 2 / 2) x| ≤
            M * σ * (σ + σ ^ 2)) ∨
        (∀ x, σ ≤ ‖x‖ →
          |Analysis.euclideanPartialDeriv (Pi.single 0 1) (fun z ↦ f z - ‖z‖ ^ 2 / 2) x| ≤
            M * σ * (Real.sqrt (σ * ‖x‖) + σ * ‖x‖)) := by
  rintro ⟨M, hM, hall⟩
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ)).trans (by simp)
  let σ : ℝ := min (1 / 2 : ℝ) (1 / (8 * M))
  have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ_half : σ ≤ 1 / 2 := min_le_left _ _
  have hσ_M : σ ≤ 1 / (8 * M) := min_le_right _ _
  let a : E := (σ / 2) • e₀
  have ha_norm : ‖a‖ = σ / 2 := by
    rw [norm_smul, he₀_norm, Real.norm_of_nonneg (by positivity), mul_one]
  let P : Measure E := Measure.dirac 0
  let Q : Measure E := Measure.dirac a
  have hP_sub : IsEuclideanSubgaussian σ P := isEuclideanSubgaussian_dirac_zero hσ_pos
  have hQ_sub : IsEuclideanSubgaussian σ Q := by
    rw [isEuclideanSubgaussian_iff_lintegral]; refine ⟨hσ_pos, ?_⟩
    rw [lintegral_dirac' _ (by fun_prop), ha_norm]
    have harg : (σ / 2) ^ 2 / (2 * ((1 : ℕ) : ℝ) * σ ^ 2) = (1 / 8 : ℝ) := by
      push_cast; field_simp [hσ_pos.ne']; ring
    rw [harg]
    have hexp_le : Real.exp (1 / 8 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (Real.exp_nonneg (1 / 8)))
      have hprod : Real.exp (-1 / 8 : ℝ) * (2 * Real.exp (1 / 8 : ℝ)) = 2 := by
        rw [← mul_left_comm, ← Real.exp_add]; norm_num
      linarith
    exact (ENNReal.ofReal_le_ofReal hexp_le).trans_eq (by norm_num)
  let f : E → ℝ := fun x ↦ ‖x - a‖ ^ 2 / 2 - σ ^ 2 / 16
  let g : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 - σ ^ 2 / 16
  have hpair : IsSchroedingerPotentialPair 1 P Q f g := by
    refine ⟨by unfold f; fun_prop, by unfold g; fun_prop,
      integrable_dirac (by simp), integrable_dirac (by simp),
      fun x ↦ ⟨integrable_dirac (by simp), ?_⟩, fun y ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
    · rw [integral_dirac]; simp only [NNReal.coe_one, div_one, f, g, ha_norm]
      rw [show ‖x - a‖ ^ 2 / 2 - σ ^ 2 / 16 + ((σ / 2) ^ 2 / 2 - σ ^ 2 / 16) -
        ‖x - a‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
    · rw [integral_dirac]; simp only [NNReal.coe_one, div_one, f, g, zero_sub, norm_neg, ha_norm]
      rw [show (σ / 2) ^ 2 / 2 - σ ^ 2 / 16 + (‖y‖ ^ 2 / 2 - σ ^ 2 / 16) -
        ‖y‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hcost_eq := (hpair.entropicTransportCost_toReal_eq one_ne_zero).2
  rw [integral_dirac, integral_dirac] at hcost_eq
  have hf0_eq : f 0 = σ ^ 2 / 16 := by dsimp only [f]; rw [zero_sub, norm_neg, ha_norm]; ring
  have hga_eq : g a = σ ^ 2 / 16 := by dsimp only [g]; rw [ha_norm]; ring
  have hnorm_fg : IsNormalizedSchroedingerPair 1 P Q f g :=
    ⟨hpair, by rw [integral_dirac, hcost_eq, hf0_eq, hga_eq]; ring,
      by rw [integral_dirac, hcost_eq, hf0_eq, hga_eq]; ring⟩
  have hfbar_eq : (fun z : E ↦ f z - ‖z‖ ^ 2 / 2) = fun z ↦ -(innerSL ℝ a z) + σ ^ 2 / 16 := by
    ext z; dsimp only [f]; rw [norm_sub_sq_real, ha_norm, innerSL_apply_apply, real_inner_comm]
    ring
  have hderiv_val : ∀ x : E,
      |Analysis.euclideanPartialDeriv (Pi.single 0 1) (fun z ↦ f z - ‖z‖ ^ 2 / 2) x| =
        σ / 2 := fun x ↦ by
    have hsum1 : (∑ i : Fin 1, (Pi.single 0 1 : Fin 1 → ℕ) i) = 1 := by simp
    rw [Analysis.euclideanPartialDeriv_def, hfbar_eq]
    have hd : HasFDerivAt (fun z : E ↦ -(innerSL ℝ a z) + σ ^ 2 / 16) (-(innerSL ℝ a)) x := by
      simpa using ((innerSL ℝ a).hasFDerivAt (x := x)).neg.add_const (σ ^ 2 / 16)
    rw [iteratedFDeriv_eq_of_eq_one hsum1 _ x _ e₀
        (fun _ ↦ by dsimp only [e₀]; congr 1; exact Subsingleton.elim _ 0),
      hd.fderiv, neg_apply, innerSL_apply_apply]
    dsimp only [a]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
    simp only [RCLike.conj_to_real, one_pow, mul_one, abs_neg]
    exact abs_of_pos (half_pos hσ_pos)
  have hrhs_lt : M * σ * (σ + σ ^ 2) < σ / 2 := by
    have hMσ : M * σ ≤ 1 / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hσ_M hM.le
      have h2 : M * (1 / (8 * M)) = 1 / 8 := by field_simp [hM.ne']
      rwa [h2] at h1
    nlinarith
  rcases hall σ P Q hP_sub hQ_sub f g hnorm_fg with hcase1 | hcase2
  · have h0 := hcase1 0 (by simp [hσ_pos.le]); rw [hderiv_val 0] at h0; linarith
  · let x₁ : E := σ • e₀
    have hx₁_n : ‖x₁‖ = σ := by
      dsimp only [x₁]; rw [norm_smul, he₀_norm, Real.norm_of_nonneg hσ_pos.le, mul_one]
    have h1 := hcase2 x₁ hx₁_n.symm.le
    rw [hderiv_val x₁, hx₁_n, ← sq σ, Real.sqrt_sq hσ_pos.le] at h1; linarith

end MeasureTheory
