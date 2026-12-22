module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Computability.CommunicationComplexity.ApproximateRank
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Pi

/-!
# Bilinear Gaussian Projection Tails and Entrywise Low-Rank Matrix Compression

This module establishes row-orthonormal invariance of standard Gaussian product laws, sharp
two-sided exponential concentration for inner products under Gaussian random projections, and the
Srebro–Shraibman entrywise $\ell_\infty$ low-rank matrix factorization theorem:

1. **Row-orthonormal Gaussian invariance**: any rectangular matrix $L \in \mathbb{R}^{\kappa \times
   \iota}$ with $L L^\top = I_\kappa$ pushes the standard Gaussian product measure on
   $\mathbb{R}^\iota$ forward to the standard Gaussian product measure on $\mathbb{R}^\kappa$.
2. **Sharp bilinear Gaussian projection tail bound**: for $r \ge 1$, $\varepsilon > 0$, and
   $a, b \in \mathbb{R}^m$, the scaled projection $\varphi_G$ satisfies
   $\mathbb{P}(|\langle \varphi_G a, \varphi_G b \rangle - \langle a, b \rangle| > \varepsilon
   \|a\|_2 \|b\|_2) \le 2 \exp(-r (\varepsilon - \log(1 + \varepsilon)) / 2)$.
3. **Srebro–Shraibman entrywise low-rank compression**: for nonempty finite index sets
   $\iota, \kappa$, finite $\mu$, $\varepsilon \in (0, 1)$, $A \in \mathbb{R}^{\iota \times \mu}$,
   and $B \in \mathbb{R}^{\kappa \times \mu}$, there exists $G \in \mathbb{R}^{\iota \times \kappa}$
   of rank at most $\lceil 9 \log(3 |\iota| |\kappa|) / \varepsilon^2 \rceil$ with
   $\|A B^\top - G\|_\infty \le \varepsilon\, r_{\max}(A)\, r_{\max}(B)$, together with a strict
   rank-compression witness on $I_{1000}$.

## Main declarations

* `ProbabilityTheory.map_toEuclideanLin_pi_gaussianReal_of_mul_transpose_eq_one`,
  `ProbabilityTheory.map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one`
* `ProbabilityTheory.measureReal_bilinear_gaussianProjection_abs_ge_le_exp`
* `Matrix.srebroShraibmanRank`, `Matrix.srebroShraibmanRank_def`,
  `Matrix.srebroShraibmanRank_apply`, `Matrix.exists_rank_le_linfNorm_mul_transpose_sub_le`,
  `Matrix.exists_strict_rank_lt_srebroShraibman_witness`

## References

* Stanislav Budzinskiy, *When big data actually are low-rank, or entrywise approximation of
  certain function-generated matrices*, arXiv:2407.03250 (2024) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Row-Orthonormal Invariance of Standard Gaussian Product Measures -/

section RowOrthonormalInvariance

/-- A rectangular row-orthonormal matrix `L : Matrix κ ι ℝ` (`L * Lᵀ = 1`) pushes the standard
Gaussian product measure on `ι → ℝ` forward under `g ↦ (L.toEuclideanLin (WithLp.toLp 2 g)).ofLp`
to the standard Gaussian product measure on `κ → ℝ`. -/
theorem map_toEuclideanLin_pi_gaussianReal_of_mul_transpose_eq_one
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : Matrix κ ι ℝ} (hL : L * Lᵀ = 1) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
        (fun g : ι → ℝ ↦ (L.toEuclideanLin (WithLp.toLp 2 g)).ofLp) =
      Measure.pi fun _ : κ ↦ gaussianReal (0 : ℝ) 1 := by
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let μκ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal (0 : ℝ) 1
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L (0 : EuclideanSpace ℝ κ)
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = (1 : Matrix κ κ ℝ) := by
    rw [Matrix.mul_one]
    exact hL
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    map_zero, add_zero, hcov, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at haff
  have haff' : (μι.map (WithLp.toLp 2)).map L.toEuclideanLin.toContinuousLinearMap =
      μκ.map (WithLp.toLp 2) := by
    simpa only [PiLp.zero_apply, add_zero, LinearMap.coe_toContinuousLinearMap'] using haff
  have hofLp := congrArg (fun ν : Measure (EuclideanSpace ℝ κ) ↦ ν.map WithLp.ofLp) haff'
  have hmeas_toLp_ι : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hmeas_toLp_κ : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) :=
    (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).measurable
  have hmeas_ofLp_κ : Measurable (WithLp.ofLp : EuclideanSpace ℝ κ → (κ → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℝ)).measurable
  have hmeas_L : Measurable (L.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [Measure.map_map hmeas_ofLp_κ hmeas_L,
    Measure.map_map (hmeas_ofLp_κ.comp hmeas_L) hmeas_toLp_ι,
    Measure.map_map hmeas_ofLp_κ hmeas_toLp_κ] at hofLp
  simpa only [Function.comp_def, WithLp.ofLp_toLp, Measure.map_id, Measure.map_id',
    LinearMap.coe_toContinuousLinearMap', μι, μκ] using hofLp

/-- A rectangular row-orthonormal matrix `L : Matrix κ ι ℝ` (`L * Lᵀ = 1`) pushes the standard
Gaussian product measure on `ι → ℝ` forward under `L.mulVec` to the standard Gaussian product
measure on `κ → ℝ`. -/
theorem map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {L : Matrix κ ι ℝ} (hL : L * Lᵀ = 1) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map L.mulVec =
      Measure.pi fun _ : κ ↦ gaussianReal (0 : ℝ) 1 := by
  classical
  have hfun : (L.mulVec : (ι → ℝ) → (κ → ℝ)) =
      fun g : ι → ℝ ↦ (L.toEuclideanLin (WithLp.toLp 2 g)).ofLp := by
    funext g
    simp [Matrix.toEuclideanLin]
  rw [hfun]
  exact map_toEuclideanLin_pi_gaussianReal_of_mul_transpose_eq_one hL

end RowOrthonormalInvariance

/-! ### 2. Sharp Bilinear Gaussian Projection Tail Bound -/

section BilinearProjectionTail

private lemma four_mul_le_log_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    4 * t ≤ Real.log (1 + 2 * t) - Real.log (1 - 2 * t) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + 2 * x) - Real.log (1 - 2 * x) - 4 * x
  have hderiv : ∀ x ∈ Icc (0 : ℝ) t,
      HasDerivAt f (16 * x ^ 2 / ((1 + 2 * x) * (1 - 2 * x))) x := fun x hx ↦ by
    have hx_add : 0 < 1 + 2 * x := by linarith [hx.1]
    have hx_sub : 0 < 1 - 2 * x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y) 2 x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
      have hfun : (fun y : ℝ ↦ 1 - 2 * y) = fun y : ℝ ↦ 1 + (-2 : ℝ) * y := by
        funext y; ring
      rw [hfun]
      simpa using ((hasDerivAt_id' x).const_mul (-2 : ℝ)).const_add 1
    have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul 4
    exact (((h1.log hx_add.ne').sub (h2.log hx_sub.ne')).sub h3).congr_deriv
      (by field_simp; ring)
  have hle : f 0 ≤ f t := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' := interior_subset hx
      have hx_add : 0 < 1 + 2 * x := by linarith [hx'.1]
      have hx_sub : 0 < 1 - 2 * x := by linarith [hx'.2]
      positivity)
    (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  simp only [f, mul_zero, add_zero, sub_zero, Real.log_one] at hle
  linarith

private lemma endpoint_exp_le_endpoint_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (1 - 2 * t) * Real.exp (2 * t) ≤ (1 + 2 * t) * Real.exp (-2 * t) := by
  have hlog := four_mul_le_log_div ht0 ht1
  have h1 : 0 < 1 + 2 * t := by linarith
  have h2 : 0 < 1 - 2 * t := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2, le_div_iff₀ h2] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-2 * t)).le
  have hrew : Real.exp (4 * t) * (1 - 2 * t) * Real.exp (-2 * t) =
      (1 - 2 * t) * Real.exp (2 * t) := by
    calc
      Real.exp (4 * t) * (1 - 2 * t) * Real.exp (-2 * t) =
          (1 - 2 * t) * (Real.exp (4 * t) * Real.exp (-2 * t)) := by ring
      _ = (1 - 2 * t) * Real.exp (2 * t) := by
          rw [← Real.exp_add]
          ring_nf
  linarith

private lemma endpoint_le_quad_exp {t α : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - 2 * t) * Real.exp (2 * t) ≤
      (1 - 2 * α * t) * (1 + 2 * (1 - α) * t) * Real.exp (2 * t * (2 * α - 1)) := by
  set s : ℝ := 1 + t - 2 * α * t
  have hs_lo : 1 - t ≤ s := by nlinarith
  have hs_hi : s ≤ 1 + t := by nlinarith
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 - t ^ 2) * Real.exp (2 - 2 * x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (2 * (x - x ^ 2 + t ^ 2) * Real.exp (2 - 2 * x)) x :=
    fun x ↦ by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 - t ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_id' x).pow 2).sub_const (t ^ 2)
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (2 - 2 * y))
          ((-2) * Real.exp (2 - 2 * x)) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ 2 - 2 * y) (-2) x := by
          have hfun : (fun y : ℝ ↦ 2 - 2 * y) = fun y : ℝ ↦ 2 + (-2 : ℝ) * y := by
            funext y; ring
          rw [hfun]
          simpa using ((hasDerivAt_id' x).const_mul (-2 : ℝ)).const_add 2
        simpa [mul_comm] using hlin.exp
      exact (hp.mul he).congr_deriv (by ring)
  have hgs : g s =
      (1 - 2 * α * t) * (1 + 2 * (1 - α) * t) * Real.exp (2 * t * (2 * α - 1)) := by
    have hpoly : s ^ 2 - t ^ 2 = (1 - 2 * α * t) * (1 + 2 * (1 - α) * t) := by
      simp only [s]
      ring
    have hexp_arg : 2 - 2 * s = 2 * t * (2 * α - 1) := by
      simp only [s]
      ring
    simp only [g, hpoly, hexp_arg]
  rw [← hgs]
  by_cases hs_sign : 0 ≤ s - s ^ 2 + t ^ 2
  · have hmono : g (1 - t) ≤ g s := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc (1 - t) s)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx' := interior_subset hx
        have hsq : x - x ^ 2 + t ^ 2 ≥ s - s ^ 2 + t ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hpos : 0 ≤ x - x ^ 2 + t ^ 2 := hs_sign.trans hsq
        positivity)
      (left_mem_Icc.mpr hs_lo) (right_mem_Icc.mpr hs_lo) hs_lo
    have hg_lo : g (1 - t) = (1 - 2 * t) * Real.exp (2 * t) := by
      simp only [g]
      have h1 : (1 - t) ^ 2 - t ^ 2 = 1 - 2 * t := by ring
      have h2 : 2 - 2 * (1 - t) = 2 * t := by ring
      rw [h1, h2]
    linarith
  · push Not at hs_sign
    have hanti : g (1 + t) ≤ g s := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Icc s (1 + t))
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx' := interior_subset hx
        have hsq : x - x ^ 2 + t ^ 2 ≤ s - s ^ 2 + t ^ 2 := by nlinarith [hx'.1, hx'.2, hs_lo]
        have hneg : x - x ^ 2 + t ^ 2 ≤ 0 := hsq.trans hs_sign.le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
      (left_mem_Icc.mpr hs_hi) (right_mem_Icc.mpr hs_hi) hs_hi
    have hg_hi : g (1 + t) = (1 + 2 * t) * Real.exp (-2 * t) := by
      simp only [g]
      have h1 : (1 + t) ^ 2 - t ^ 2 = 1 + 2 * t := by ring
      have h2 : 2 - 2 * (1 + t) = -2 * t := by ring
      rw [h1, h2]
    linarith [endpoint_exp_le_endpoint_exp ht0.le ht1]

private lemma rpow_neg_half_quad_mul_exp_le {t α : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - 2 * t * α) ^ (-1 / 2 : ℝ) * (1 + 2 * t * (1 - α)) ^ (-1 / 2 : ℝ) *
        Real.exp (-t * (2 * α - 1)) ≤
      (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-t) := by
  have ha : 0 < 1 - 2 * t * α := by nlinarith
  have hb : 0 < 1 + 2 * t * (1 - α) := by nlinarith
  have hc : 0 < 1 - 2 * t := by linarith
  have hbase := endpoint_le_quad_exp ht0 ht1 hα0 hα1
  have hc_exp : 0 < (1 - 2 * t) * Real.exp (2 * t) := mul_pos hc (Real.exp_pos _)
  have hrpow := Real.rpow_le_rpow_of_nonpos hc_exp hbase (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hlhs : ((1 - 2 * α * t) * (1 + 2 * (1 - α) * t) *
        Real.exp (2 * t * (2 * α - 1))) ^ (-1 / 2 : ℝ) =
      (1 - 2 * t * α) ^ (-1 / 2 : ℝ) * (1 + 2 * t * (1 - α)) ^ (-1 / 2 : ℝ) *
        Real.exp (-t * (2 * α - 1)) := by
    have ha' : 1 - 2 * α * t = 1 - 2 * t * α := by ring
    have hb' : 1 + 2 * (1 - α) * t = 1 + 2 * t * (1 - α) := by ring
    rw [ha', hb', Real.mul_rpow (mul_pos ha hb).le (Real.exp_pos _).le,
      Real.mul_rpow ha.le hb.le, ← Real.exp_mul]
    congr 2
    ring
  have hrhs : ((1 - 2 * t) * Real.exp (2 * t)) ^ (-1 / 2 : ℝ) =
      (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-t) := by
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  linarith

private lemma mgf_dotProduct_mul_pi_gaussianReal
    {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    mgf (fun g : Fin m → ℝ ↦ (∑ j : Fin m, g j * u j) * (∑ j : Fin m, g j * v j))
        (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1) t =
      (1 - 2 * t * ((1 + ⟪u, v⟫) / 2)) ^ (-1 / 2 : ℝ) *
        (1 + 2 * t * ((1 - ⟪u, v⟫) / 2)) ^ (-1 / 2 : ℝ) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1
  set ρ : ℝ := ⟪u, v⟫
  set α : ℝ := (1 + ρ) / 2
  set β : ℝ := (1 - ρ) / 2
  set p : EuclideanSpace ℝ (Fin m) := u + v
  set q : EuclideanSpace ℝ (Fin m) := u - v
  have hu_sq : ∑ j : Fin m, (u j) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  have hv_sq : ∑ j : Fin m, (v j) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  have hp_sq : ‖p‖ ^ 2 = 4 * α := by
    rw [norm_add_sq_real, hu, hv]
    simp only [α, ρ]
    ring
  have hq_sq : ‖q‖ ^ 2 = 4 * β := by
    rw [norm_sub_sq_real, hu, hv]
    simp only [β, ρ]
    ring
  have hpq_orth : ∑ j : Fin m, p j * q j = 0 := by
    have hinner : ⟪p, q⟫ = 0 := by
      simp only [p, q, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm v u, hu, hv]
      ring
    simpa [PiLp.inner_apply, mul_comm] using hinner
  have hpolar : ∀ g : Fin m → ℝ,
      (∑ j : Fin m, g j * u j) * (∑ j : Fin m, g j * v j) =
        ((∑ j : Fin m, g j * p j) ^ 2 - (∑ j : Fin m, g j * q j) ^ 2) / 4 := fun g ↦ by
    have hp_sum : ∑ j : Fin m, g j * p j =
        (∑ j : Fin m, g j * u j) + ∑ j : Fin m, g j * v j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [p, mul_add]
    have hq_sum : ∑ j : Fin m, g j * q j =
        (∑ j : Fin m, g j * u j) - ∑ j : Fin m, g j * v j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [q, mul_sub]
    rw [hp_sum, hq_sum]
    ring
  by_cases hp0 : p = 0
  · have hα0 : α = 0 := by
      have h0 : ‖p‖ ^ 2 = 0 := by simp [hp0]
      linarith
    have hβ1 : β = 1 := by
      have hsum : α + β = 1 := by simp only [α, β]; ring
      linarith
    have hq_eq : q = (2 : ℝ) • u := by
      have hv_eq : v = -u := eq_neg_of_add_eq_zero_right hp0
      simp only [q, hv_eq, sub_neg_eq_add, two_smul]
    let L : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ u j
    have hL : L * Lᵀ = 1 := by
      ext i k
      have hik : i = k := Subsingleton.elim i k
      subst hik
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
      simpa only [sq] using hu_sq
    have hmap := map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one hL
    let X : (Fin 1 → ℝ) → ℝ := fun c ↦ ∑ i : Fin 1, (-1 : ℝ) * (c i) ^ 2
    have hcomp : (fun g : Fin m → ℝ ↦ (∑ j : Fin m, g j * u j) * (∑ j : Fin m, g j * v j)) =
        X ∘ L.mulVec := by
      funext g
      rw [hpolar g]
      have hp_g : ∑ j : Fin m, g j * p j = 0 := by simp [hp0]
      have hq_g : ∑ j : Fin m, g j * q j = 2 * ∑ j : Fin m, u j * g j := by
        rw [hq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
      simp only [X, Function.comp_apply, Fin.sum_univ_one, Matrix.mulVec, dotProduct, L,
        Matrix.of_apply, hp_g, hq_g]
      ring
    have hmeasL : Measurable L.mulVec :=
      Measurable.of_eval fun _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hmeasX : Measurable X := by fun_prop
    rw [hcomp, ← mgf_map hmeasL.aemeasurable
      ((hmeasX.const_mul t).exp.aestronglyMeasurable), hmap,
      TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (fun _ ↦ by linarith)]
    simp [hα0, hβ1]
  · by_cases hq0 : q = 0
    · have hβ0 : β = 0 := by
        have h0 : ‖q‖ ^ 2 = 0 := by simp [hq0]
        linarith
      have hα1 : α = 1 := by
        have hsum : α + β = 1 := by simp only [α, β]; ring
        linarith
      have hp_eq : p = (2 : ℝ) • u := by
        have hv_eq : u = v := sub_eq_zero.mp hq0
        simp only [p, ← hv_eq, two_smul]
      let L : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ u j
      have hL : L * Lᵀ = 1 := by
        ext i k
        have hik : i = k := Subsingleton.elim i k
        subst hik
        simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.one_apply_eq]
        simpa only [sq] using hu_sq
      have hmap := map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one hL
      let X : (Fin 1 → ℝ) → ℝ := fun c ↦ ∑ i : Fin 1, (1 : ℝ) * (c i) ^ 2
      have hcomp : (fun g : Fin m → ℝ ↦ (∑ j : Fin m, g j * u j) * (∑ j : Fin m, g j * v j)) =
          X ∘ L.mulVec := by
        funext g
        rw [hpolar g]
        have hq_g : ∑ j : Fin m, g j * q j = 0 := by simp [hq0]
        have hp_g : ∑ j : Fin m, g j * p j = 2 * ∑ j : Fin m, u j * g j := by
          rw [hp_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
        simp only [X, Function.comp_apply, Fin.sum_univ_one, Matrix.mulVec, dotProduct, L,
          Matrix.of_apply, hp_g, hq_g]
        ring
      have hmeasL : Measurable L.mulVec :=
        Measurable.of_eval fun _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      have hmeasX : Measurable X := by fun_prop
      rw [hcomp, ← mgf_map hmeasL.aemeasurable
        ((hmeasX.const_mul t).exp.aestronglyMeasurable), hmap,
        TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (fun _ ↦ by linarith)]
      simp [hα1, hβ0]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      let L : Matrix (Fin 2) (Fin m) ℝ :=
        Matrix.of fun i j ↦ if i = 0 then ‖p‖⁻¹ * p j else ‖q‖⁻¹ * q j
      have hL : L * Lᵀ = 1 := by
        ext i k
        by_cases hi : i = 0 <;> by_cases hk : k = 0
        · subst hi hk
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            ↓reduceIte, Matrix.one_apply_eq]
          have hsum : ∑ j : Fin m, ‖p‖⁻¹ * p j * (‖p‖⁻¹ * p j) =
              (‖p‖ ^ 2)⁻¹ * ∑ j : Fin m, (p j) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hp_sum_sq : ∑ j : Fin m, (p j) ^ 2 = ‖p‖ ^ 2 := by
            have h := EuclideanSpace.norm_sq_eq p
            simpa only [Real.norm_eq_abs, sq_abs] using h.symm
          rw [hsum, hp_sum_sq, inv_mul_cancel₀ (pow_ne_zero 2 hp_pos.ne')]
        · have hik : i ≠ k := by omega
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            hi, hk, ↓reduceIte, Matrix.one_apply_ne hik]
          have hsum : ∑ j : Fin m, ‖p‖⁻¹ * p j * (‖q‖⁻¹ * q j) =
              (‖p‖⁻¹ * ‖q‖⁻¹) * ∑ j : Fin m, p j * q j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum, hpq_orth, mul_zero]
        · have hik : i ≠ k := by omega
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            hi, hk, ↓reduceIte, Matrix.one_apply_ne hik]
          have hsum : ∑ j : Fin m, ‖q‖⁻¹ * q j * (‖p‖⁻¹ * p j) =
              (‖p‖⁻¹ * ‖q‖⁻¹) * ∑ j : Fin m, p j * q j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum, hpq_orth, mul_zero]
        · have hik : i = k := by omega
          subst hik
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            hi, ↓reduceIte, Matrix.one_apply_eq]
          have hsum : ∑ j : Fin m, ‖q‖⁻¹ * q j * (‖q‖⁻¹ * q j) =
              (‖q‖ ^ 2)⁻¹ * ∑ j : Fin m, (q j) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hq_sum_sq : ∑ j : Fin m, (q j) ^ 2 = ‖q‖ ^ 2 := by
            have h := EuclideanSpace.norm_sq_eq q
            simpa only [Real.norm_eq_abs, sq_abs] using h.symm
          rw [hsum, hq_sum_sq, inv_mul_cancel₀ (pow_ne_zero 2 hq_pos.ne')]
      have hmap := map_mulVec_pi_gaussianReal_of_mul_transpose_eq_one hL
      let w : Fin 2 → ℝ := fun i ↦ if i = 0 then α else -β
      let X : (Fin 2 → ℝ) → ℝ := fun c ↦ ∑ i : Fin 2, w i * (c i) ^ 2
      have hcomp : (fun g : Fin m → ℝ ↦ (∑ j : Fin m, g j * u j) * (∑ j : Fin m, g j * v j)) =
          X ∘ L.mulVec := by
        funext g
        rw [hpolar g]
        have hc0 : (L.mulVec g 0) ^ 2 = (‖p‖ ^ 2)⁻¹ * (∑ j : Fin m, g j * p j) ^ 2 := by
          have h0 : L.mulVec g 0 = ‖p‖⁻¹ * ∑ j : Fin m, g j * p j := by
            simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h0]
          ring
        have hc1 : (L.mulVec g 1) ^ 2 = (‖q‖ ^ 2)⁻¹ * (∑ j : Fin m, g j * q j) ^ 2 := by
          have h1 : L.mulVec g 1 = ‖q‖⁻¹ * ∑ j : Fin m, g j * q j := by
            simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, h10, ↓reduceIte,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1]
          ring
        have hα_pos : α ≠ 0 := by
          have : 0 < 4 * α := hp_sq ▸ sq_pos_of_pos hp_pos
          linarith
        have hβ_pos : β ≠ 0 := by
          have : 0 < 4 * β := hq_sq ▸ sq_pos_of_pos hq_pos
          linarith
        simp only [X, w, Function.comp_apply, Fin.sum_univ_two, h10, ↓reduceIte,
          hc0, hc1, hp_sq, hq_sq]
        field_simp
        ring
      have hcs := abs_real_inner_le_norm u v
      rw [hu, hv, mul_one] at hcs
      have hρ_le : ρ ≤ 1 := (abs_le.mp hcs).2
      have hρ_ge : -1 ≤ ρ := (abs_le.mp hcs).1
      have hw_lt : ∀ i : Fin 2, 2 * t * w i < 1 := fun i ↦ by
        by_cases hi : i = 0
        · simp only [w, hi, ↓reduceIte, α]
          nlinarith
        · simp only [w, hi, ↓reduceIte, β]
          nlinarith
      have hmeasL : Measurable L.mulVec :=
        Measurable.of_eval fun _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      have hmeasX : Measurable X := by fun_prop
      rw [hcomp, ← mgf_map hmeasL.aemeasurable
        ((hmeasX.const_mul t).exp.aestronglyMeasurable), hmap,
        TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hw_lt, Fin.prod_univ_two]
      simp only [w, h10, ↓reduceIte]
      congr 2
      ring

private lemma measureReal_bilinear_unit_gt_le_exp
    {r m : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    {u v : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (jlGaussianMatrixMeasure r m).real
        {G | ε <
          @inner ℝ _ _ (gaussianProjectionLinearMap G u) (gaussianProjectionLinearMap G v) -
            @inner ℝ _ _ u v} ≤
      Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let rowLaw : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1
  let f : (Fin m → ℝ) → ℝ := fun g ↦ (∑ j : Fin m, g j * u j) * (∑ j : Fin m, g j * v j)
  let S : (Fin r → Fin m → ℝ) → ℝ := fun G ↦ ∑ l : Fin r, f (G l)
  set ρ : ℝ := ⟪u, v⟫
  set α : ℝ := (1 + ρ) / 2
  have hcs := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at hcs
  have hα0 : 0 ≤ α := by simp only [α, ρ]; linarith [(abs_le.mp hcs).1]
  have hα1 : α ≤ 1 := by simp only [α, ρ]; linarith [(abs_le.mp hcs).2]
  set t : ℝ := ε / (2 * (1 + ε))
  have h1ε_pos : 0 < 1 + ε := by linarith
  have ht0 : 0 < t := div_pos hε (by positivity)
  have ht1 : t < 1 / 2 := by
    rw [show t = ε / (2 * (1 + ε)) from rfl, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmgf_row : mgf f rowLaw t =
      (1 - 2 * t * α) ^ (-1 / 2 : ℝ) * (1 + 2 * t * (1 - α)) ^ (-1 / 2 : ℝ) := by
    have h1mα : (1 - ρ) / 2 = 1 - α := by simp only [α]; ring
    simpa only [f, rowLaw, α, ρ, h1mα] using mgf_dotProduct_mul_pi_gaussianReal hu hv ht0 ht1
  have hmgf_S : mgf S (jlGaussianMatrixMeasure r m) t = (mgf f rowLaw t) ^ r := by
    rw [jlGaussianMatrixMeasure_def, TauCeti.mgf_sum_pi (fun _ : Fin r ↦ f) t]
    simp [rowLaw]
  have hmgf_pos : 0 < mgf S (jlGaussianMatrixMeasure r m) t := by
    rw [hmgf_S, hmgf_row]
    have ha : 0 < 1 - 2 * t * α := by nlinarith
    have hb : 0 < 1 + 2 * t * (1 - α) := by nlinarith
    exact pow_pos (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)) r
  have hint : Integrable (fun G ↦ Real.exp (t * S G)) (jlGaussianMatrixMeasure r m) :=
    mgf_pos_iff.mp hmgf_pos
  have hinner_eq : ∀ G : Fin r → Fin m → ℝ,
      @inner ℝ _ _ (gaussianProjectionLinearMap G u) (gaussianProjectionLinearMap G v) =
        S G / (r : ℝ) := fun G ↦ by
    rw [PiLp.inner_apply]
    have hterm : ∀ l : Fin r,
        @inner ℝ _ _ (gaussianProjectionLinearMap G u l) (gaussianProjectionLinearMap G v l) =
          (r : ℝ)⁻¹ * f (G l) := fun l ↦ by
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        gaussianProjectionLinearMap_apply, gaussianProjectionLinearMap_apply]
      have hsq : √(r : ℝ) * √(r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      calc
        1 / √(r : ℝ) * (∑ j : Fin m, G l j * v j) *
            (1 / √(r : ℝ) * ∑ j : Fin m, G l j * u j) =
          (1 / (√(r : ℝ) * √(r : ℝ))) * f (G l) := by simp only [f]; ring
        _ = (r : ℝ)⁻¹ * f (G l) := by rw [hsq, one_div]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, div_eq_inv_mul]
  have hsub : {G : Fin r → Fin m → ℝ | ε <
        @inner ℝ _ _ (gaussianProjectionLinearMap G u) (gaussianProjectionLinearMap G v) -
          @inner ℝ _ _ u v} ⊆
      {G : Fin r → Fin m → ℝ | (r : ℝ) * (ρ + ε) ≤ S G} := fun G hG ↦ by
    simp only [Set.mem_ofPred_eq, hinner_eq G] at hG ⊢
    have hlt : (ρ + ε) * (r : ℝ) < S G := (lt_div_iff₀ hr_pos).mp (by linarith)
    linarith
  have htail := (measureReal_mono hsub).trans
    (measure_ge_le_exp_mul_mgf ((r : ℝ) * (ρ + ε)) ht0.le hint)
  have hstep : Real.exp (-t * ((r : ℝ) * (ρ + ε))) * mgf S (jlGaussianMatrixMeasure r m) t ≤
      Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) := by
    have hsplit :
        Real.exp (-t * ((r : ℝ) * (ρ + ε))) * mgf S (jlGaussianMatrixMeasure r m) t =
        (mgf f rowLaw t * Real.exp (-t * ρ) * Real.exp (-t * ε)) ^ r := by
      rw [hmgf_S, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      calc
        Real.exp (-t * ((r : ℝ) * (ρ + ε))) * (mgf f rowLaw t) ^ r =
            (mgf f rowLaw t) ^ r *
              (Real.exp ((r : ℝ) * (-t * ρ)) * Real.exp ((r : ℝ) * (-t * ε))) := by
          rw [← Real.exp_add]
          ring_nf
        _ = (mgf f rowLaw t) ^ r * Real.exp (↑r * (-t * ρ)) * Real.exp (↑r * (-t * ε)) := by ring
    rw [hsplit]
    have hρ_eq : ρ = 2 * α - 1 := by simp only [α]; ring
    have hrow_le : mgf f rowLaw t * Real.exp (-t * ρ) ≤
        (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-t) := by
      rw [hmgf_row, hρ_eq]
      exact rpow_neg_half_quad_mul_exp_le ht0 ht1 hα0 hα1
    have hfactor_le : mgf f rowLaw t * Real.exp (-t * ρ) * Real.exp (-t * ε) ≤
        Real.exp (-(ε - Real.log (1 + ε)) / 2) := by
      have hm := mul_le_mul_of_nonneg_right hrow_le (Real.exp_pos (-t * ε)).le
      have h1_2t : 1 - 2 * t = (1 + ε)⁻¹ := by
        simp only [t]
        field_simp
        ring
      have hrpow_eq : (1 - 2 * t) ^ (-1 / 2 : ℝ) = Real.exp (Real.log (1 + ε) / 2) := by
        rw [h1_2t, Real.rpow_def_of_pos (inv_pos.mpr h1ε_pos), Real.log_inv]
        congr 1
        ring
      have hexp_eq : (1 - 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-t) * Real.exp (-t * ε) =
          Real.exp (-(ε - Real.log (1 + ε)) / 2) := by
        rw [hrpow_eq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [t]
        field_simp
        ring
      linarith
    have hfactor_nonneg : 0 ≤ mgf f rowLaw t * Real.exp (-t * ρ) * Real.exp (-t * ε) :=
      mul_nonneg (mul_nonneg mgf_nonneg (Real.exp_pos _).le) (Real.exp_pos _).le
    calc
      (mgf f rowLaw t * Real.exp (-t * ρ) * Real.exp (-t * ε)) ^ r ≤
          (Real.exp (-(ε - Real.log (1 + ε)) / 2)) ^ r :=
        pow_le_pow_left₀ hfactor_nonneg hfactor_le r
      _ = Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
  exact htail.trans hstep

/-- **Sharp bilinear Gaussian projection tail bound**: for `1 ≤ r`, `0 < ε`, and any vectors
`a, b : EuclideanSpace ℝ (Fin m)`, the probability under `jlGaussianMatrixMeasure r m` that the
inner product `⟪gaussianProjectionLinearMap G a, gaussianProjectionLinearMap G b⟫` deviates from
`⟪a, b⟫` by more than `ε * ‖a‖ * ‖b‖` is at most `2 * exp (-r * (ε - log (1 + ε)) / 2)`. -/
theorem measureReal_bilinear_gaussianProjection_abs_ge_le_exp
    {r m : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (a b : EuclideanSpace ℝ (Fin m)) :
    (jlGaussianMatrixMeasure r m).real
        {G | ε * ‖a‖ * ‖b‖ <
          |@inner ℝ _ _ (gaussianProjectionLinearMap G a) (gaussianProjectionLinearMap G b) -
            @inner ℝ _ _ a b|} ≤
      2 * Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) := by
  by_cases ha : a = 0
  · subst ha
    have hemp : {G : Fin r → Fin m → ℝ | ε * ‖(0 : EuclideanSpace ℝ (Fin m))‖ * ‖b‖ <
        |@inner ℝ _ _ (gaussianProjectionLinearMap G 0) (gaussianProjectionLinearMap G b) -
          @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin m)) b|} = ∅ := by
      ext G
      simp
    rw [hemp, measureReal_empty]
    positivity
  · by_cases hb : b = 0
    · subst hb
      have hemp : {G : Fin r → Fin m → ℝ | ε * ‖a‖ * ‖(0 : EuclideanSpace ℝ (Fin m))‖ <
          |@inner ℝ _ _ (gaussianProjectionLinearMap G a) (gaussianProjectionLinearMap G 0) -
            @inner ℝ _ _ a (0 : EuclideanSpace ℝ (Fin m))|} = ∅ := by
        ext G
        simp
      rw [hemp, measureReal_empty]
      positivity
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hab_pos : 0 < ‖a‖ * ‖b‖ := mul_pos ha_pos hb_pos
      set u : EuclideanSpace ℝ (Fin m) := ‖a‖⁻¹ • a
      set v : EuclideanSpace ℝ (Fin m) := ‖b‖⁻¹ • b
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ ha_pos.ne']
      have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hb_pos.ne']
      have hnv : ‖-v‖ = 1 := by simp [hv]
      have ha_eq : a = ‖a‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ ha_pos.ne']
      have hb_eq : b = ‖b‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hb_pos.ne']
      have hsub : {G : Fin r → Fin m → ℝ | ε * ‖a‖ * ‖b‖ <
            |@inner ℝ _ _ (gaussianProjectionLinearMap G a) (gaussianProjectionLinearMap G b) -
              @inner ℝ _ _ a b|} ⊆
          {G | ε < @inner ℝ _ _ (gaussianProjectionLinearMap G u)
              (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v} ∪
          {G | ε < @inner ℝ _ _ (gaussianProjectionLinearMap G u)
              (gaussianProjectionLinearMap G (-v)) - @inner ℝ _ _ u (-v)} := fun G hG ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hG ⊢
        have hscale : @inner ℝ _ _ (gaussianProjectionLinearMap G a)
              (gaussianProjectionLinearMap G b) - @inner ℝ _ _ a b =
            (‖a‖ * ‖b‖) * (@inner ℝ _ _ (gaussianProjectionLinearMap G u)
              (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v) := by
          conv_lhs => rw [ha_eq, hb_eq]
          simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hscale, abs_mul, abs_of_pos hab_pos] at hG
        have hlt : ε < |@inner ℝ _ _ (gaussianProjectionLinearMap G u)
            (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v| := by nlinarith
        rcases lt_abs.mp hlt with h1 | h2
        · exact Or.inl h1
        · right
          simp only [map_neg, inner_neg_right]
          linarith
      calc
        (jlGaussianMatrixMeasure r m).real
            {G | ε * ‖a‖ * ‖b‖ <
              |@inner ℝ _ _ (gaussianProjectionLinearMap G a) (gaussianProjectionLinearMap G b) -
                @inner ℝ _ _ a b|} ≤
          (jlGaussianMatrixMeasure r m).real
            ({G | ε < @inner ℝ _ _ (gaussianProjectionLinearMap G u)
                (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v} ∪
             {G | ε < @inner ℝ _ _ (gaussianProjectionLinearMap G u)
                (gaussianProjectionLinearMap G (-v)) - @inner ℝ _ _ u (-v)}) :=
          measureReal_mono hsub
        _ ≤ (jlGaussianMatrixMeasure r m).real
              {G | ε < @inner ℝ _ _ (gaussianProjectionLinearMap G u)
                  (gaussianProjectionLinearMap G v) - @inner ℝ _ _ u v} +
            (jlGaussianMatrixMeasure r m).real
              {G | ε < @inner ℝ _ _ (gaussianProjectionLinearMap G u)
                  (gaussianProjectionLinearMap G (-v)) - @inner ℝ _ _ u (-v)} :=
          measureReal_union_le _ _
        _ ≤ Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) +
            Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) :=
          add_le_add (measureReal_bilinear_unit_gt_le_exp hr hε hu hv)
            (measureReal_bilinear_unit_gt_le_exp hr hε hu hnv)
        _ = 2 * Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) := by ring

end BilinearProjectionTail

end ProbabilityTheory

/-! ### 3. Srebro–Shraibman Entrywise Low-Rank Matrix Compression -/

namespace Matrix

section SrebroShraibmanCompression

/-- The Srebro–Shraibman target rank `⌈9 * log (3 * n₁ * n₂) / ε ^ 2⌉₊` for entrywise `ℓ_∞`
low-rank approximation of a matrix factorization `A * Bᵀ` of shape `n₁ × n₂`. -/
noncomputable def srebroShraibmanRank (n₁ n₂ : ℕ) (ε : ℝ) : ℕ :=
  ⌈9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε ^ 2⌉₊

/-- Function-level definitional formula for `Matrix.srebroShraibmanRank`. -/
theorem srebroShraibmanRank_def :
    srebroShraibmanRank =
      fun (n₁ n₂ : ℕ) (ε : ℝ) ↦ ⌈9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε ^ 2⌉₊ := by
  rfl

/-- Pointwise evaluation formula for `Matrix.srebroShraibmanRank`. -/
@[simp, grind =]
theorem srebroShraibmanRank_apply (n₁ n₂ : ℕ) (ε : ℝ) :
    srebroShraibmanRank n₁ n₂ ε = ⌈9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε ^ 2⌉₊ := by
  rfl

private lemma sq_div_nine_lt_bilinear_rate {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ 2 / 9 < (ε - Real.log (1 + ε)) / 2 := by
  let φ : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - 2 / 9 * x ^ 2
  have hderiv : ∀ x ∈ Icc (0 : ℝ) ε,
      HasDerivAt φ (x * (5 - 4 * x) / (9 * (1 + x))) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ ↦ y - Real.log (1 + y))
        (1 - 1 / (1 + x)) x :=
      (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hx1.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 / 9 * y ^ 2) (4 / 9 * x) x := by
      simpa [mul_assoc] using (((hasDerivAt_id' x).pow 2).const_mul (2 / 9 : ℝ)).congr_deriv
        (by ring)
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  have hlt : φ 0 < φ ε := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ε)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hx5 : 0 < 5 - 4 * x := by linarith [hx.2]
      have hx1 : 0 < 9 * (1 + x) := by linarith [hx.1]
      positivity)
    (left_mem_Icc.mpr hε0.le) (right_mem_Icc.mpr hε0.le) hε0
  simp only [φ, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at hlt
  linarith

/-- **Srebro–Shraibman entrywise low-rank compression**: for nonempty finite row index types
`ι, κ`, any finite inner index type `μ`, `0 < ε < 1`, and matrices `A : Matrix ι μ ℝ`,
`B : Matrix κ μ ℝ`, there exists `G : Matrix ι κ ℝ` of rank at most
`srebroShraibmanRank (Fintype.card ι) (Fintype.card κ) ε` satisfying
`(A * Bᵀ - G).linfNorm ≤ ε * A.maxRowEuclideanNorm * B.maxRowEuclideanNorm`. -/
theorem exists_rank_le_linfNorm_mul_transpose_sub_le
    {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty ι] [Nonempty κ]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : Matrix ι μ ℝ) (B : Matrix κ μ ℝ) :
    ∃ G : Matrix ι κ ℝ,
      G.rank ≤ srebroShraibmanRank (Fintype.card ι) (Fintype.card κ) ε ∧
      (A * Bᵀ - G).linfNorm ≤ ε * A.maxRowEuclideanNorm * B.maxRowEuclideanNorm := by
  classical
  set n₁ : ℕ := Fintype.card ι
  set n₂ : ℕ := Fintype.card κ
  set m : ℕ := Fintype.card μ
  have hn₁ : 1 ≤ n₁ := Fintype.card_pos
  have hn₂ : 1 ≤ n₂ := Fintype.card_pos
  have hn₁_real : (1 : ℝ) ≤ (n₁ : ℝ) := Nat.one_le_cast.mpr hn₁
  have hn₂_real : (1 : ℝ) ≤ (n₂ : ℝ) := Nat.one_le_cast.mpr hn₂
  have h3nn_gt_one : (1 : ℝ) < 3 * (n₁ : ℝ) * (n₂ : ℝ) := by nlinarith
  have h3nn_pos : (0 : ℝ) < 3 * (n₁ : ℝ) * (n₂ : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) := Real.log_pos h3nn_gt_one
  set r : ℕ := srebroShraibmanRank n₁ n₂ ε
  have hquot_pos : 0 < 9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε ^ 2 := by positivity
  have hr1 : 1 ≤ r := Nat.ceil_pos.mpr hquot_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_ge : 9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε ^ 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hrate : ε ^ 2 / 9 < (ε - Real.log (1 + ε)) / 2 := sq_div_nine_lt_bilinear_rate hε0 hε1
  have hexp_lt :
      2 * Real.exp (-(r : ℝ) * (ε - Real.log (1 + ε)) / 2) <
        2 / (3 * (n₁ : ℝ) * (n₂ : ℝ)) := by
    have hlog_lt : Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) <
        (r : ℝ) * (ε - Real.log (1 + ε)) / 2 := by
      have h1 : Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) ≤ (r : ℝ) * (ε ^ 2 / 9) := by
        have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0.ne'
        have hm := mul_le_mul_of_nonneg_right hr_ge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 9)
        have hlhs : 9 * Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) / ε ^ 2 * (ε ^ 2 / 9) =
            Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) := by
          field_simp
        linarith
      have h2 : (r : ℝ) * (ε ^ 2 / 9) < (r : ℝ) * ((ε - Real.log (1 + ε)) / 2) :=
        mul_lt_mul_of_pos_left hrate hr_pos
      linarith
    have hexp := Real.exp_lt_exp.mpr (show -(r : ℝ) * (ε - Real.log (1 + ε)) / 2 <
        -Real.log (3 * (n₁ : ℝ) * (n₂ : ℝ)) by linarith)
    rw [Real.exp_neg, Real.exp_log h3nn_pos] at hexp
    linarith [hexp, div_eq_mul_inv (2 : ℝ) (3 * (n₁ : ℝ) * (n₂ : ℝ))]
  let e₃ : μ ≃ Fin m := Fintype.equivFin μ
  let a : ι → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ WithLp.toLp 2 (fun p : Fin m ↦ A i (e₃.symm p))
  let b : κ → EuclideanSpace ℝ (Fin m) :=
    fun j ↦ WithLp.toLp 2 (fun p : Fin m ↦ B j (e₃.symm p))
  have ha_norm : ∀ i : ι, ‖a i‖ ≤ A.maxRowEuclideanNorm := fun i ↦ by
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ p : Fin m, ‖A i (e₃.symm p)‖ ^ 2) = ∑ u : μ, ‖A i u‖ ^ 2 :=
      Equiv.sum_comp e₃.symm fun u ↦ ‖A i u‖ ^ 2
    rw [hsum]
    exact A.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i
  have hb_norm : ∀ j : κ, ‖b j‖ ≤ B.maxRowEuclideanNorm := fun j ↦ by
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ p : Fin m, ‖B j (e₃.symm p)‖ ^ 2) = ∑ u : μ, ‖B j u‖ ^ 2 :=
      Equiv.sum_comp e₃.symm fun u ↦ ‖B j u‖ ^ 2
    rw [hsum]
    exact B.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm j
  have hinner_ab : ∀ (i : ι) (j : κ), ⟪a i, b j⟫ = (A * Bᵀ) i j := fun i j ↦ by
    rw [PiLp.inner_apply, Matrix.mul_apply]
    have hsum : (∑ p : Fin m, ⟪A i (e₃.symm p), B j (e₃.symm p)⟫) =
        ∑ u : μ, A i u * B j u := by
      rw [Equiv.sum_comp e₃.symm fun u ↦ ⟪A i u, B j u⟫]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
    simpa [Matrix.transpose_apply] using hsum
  let P := ProbabilityTheory.jlGaussianMatrixMeasure r m
  let Bad : ι × κ → Set (Fin r → Fin m → ℝ) := fun p ↦
    {G | ε * ‖a p.1‖ * ‖b p.2‖ <
      |@inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap G (a p.1))
          (ProbabilityTheory.gaussianProjectionLinearMap G (b p.2)) -
        @inner ℝ _ _ (a p.1) (b p.2)|}
  have hbad_lt : ∀ p : ι × κ, P.real (Bad p) < 2 / (3 * (n₁ : ℝ) * (n₂ : ℝ)) := fun p ↦
    (ProbabilityTheory.measureReal_bilinear_gaussianProjection_abs_ge_le_exp
      hr1 hε0 (a p.1) (b p.2)).trans_lt hexp_lt
  have hunion_lt : P.real (⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p) < 1 := by
    have hsum_lt : ∑ p ∈ (Finset.univ : Finset (ι × κ)), P.real (Bad p) <
        ∑ _p ∈ (Finset.univ : Finset (ι × κ)), (2 / (3 * (n₁ : ℝ) * (n₂ : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hbad_lt p
    have hconst_sum : (∑ _p ∈ (Finset.univ : Finset (ι × κ)), (2 / (3 * (n₁ : ℝ) * (n₂ : ℝ)))) =
        2 / 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
        show (Fintype.card ι : ℝ) = n₁ from rfl, show (Fintype.card κ : ℝ) = n₂ from rfl]
      have hn1_ne : (n₁ : ℝ) ≠ 0 := by linarith
      have hn2_ne : (n₂ : ℝ) ≠ 0 := by linarith
      field_simp
    calc
      P.real (⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p) ≤
          ∑ p ∈ (Finset.univ : Finset (ι × κ)), P.real (Bad p) :=
        measureReal_biUnion_finset_le Finset.univ Bad
      _ < 2 / 3 := hconst_sum ▸ hsum_lt
      _ < 1 := by norm_num
  have hexists_G₀ : ∃ G₀ : Fin r → Fin m → ℝ, ∀ (i : ι) (j : κ), G₀ ∉ Bad (i, j) := by
    by_contra! h_all
    have huniv : (Set.univ : Set (Fin r → Fin m → ℝ)) ⊆
        ⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p := fun G _ ↦ by
      obtain ⟨i, j, hij⟩ := h_all G
      exact Set.mem_biUnion (Finset.mem_univ (i, j)) hij
    have h1 : (1 : ℝ) ≤ P.real (⋃ p ∈ (Finset.univ : Finset (ι × κ)), Bad p) := by
      have hp_univ : P.real Set.univ = 1 := probReal_univ (μ := P)
      exact hp_univ ▸ measureReal_mono huniv (measure_ne_top P _)
    linarith
  obtain ⟨G₀, hG₀⟩ := hexists_G₀
  let M_A : Matrix ι (Fin r) ℝ :=
    Matrix.of fun i l ↦ ProbabilityTheory.gaussianProjectionLinearMap G₀ (a i) l
  let M_B : Matrix κ (Fin r) ℝ :=
    Matrix.of fun j l ↦ ProbabilityTheory.gaussianProjectionLinearMap G₀ (b j) l
  refine ⟨M_A * M_Bᵀ, ?_, ?_⟩
  · calc
      (M_A * M_Bᵀ).rank ≤ M_A.rank := Matrix.rank_mul_le_left M_A M_Bᵀ
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width M_A
      _ = r := Fintype.card_fin r
  · have hbound_nonneg : 0 ≤ ε * A.maxRowEuclideanNorm * B.maxRowEuclideanNorm :=
      mul_nonneg (mul_nonneg hε0.le A.maxRowEuclideanNorm_nonneg) B.maxRowEuclideanNorm_nonneg
    rw [linfNorm_le_iff hbound_nonneg]
    intro i j
    have hij : |@inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap G₀ (a i))
          (ProbabilityTheory.gaussianProjectionLinearMap G₀ (b j)) -
        @inner ℝ _ _ (a i) (b j)| ≤ ε * ‖a i‖ * ‖b j‖ :=
      not_lt.mp (hG₀ i j)
    have hG_ij : (M_A * M_Bᵀ) i j =
        @inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap G₀ (a i))
          (ProbabilityTheory.gaussianProjectionLinearMap G₀ (b j)) := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [M_A, M_B, mul_comm]
    calc
      |(A * Bᵀ - M_A * M_Bᵀ) i j| =
          |@inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap G₀ (a i))
            (ProbabilityTheory.gaussianProjectionLinearMap G₀ (b j)) -
            @inner ℝ _ _ (a i) (b j)| := by
        rw [Matrix.sub_apply, ← hinner_ab i j, hG_ij, abs_sub_comm]
      _ ≤ ε * ‖a i‖ * ‖b j‖ := hij
      _ ≤ ε * A.maxRowEuclideanNorm * B.maxRowEuclideanNorm := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ha_norm i) hε0.le) (hb_norm j)
          (norm_nonneg _) (mul_nonneg hε0.le A.maxRowEuclideanNorm_nonneg)

/-- Concrete strict rank-compression witness for `Matrix.srebroShraibmanRank` and
`Matrix.exists_rank_le_linfNorm_mul_transpose_sub_le` on `1 : Matrix (Fin 1000) (Fin 1000) ℝ` at
`ε = 1 / 2`: the compressed matrix `G` is nonzero and has rank strictly below the exact rank `1000`
while approximating every entry within `1 / 2`. -/
theorem exists_strict_rank_lt_srebroShraibman_witness :
    let A : Matrix (Fin 1000) (Fin 1000) ℝ := 1
    srebroShraibmanRank 1000 1000 (1 / 2) < (A * Aᵀ).rank ∧
      ∃ G : Matrix (Fin 1000) (Fin 1000) ℝ,
        G ≠ 0 ∧ G.rank ≤ srebroShraibmanRank 1000 1000 (1 / 2) ∧
          G.rank < (A * Aᵀ).rank ∧ (A * Aᵀ - G).linfNorm ≤ 1 / 2 := by
  intro A
  have hAA : A * Aᵀ = (1 : Matrix (Fin 1000) (Fin 1000) ℝ) := by
    simp [A]
  have hrank : (A * Aᵀ).rank = 1000 := by
    rw [hAA, Matrix.rank_one, Fintype.card_fin]
  have hlt_1000 : srebroShraibmanRank 1000 1000 (1 / 2) < 1000 := by
    have hle_999 : srebroShraibmanRank 1000 1000 (1 / 2) ≤ 999 := by
      rw [srebroShraibmanRank_apply, Nat.ceil_le]
      have hlog : Real.log (3 * (1000 : ℝ) * (1000 : ℝ)) < 22 * Real.log 2 := by
        have hlt : 3 * (1000 : ℝ) * (1000 : ℝ) < (2 : ℝ) ^ (22 : ℕ) := by norm_num
        have hlog_pow : Real.log ((2 : ℝ) ^ (22 : ℕ)) = 22 * Real.log 2 := by
          rw [Real.log_pow]
          norm_num
        exact hlog_pow ▸ Real.log_lt_log (by norm_num) hlt
      have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have hbound :
          9 * Real.log (3 * (1000 : ℝ) * (1000 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (999 : ℝ) := by
        have hdiv :
            9 * Real.log (3 * (1000 : ℝ) * (1000 : ℝ)) / (1 / 2 : ℝ) ^ 2 =
              36 * Real.log (3 * (1000 : ℝ) * (1000 : ℝ)) := by
          ring
        rw [hdiv]
        linarith
      simpa using hbound
    omega
  have hmaxA : A.maxRowEuclideanNorm ≤ 1 := by
    rw [maxRowEuclideanNorm_le_iff A zero_le_one]
    intro i
    have hrow : (∑ j : Fin 1000, ‖A i j‖ ^ 2) = 1 := by
      have hterm : ∀ j : Fin 1000, ‖A i j‖ ^ 2 = if j = i then (1 : ℝ) else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          simp [A]
        · have hij : i ≠ j := Ne.symm hji
          simp [A, Matrix.one_apply_ne hij, hji]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      simp
    rw [hrow, Real.sqrt_one]
  obtain ⟨G, hGrank, hGerr⟩ := exists_rank_le_linfNorm_mul_transpose_sub_le
    (ι := Fin 1000) (κ := Fin 1000) (μ := Fin 1000)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) A A
  simp only [Fintype.card_fin] at hGrank
  have herr_half : (A * Aᵀ - G).linfNorm ≤ 1 / 2 := by
    have hprod_le : (1 / 2 : ℝ) * A.maxRowEuclideanNorm * A.maxRowEuclideanNorm ≤ 1 / 2 := by
      have hnn : 0 ≤ A.maxRowEuclideanNorm := A.maxRowEuclideanNorm_nonneg
      nlinarith
    exact hGerr.trans hprod_le
  have hG_ne : G ≠ 0 := by
    intro hG0
    subst hG0
    have hdiag := abs_apply_le_linfNorm (A * Aᵀ - 0) 0 0
    have h1 : (1 : ℝ) ≤ (A * Aᵀ - 0).linfNorm := by
      simpa only [sub_zero, hAA, Matrix.one_apply_eq, abs_one] using hdiag
    linarith
  rw [hrank]
  exact ⟨hlt_1000, G, hG_ne, hGrank, hGrank.trans_lt hlt_1000, herr_half⟩

end SrebroShraibmanCompression

end Matrix
