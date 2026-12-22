module

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Angle Lifting and Local Secant-Angle Bounds in the Plane

Develops continuous real angle lifting for unit-modulus complex maps on compact convex sets in
`ℝ × ℝ` and proves the local secant-angle convergence estimates along regular `C²` arcs,
non-cusp corners in `(-π, π)`, and `±π` cusps, under standard Lean axioms.

## Main declarations

* `EuclideanGeometry.complexUnitDir`: unit complex direction `‖z‖⁻¹ • z` and basic API.
* `EuclideanGeometry.exists_angleLift_convex`: existence of a continuous real angle lift on any
  compact convex subset of `ℝ × ℝ`.
* `EuclideanGeometry.eq_of_continuousOn_exp_I_mul_eq_one`,
  `EuclideanGeometry.angleLift_sub_eq_arccos_sub_of_im_nonneg`,
  `EuclideanGeometry.angleLift_sub_eq_neg_arccos_sub_of_im_nonpos`: uniqueness and half-plane
  increment formulas for continuous angle lifts on intervals.
* `EuclideanGeometry.tendsto_complexUnitDir_sub_right`,
  `EuclideanGeometry.tendsto_complexUnitDir_sub_left`,
  `EuclideanGeometry.continuousOn_angleDeriv_of_contDiff`: one-sided secant direction limits and
  continuity of the turning integrand.
* `EuclideanGeometry.eventually_arc_secant_angle_bound`,
  `EuclideanGeometry.eventually_noncusp_corner_angle_bound`,
  `EuclideanGeometry.eventually_cusp_corner_angle_bound`: uniform small-step secant-angle bounds
  along smooth arcs, non-cusp corners, and cusps.

## References

* Gábor Domokos, Ákos G. Horváth, Krisztina Regős, *A two-vertex theorem for normal tilings*,
  arXiv:2110.02323 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace EuclideanGeometry

/-! ### Section 1: Unit Complex Directions and Convex Angle Lifting -/

section UnitDirections

/-- Unit direction vector `‖z‖⁻¹ • z` of a complex number `z`. -/
noncomputable def complexUnitDir (z : ℂ) : ℂ := (‖z‖⁻¹ : ℝ) • z

theorem complexUnitDir_def (z : ℂ) : complexUnitDir z = (‖z‖⁻¹ : ℝ) • z := by rfl

@[simp]
theorem complexUnitDir_neg (z : ℂ) : complexUnitDir (-z) = -complexUnitDir z := by
  rw [complexUnitDir_def, complexUnitDir_def, norm_neg, smul_neg]

/-- Every nonzero complex number has unit-norm direction `complexUnitDir z`. -/
theorem norm_complexUnitDir {z : ℂ} (hz : z ≠ 0) : ‖complexUnitDir z‖ = 1 := by
  rw [complexUnitDir_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Positive real scaling leaves `complexUnitDir` unchanged. -/
theorem complexUnitDir_smul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    complexUnitDir (r • z) = complexUnitDir z := by
  rw [complexUnitDir_def, complexUnitDir_def, norm_smul, Real.norm_of_nonneg hr.le, mul_inv,
    smul_smul]; congr 1; field_simp [hr.ne']

/-- For nonzero `z`, `conj (complexUnitDir z) * complexUnitDir z = 1`. -/
theorem complexUnitDir_mul_conj_self {z : ℂ} (hz : z ≠ 0) :
    starRingEnd ℂ (complexUnitDir z) * complexUnitDir z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_complexUnitDir hz]; norm_num

/-- `complexUnitDir ∘ f` is continuous on `s` whenever `f` is continuous and nonvanishing on `s`.
-/
theorem continuousOn_complexUnitDir {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    ContinuousOn (fun x ↦ complexUnitDir (f x)) s :=
  (hf.norm.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr (hne x hx)).smul hf

/-- Any unit-modulus complex number `z` equals `exp (I * arg z)`. -/
theorem exp_I_mul_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h; exact h

/-- If `exp (I * x) = u` and `‖u₀‖ = 1`, then `exp (I * (x - arg u₀)) = conj u₀ * u`. -/
theorem exp_I_mul_sub_arg {x : ℝ} {u₀ u : ℂ} (hu₀ : ‖u₀‖ = 1)
    (hx : Complex.exp (Complex.I * (x : ℂ)) = u) :
    Complex.exp (Complex.I * ((x - Complex.arg u₀ : ℝ) : ℂ)) = starRingEnd ℂ u₀ * u := by
  have hinv : u₀⁻¹ = starRingEnd ℂ u₀ :=
    inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀]; norm_num)
  push_cast; rw [mul_sub, Complex.exp_sub, hx, exp_I_mul_arg_of_norm_eq_one hu₀,
    div_eq_mul_inv, hinv, mul_comm]

/-- A real number `x` satisfying `exp (I * x) = 1` is an integer multiple of `2π`. -/
theorem exists_int_mul_two_pi_of_exp_I_mul_eq_one {x : ℝ}
    (h : Complex.exp (Complex.I * (x : ℂ)) = 1) : ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) :=
  let ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h; ⟨k, by simpa using congrArg Complex.im hk⟩

private lemma ev_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < c :=
  nhdsWithin_le_nhds (Iio_mem_nhds hc)

private lemma inv_eq_conj_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u⁻¹ = starRingEnd ℂ u :=
  inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num)

private lemma mul_smul_re (a b : ℂ) (r : ℝ) : (a * (r • b)).re = r * (a * b).re := by
  rw [Complex.real_smul, mul_left_comm, Complex.mul_re]; simp

private lemma mul_smul_im (a b : ℂ) (r : ℝ) : (a * (r • b)).im = r * (a * b).im := by
  rw [Complex.real_smul, mul_left_comm, Complex.mul_im]; simp

private lemma conj_complexUnitDir_mul_re (w u : ℂ) :
    (starRingEnd ℂ (complexUnitDir w) * u).re = ‖w‖⁻¹ * (starRingEnd ℂ w * u).re := by
  rw [complexUnitDir_def, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
    Complex.mul_re]; simp

private lemma exp_I_mul_sub_arg_sub_arg {x : ℝ} {u₀ u : ℂ} (hu₀ : ‖u₀‖ = 1)
    (hx : Complex.exp (Complex.I * (x : ℂ)) = u) :
    Complex.exp (Complex.I * ((x - Complex.arg u₀ - Complex.arg (starRingEnd ℂ u₀ * u) : ℝ) : ℂ))
      = 1 := by
  have hmu : ‖starRingEnd ℂ u₀ * u‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hu₀, one_mul, ← hx, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
  rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, exp_I_mul_sub_arg hu₀ hx,
    exp_I_mul_arg_of_norm_eq_one hmu, div_self (norm_ne_zero_iff.mp (by rw [hmu]; norm_num))]

private lemma norm_complexUnitDir_sub_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖complexUnitDir x - complexUnitDir y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hy_pos := norm_pos_iff.mpr hy; have hx_pos := norm_pos_iff.mpr hx
  rw [show complexUnitDir x - complexUnitDir y = (‖y‖⁻¹ : ℝ) • (x - y) + ((‖x‖⁻¹ - ‖y‖⁻¹) • x) by
    rw [complexUnitDir_def, complexUnitDir_def, smul_sub, sub_smul]; abel]
  have h1 : ‖(‖y‖⁻¹ : ℝ) • (x - y)‖ = ‖x - y‖ / ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_eq_div]
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) • x‖ ≤ ‖x - y‖ / ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp [hx_pos.ne', hy_pos.ne'],
      abs_div, abs_of_pos (mul_pos hx_pos hy_pos),
      show |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ by
        field_simp [hx_pos.ne', hy_pos.ne'], abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hy_pos.le
  exact (norm_add_le _ _).trans (by
    linarith [show 2 * ‖x - y‖ / ‖y‖ = ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ by ring])

private lemma norm_sub_deriv_mul_le {γ : ℝ → ℂ} {x y z ρ : ℝ} (hγ : ContDiff ℝ 1 γ)
    (hxy : x ≤ y) (hbound : ∀ τ ∈ Ioc x y, ‖deriv γ τ - deriv γ z‖ ≤ ρ) :
    ‖(γ y - γ x) - (y - x) • deriv γ z‖ ≤ ρ * (y - x) := by
  have hd_c := hγ.continuous_deriv le_rfl
  rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hγ.differentiable one_ne_zero τ).hasDerivAt) (hd_c.intervalIntegrable x y)).symm,
    show (∫ τ in x..y, deriv γ τ) - (y - x) • deriv γ z = ∫ τ in x..y, (deriv γ τ - deriv γ z) by
      rw [intervalIntegral.integral_sub (hd_c.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const]]
  simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := ρ) (a := x) (b := y)
      (f := fun τ ↦ deriv γ τ - deriv γ z) fun τ hτ ↦ hbound τ (by rwa [uIoc_of_le hxy] at hτ)

/-- Continuous angle lifting on any compact convex subset `K ⊆ ℝ × ℝ`: for any continuous
unit-norm map `g : ℝ × ℝ → ℂ` on `K`, basepoint `p₀ ∈ K`, and initial angle `α₀` satisfying
`exp (I * α₀) = g p₀`, there exists a continuous real lift `α` on `K` with `α p₀ = α₀` and
`exp (I * α p) = g p` for all `p ∈ K`. -/
theorem exists_angleLift_convex {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ K) {g : ℝ × ℝ → ℂ}
    (hg_cont : ContinuousOn g K) (hg_unit : ∀ p ∈ K, ‖g p‖ = 1)
    {α₀ : ℝ} (hα₀ : Complex.exp (Complex.I * (α₀ : ℂ)) = g p₀) :
    ∃ α : ℝ × ℝ → ℝ, ContinuousOn α K ∧ α p₀ = α₀ ∧
      ∀ p ∈ K, Complex.exp (Complex.I * (α p : ℂ)) = g p := by
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hg_cont) 1 one_pos
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall p₀
  set M := max R 1; obtain ⟨N, hN⟩ := exists_nat_gt (M / δ)
  have hNr : (0 : ℝ) < N :=
    lt_of_lt_of_le (div_pos (lt_of_lt_of_le one_pos (le_max_right R 1)) hδ) hN.le
  have hMN_lt : M / (N : ℝ) < δ := (div_lt_iff₀ hNr).mpr (by rw [div_lt_iff₀ hδ] at hN; linarith)
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun k p ↦ (1 - (k : ℝ) / N) • p₀ + ((k : ℝ) / N) • p
  have hstep_mem : ∀ k ≤ N, ∀ p ∈ K, step k p ∈ K := fun k hk p hp ↦
    hK_conv hp₀ hp (sub_nonneg.mpr ((div_le_one hNr).mpr (by exact_mod_cast hk)))
      (div_nonneg (Nat.cast_nonneg k) hNr.le) (sub_add_cancel 1 _)
  let ratio : ℕ → ℝ × ℝ → ℂ := fun k p ↦ starRingEnd ℂ (g (step k p)) * g (step (k + 1) p)
  have hcm_g : ∀ p ∈ K, starRingEnd ℂ (g p) * g p = 1 := fun p hp ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hg_unit p hp]; norm_num
  have hratio_slit : ∀ k < N, ∀ p ∈ K, ratio k p ∈ Complex.slitPlane := fun k hk p hp ↦ by
    have hstep_sub : step (k + 1) p - step k p = ((1 : ℝ) / N) • (p - p₀) := by
      ext <;> simp only [step, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Nat.cast_add, Nat.cast_one] <;>
        field_simp [hNr.ne'] <;> ring
    have hdist : dist (step (k + 1) p) (step k p) < δ := by
      rw [dist_eq_norm, hstep_sub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hNr.le),
        ← dist_eq_norm]
      have := (mem_closedBall.mp (hR hp)).trans (le_max_left R 1)
      nlinarith [div_nonneg zero_le_one hNr.le, hMN_lt, show (1 : ℝ) / N * M = M / N by ring]
    have hns : ‖ratio k p - 1‖ < 1 := by
      rw [show ratio k p - 1 = starRingEnd ℂ (g (step k p)) *
            (g (step (k + 1) p) - g (step k p)) by
          dsimp only [ratio]; rw [mul_sub, hcm_g _ (hstep_mem k hk.le p hp)],
        norm_mul, RCLike.norm_conj, hg_unit _ (hstep_mem k hk.le p hp), one_mul, ← dist_eq_norm]
      exact hδ_uc _ (hstep_mem (k + 1) hk p hp) _ (hstep_mem k hk.le p hp) hdist
    have h1 := Complex.abs_re_le_norm (ratio k p - 1); rw [Complex.sub_re, Complex.one_re] at h1
    exact Or.inl (by linarith [(abs_lt.mp (h1.trans_lt hns)).1])
  refine ⟨fun p ↦ α₀ + ∑ k ∈ Finset.range N, Complex.arg (ratio k p), ?_, ?_, ?_⟩
  · have hsc : ∀ m : ℕ, Continuous (step m) := fun m ↦
      continuous_const.add (continuous_id.const_smul ((m : ℝ) / N))
    have hterm : ∀ k < N, ContinuousOn (fun p ↦ Complex.arg (ratio k p)) K := fun k hkN p hp ↦
      (Complex.continuousAt_arg (hratio_slit k hkN p hp)).comp_continuousWithinAt
        (((Complex.continuous_conj.comp_continuousOn
          (hg_cont.comp (hsc k).continuousOn fun q hq ↦ hstep_mem k hkN.le q hq)).mul
          (hg_cont.comp (hsc (k + 1)).continuousOn fun q hq ↦ hstep_mem (k + 1) hkN q hq)) p hp)
    refine continuousOn_const.add ?_
    suffices ∀ m ≤ N, ContinuousOn (fun p ↦ ∑ k ∈ Finset.range m, Complex.arg (ratio k p)) K from
      this N le_rfl
    intro m hm; induction m with
    | zero => simpa using (continuousOn_const (c := (0 : ℝ)) (s := K))
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]; exact (ih (Nat.le_of_succ_le hm)).add (hterm m hm)
  · simp [ratio, show ∀ k, step k p₀ = p₀ from fun k ↦ by
      dsimp only [step]; rw [← add_smul, sub_add_cancel, one_smul], hcm_g p₀ hp₀]
  · intro p hp
    have hprod : Complex.exp (Complex.I * ((α₀ + ∑ k ∈ Finset.range N,
          Complex.arg (ratio k p) : ℝ) : ℂ)) = g p₀ * ∏ k ∈ Finset.range N, ratio k p := by
      push_cast; rw [mul_add, Complex.exp_add, hα₀, Finset.mul_sum, Complex.exp_sum]
      congr 1; refine Finset.prod_congr rfl fun k hk ↦ exp_I_mul_arg_of_norm_eq_one ?_
      have hkN := Finset.mem_range.mp hk
      rw [norm_mul, RCLike.norm_conj, hg_unit _ (hstep_mem k hkN.le p hp),
        hg_unit _ (hstep_mem (k + 1) hkN p hp), mul_one]
    have htel : ∀ m ≤ N, (∏ k ∈ Finset.range m, ratio k p) =
        starRingEnd ℂ (g p₀) * g (step m p) := fun m hm ↦ by
      induction m with
      | zero => rw [Finset.prod_range_zero, show step 0 p = p₀ by simp [step], hcm_g p₀ hp₀]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hm)]; dsimp only [ratio]
        linear_combination starRingEnd ℂ (g p₀) * g (step (m + 1) p) *
          hcm_g _ (hstep_mem m (Nat.le_of_succ_le hm) p hp)
    rw [hprod, htel N le_rfl, show step N p = p by simp [step, div_self hNr.ne']]
    linear_combination g p * hcm_g p₀ hp₀

end UnitDirections

/-! ### Section 2: Interval Uniqueness and Half-Plane Angle Increments -/

section IntervalLifts

/-- A continuous real function `f` on `[a, b]` satisfying `exp (I * f t) = 1` is constant on the
endpoints (`f b = f a`). -/
theorem eq_of_continuousOn_exp_I_mul_eq_one {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h1 : ∀ t ∈ Icc a b, Complex.exp (Complex.I * (f t : ℂ)) = 1) : f b = f a := by
  let q : ℝ → ℝ := fun t ↦ (f t - f a) / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hq_int : ∀ t ∈ Icc a b, ∃ n : ℤ, q t = n := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exists_int_mul_two_pi_of_exp_I_mul_eq_one (show Complex.exp (Complex.I *
        ((f t - f a : ℝ) : ℂ)) = 1 by
      push_cast; rw [mul_sub, Complex.exp_sub, h1 t ht, h1 a (left_mem_Icc.mpr hab), div_one])
    exact ⟨n, by dsimp only [q]; rw [div_eq_iff h2pi]; linarith⟩
  have hqb : q b = 0 := by
    by_contra hne; obtain ⟨n, hn⟩ := hq_int b (right_mem_Icc.mpr hab)
    have : (1 : ℝ) ≤ |q b| := by
      rw [hn, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs fun h0 ↦ hne (by rw [hn, h0]; simp)
    obtain ⟨c, hc, hqc⟩ := intermediate_value_Icc hab
      ((hf.sub continuousOn_const).div_const (2 * Real.pi)).abs
      (show (1 / 2 : ℝ) ∈ Icc |q a| |q b| from ⟨by simp [q], by linarith⟩)
    obtain ⟨k, hk⟩ := hq_int c hc
    have : (2 * |k| : ℤ) = 1 := by exact_mod_cast (show (2 * ((|k| : ℤ) : ℝ)) = 1 by
      rw [Int.cast_abs, ← hk]; dsimp only [q, Pi.sub_apply] at hqc ⊢; linarith)
    omega
  linarith [(div_eq_zero_iff.mp hqb).resolve_right h2pi]

private lemma mem_Icc_zero_pi_of_sin_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfa : f a ∈ Icc 0 Real.pi)
    (hsin : ∀ t ∈ Icc a b, 0 ≤ Real.sin (f t)) : ∀ t ∈ Icc a b, f t ∈ Icc 0 Real.pi := fun t ht ↦ by
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · push Not at hlt; set y := max (f t) (-Real.pi / 2)
    have hy1 : y < 0 := max_lt hlt (by linarith [Real.pi_pos])
    have : -Real.pi / 2 ≤ y := le_max_right _ _
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2))
      ⟨le_max_left _ _, hy1.le.trans hfa.1⟩
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -y) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at this; linarith [hfc ▸ hsin c ⟨hc.1, hc.2.trans ht.2⟩]
  · push Not at hgt; set y := min (f t) (3 * Real.pi / 2)
    have hy1 : Real.pi < y := lt_min hgt (by linarith [Real.pi_pos])
    have : y ≤ 3 * Real.pi / 2 := min_le_right _ _
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc le_rfl ht.2))
      ⟨hfa.2.trans hy1.le, min_le_left _ _⟩
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < y - Real.pi) (by linarith [Real.pi_pos])
    have : Real.sin y = -Real.sin (y - Real.pi) := by
      rw [← Real.sin_add_pi (y - Real.pi), sub_add_cancel]
    linarith [hfc ▸ hsin c ⟨hc.1, hc.2.trans ht.2⟩]

private lemma angleLift_sub_eq_arg_sub_of_slitPlane {φ : ℝ → ℝ} {u : ℝ → ℂ} {v₀ : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hv₀ : ‖v₀‖ = 1) (hφ_cont : ContinuousOn φ (Icc a b))
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_exp : ∀ s ∈ Icc a b, Complex.exp (Complex.I * (φ s : ℂ)) = u s)
    (hslit : ∀ s ∈ Icc a b,
      0 < (starRingEnd ℂ v₀ * u s).re ∨ (starRingEnd ℂ v₀ * u s).im ≠ 0) :
    φ b - φ a = Complex.arg (starRingEnd ℂ v₀ * u b) - Complex.arg (starRingEnd ℂ v₀ * u a) := by
  have heq := eq_of_continuousOn_exp_I_mul_eq_one
    (f := fun s ↦ φ s - Complex.arg v₀ - Complex.arg (starRingEnd ℂ v₀ * u s)) hab
    ((hφ_cont.sub continuousOn_const).sub fun s hs ↦ ContinuousAt.comp_continuousWithinAt
      (g := Complex.arg) (f := fun t ↦ starRingEnd ℂ v₀ * u t)
      (Complex.continuousAt_arg (hslit s hs)) ((continuousOn_const.mul hu_cont) s hs))
    fun s hs ↦ exp_I_mul_sub_arg_sub_arg hv₀ (hu_exp s hs)
  linarith

/-- If a continuous angle lift `φ` of `u` stays in the upper half-plane relative to a unit vector
`u₀`, its increment on `[a, b]` equals the `arccos` difference of `Re (conj u₀ * u)`. -/
theorem angleLift_sub_eq_arccos_sub_of_im_nonneg {φ : ℝ → ℝ} {u : ℝ → ℂ} {u₀ : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hu₀ : ‖u₀‖ = 1) (hφ_cont : ContinuousOn φ (Icc a b))
    (hu_exp : ∀ s ∈ Icc a b, Complex.exp (Complex.I * (φ s : ℂ)) = u s)
    (him : ∀ s ∈ Icc a b, 0 ≤ (starRingEnd ℂ u₀ * u s).im) :
    φ b - φ a =
      Real.arccos (starRingEnd ℂ u₀ * u b).re - Real.arccos (starRingEnd ℂ u₀ * u a).re := by
  set ψ₀ := Complex.arg u₀; set α₀ := Complex.arg (starRingEnd ℂ u₀ * u a)
  obtain ⟨k, hk⟩ := exists_int_mul_two_pi_of_exp_I_mul_eq_one
    (exp_I_mul_sub_arg_sub_arg hu₀ (hu_exp a (left_mem_Icc.mpr hab)))
  let f : ℝ → ℝ := fun s ↦ φ s - ψ₀ - (k : ℝ) * (2 * Real.pi)
  have hf_exp : ∀ s ∈ Icc a b, Complex.exp (Complex.I * (f s : ℂ)) = starRingEnd ℂ u₀ * u s :=
    fun s hs ↦ by
      dsimp only [f]
      rw [show ((φ s - ψ₀ - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        ((φ s - ψ₀ : ℝ) : ℂ) - ((k : ℝ) * (2 * Real.pi) : ℝ) by push_cast; ring,
        mul_sub, Complex.exp_sub, exp_I_mul_sub_arg hu₀ (hu_exp s hs),
        Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩, div_one]
  have hf_mem := mem_Icc_zero_pi_of_sin_nonneg (f := f)
    ((hφ_cont.sub continuousOn_const).sub continuousOn_const)
    (by dsimp only [f]; rw [show φ a - ψ₀ - (k : ℝ) * (2 * Real.pi) = α₀ by linarith]
        exact ⟨Complex.arg_nonneg_iff.mpr (him a (left_mem_Icc.mpr hab)), Complex.arg_le_pi _⟩)
    fun s hs ↦ by rw [← Complex.exp_ofReal_mul_I_im, mul_comm, hf_exp s hs]; exact him s hs
  have harc : ∀ s ∈ Icc a b, f s = Real.arccos (starRingEnd ℂ u₀ * u s).re := fun s hs ↦ by
    rw [← Real.arccos_cos (hf_mem s hs).1 (hf_mem s hs).2, ← Complex.exp_ofReal_mul_I_re,
      mul_comm, hf_exp s hs]
  rw [← harc a (left_mem_Icc.mpr hab), ← harc b (right_mem_Icc.mpr hab)]; dsimp only [f]; ring

/-- Lower half-plane counterpart of `angleLift_sub_eq_arccos_sub_of_im_nonneg`. -/
theorem angleLift_sub_eq_neg_arccos_sub_of_im_nonpos {φ : ℝ → ℝ} {u : ℝ → ℂ} {u₀ : ℂ}
    {a b : ℝ} (hab : a ≤ b) (hu₀ : ‖u₀‖ = 1) (hφ_cont : ContinuousOn φ (Icc a b))
    (hu_exp : ∀ s ∈ Icc a b, Complex.exp (Complex.I * (φ s : ℂ)) = u s)
    (him : ∀ s ∈ Icc a b, (starRingEnd ℂ u₀ * u s).im ≤ 0) :
    φ b - φ a =
      -(Real.arccos (starRingEnd ℂ u₀ * u b).re - Real.arccos (starRingEnd ℂ u₀ * u a).re) := by
  have h := angleLift_sub_eq_arccos_sub_of_im_nonneg (φ := fun s ↦ -φ s)
    (u := fun s ↦ starRingEnd ℂ (u s)) (u₀ := starRingEnd ℂ u₀) hab (by simpa using hu₀) hφ_cont.neg
    (fun s hs ↦ by rw [← hu_exp s hs, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]; congr 1; push_cast; ring)
    (fun s hs ↦ by rw [← map_mul, Complex.conj_im]; linarith [him s hs])
  simp only [← map_mul, Complex.conj_re] at h; linarith

end IntervalLifts

/-! ### Section 3: Local Secant-Angle Convergence Along Arcs and Corners -/

section LocalSecants

/-- Right-hand secant unit directions converge to the unit tangent direction at a regular point. -/
theorem tendsto_complexUnitDir_sub_right {γ : ℝ → ℂ} {t : ℝ}
    (hd : DifferentiableAt ℝ γ t) (hne : deriv γ t ≠ 0) :
    Tendsto (fun ε : ℝ ↦ complexUnitDir (γ (t + ε) - γ t))
      (𝓝[>] 0) (𝓝 (complexUnitDir (deriv γ t))) := by
  refine (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    continuousAt_id).tendsto.comp (by
      simpa [slope_def_field, smul_eq_mul, Complex.real_smul, div_eq_inv_mul] using
        hd.hasDerivAt.tendsto_slope_zero_right :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • (γ (t + ε) - γ t)) (𝓝[>] 0) (𝓝 (deriv γ t)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact complexUnitDir_smul_of_pos (inv_pos.mpr hε) (γ (t + ε) - γ t)

/-- Left-hand secant unit directions converge to the unit tangent direction at a regular point. -/
theorem tendsto_complexUnitDir_sub_left {γ : ℝ → ℂ} {t : ℝ}
    (hd : DifferentiableAt ℝ γ t) (hne : deriv γ t ≠ 0) :
    Tendsto (fun ε : ℝ ↦ complexUnitDir (γ t - γ (t - ε)))
      (𝓝[>] 0) (𝓝 (complexUnitDir (deriv γ t))) := by
  have hhd : HasDerivAt (fun s : ℝ ↦ -γ (-s)) (deriv γ t) (-t) := by
    simpa [Function.comp_def, Pi.neg_def, neg_neg] using
      ((show DifferentiableAt ℝ γ (- -t) by simpa using hd).hasDerivAt.scomp
        (-t) (hasDerivAt_neg (-t))).neg
  have h := tendsto_complexUnitDir_sub_right hhd.differentiableAt (by rwa [hhd.deriv])
  rw [hhd.deriv] at h; exact h.congr fun ε ↦ by congr 1; ring_nf

/-- Continuity of `TauCeti.angleDeriv (deriv γ)` along a regular `C²` arc on `[a, b]`. -/
theorem continuousOn_angleDeriv_of_contDiff {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ Icc a b, deriv γ t ≠ 0) :
    ContinuousOn (TauCeti.angleDeriv (deriv γ)) (Icc a b) := by
  have hd_c := (hγ.of_le (by norm_num)).continuous_deriv le_rfl
  have hdd_c := (contDiff_succ_iff_deriv.mp hγ).2.2.continuous_deriv le_rfl
  rw [show TauCeti.angleDeriv (deriv γ) = fun t ↦
      ((starRingEnd ℂ (deriv γ t)) * deriv (deriv γ) t).im / ‖deriv γ t‖ ^ 2 from
    funext (TauCeti.angleDeriv_apply (deriv γ))]
  exact (Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn hd_c.continuousOn).mul hdd_c.continuousOn)).div
    (hd_c.norm.pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t ht))

/-- Along any regular `C²` arc `γ` on `[a, b]`, the increment of any continuous `ε`-secant angle
lift on `[a, b - ε]` approaches `TauCeti.turningIntegral γ a b` uniformly as `ε → 0⁺`. -/
theorem eventually_arc_secant_angle_bound {γ : ℝ → ℂ} {a b η : ℝ} (hab : a < b)
    (hγ : ContDiff ℝ 2 γ) (hreg : ∀ t ∈ Icc a b, deriv γ t ≠ 0) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < b - a ∧ (∀ t ∈ Icc a (b - ε), γ (t + ε) - γ t ≠ 0) ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc a (b - ε)) →
        (∀ t ∈ Icc a (b - ε),
          Complex.exp (Complex.I * (φ t : ℂ)) = complexUnitDir (γ (t + ε) - γ t)) →
        |(φ (b - ε) - φ a) - TauCeti.turningIntegral γ a b| < η := by
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ1 : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hd_cont := hγ1.continuous_deriv le_rfl
  obtain ⟨t_m, ht_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩
    hd_cont.norm.continuousOn
  set m := ‖deriv γ t_m‖; have hm_pos : 0 < m := norm_pos_iff.mpr (hreg t_m ht_m)
  have hang_cont := continuousOn_angleDeriv_of_contDiff hγ hreg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hang_cont
  set K := max C 1; have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  obtain ⟨r₀, hr₀, harg_r₀⟩ := Metric.continuousAt_iff.mp
    (Complex.continuousAt_arg (Or.inl (by simp : (0 : ℝ) < (1 : ℂ).re))) (η / 3) (by linarith)
  set r := min r₀ 1; have hr_pos : 0 < r := lt_min hr₀ one_pos; set ρ := m * r / 4
  obtain ⟨δ_d, hδ_d, hδ_d_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hd_cont.continuousOn (s := Icc a b)))
    ρ (by positivity)
  filter_upwards [self_mem_nhdsWithin, ev_lt (sub_pos.mpr hab), ev_lt hδ_d,
    ev_lt (show 0 < η / (3 * K) by positivity)] with ε (hε_pos : 0 < ε) hε_ba hε_d hε_K
  have hq_approx : ∀ t ∈ Icc a (b - ε), ‖ε⁻¹ • (γ (t + ε) - γ t) - deriv γ t‖ ≤ ρ := fun t ht ↦ by
    have hle := norm_sub_deriv_mul_le hγ1 (by linarith : t ≤ t + ε) (z := t) (ρ := ρ) fun s hs ↦ by
      rw [← dist_eq_norm]; exact (hδ_d_uc s ⟨ht.1.trans hs.1.le, hs.2.trans (by linarith [ht.2])⟩ t
        ⟨ht.1, by linarith [ht.2]⟩
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2])).le
    rw [add_sub_cancel_left] at hle
    rw [show ε⁻¹ • (γ (t + ε) - γ t) - deriv γ t = ε⁻¹ • ((γ (t + ε) - γ t) - ε • deriv γ t) by
        symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε_pos.le)).trans_eq
      (by field_simp [hε_pos.ne'])
  have hne_sec : ∀ t ∈ Icc a (b - ε), γ (t + ε) - γ t ≠ 0 := fun t ht h0 ↦ by
    have h1 := hq_approx t ht; rw [h0, smul_zero, zero_sub, norm_neg] at h1
    have hmt : m ≤ ‖deriv γ t‖ := hmin ⟨ht.1, by linarith [ht.2]⟩
    have hr1 : r ≤ 1 := min_le_right _ _; dsimp only [ρ] at h1; nlinarith
  refine ⟨hε_ba, hne_sec, fun φ hφ_cont hφ_exp ↦ ?_⟩
  let u : ℝ → ℂ := fun t ↦ complexUnitDir (deriv γ t)
  let v : ℝ → ℂ := fun t ↦ complexUnitDir (γ (t + ε) - γ t)
  let w : ℝ → ℂ := fun t ↦ starRingEnd ℂ (u t) * v t
  have hw_near : ∀ t ∈ Icc a (b - ε), ‖w t - 1‖ < r := fun t ht ↦ by
    have ht_mem : t ∈ Icc a b := ⟨ht.1, by linarith [ht.2]⟩
    have hvu : ‖v t - u t‖ ≤ 2 * ρ / m := by
      rw [show v t = complexUnitDir (ε⁻¹ • (γ (t + ε) - γ t)) from
        (complexUnitDir_smul_of_pos (inv_pos.mpr hε_pos) _).symm]
      exact (norm_complexUnitDir_sub_le (smul_ne_zero (inv_ne_zero hε_pos.ne') (hne_sec t ht))
        (hreg t ht_mem)).trans (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hq_approx t ht) zero_le_two) hm_pos (hmin ht_mem))
    rw [show w t - 1 = starRingEnd ℂ (u t) * (v t - u t) by
      dsimp only [w]; rw [mul_sub, complexUnitDir_mul_conj_self (hreg t ht_mem)],
      norm_mul, RCLike.norm_conj, norm_complexUnitDir (hreg t ht_mem), one_mul]
    have : 2 * ρ / m = r / 2 := by dsimp only [ρ]; field_simp [hm_pos.ne']; ring
    linarith
  have hw_cont : ContinuousOn w (Icc a (b - ε)) :=
    (Complex.continuous_conj.comp_continuousOn (continuousOn_complexUnitDir
      (hd_cont.continuousOn (s := Icc a (b - ε))) fun t ht ↦ hreg t ⟨ht.1, by linarith [ht.2]⟩)).mul
      (continuousOn_complexUnitDir ((hγ1.continuous.comp (continuous_id.add continuous_const)).sub
        hγ1.continuous).continuousOn hne_sec)
  have hint_lift := TauCeti.integral_angleDeriv_eq_sub_of_exp_lift (w := deriv γ)
    (θ := fun t ↦ φ t - Complex.arg (w t)) (a := a) (b := b - ε) (by linarith)
    (fun t _ ↦ hdγ1.differentiable one_ne_zero t) (hdγ1.continuous_deriv le_rfl).continuousOn
    (fun t ht ↦ hreg t ⟨ht.1, by linarith [ht.2]⟩) (hφ_cont.sub fun t ht ↦ by
      have h1 := Complex.abs_re_le_norm (w t - 1); rw [Complex.sub_re, Complex.one_re] at h1
      exact (Complex.continuousAt_arg (Or.inl (by
        linarith [(abs_lt.mp ((h1.trans_lt (hw_near t ht)).trans_le (min_le_right _ _))).1])))
        |>.comp_continuousWithinAt (hw_cont t ht)) fun t ht ↦ by
      have hw_unit : ‖w t‖ = 1 := by
        dsimp only [w]; rw [norm_mul, RCLike.norm_conj,
          norm_complexUnitDir (hreg t ⟨ht.1, by linarith [ht.2]⟩),
          norm_complexUnitDir (hne_sec t ht), mul_one]
      push_cast; rw [mul_sub, Complex.exp_sub, hφ_exp t ht, exp_I_mul_arg_of_norm_eq_one hw_unit,
        div_eq_mul_inv, inv_eq_conj_of_norm_eq_one hw_unit]
      change u t = v t * starRingEnd ℂ (starRingEnd ℂ (u t) * v t)
      rw [map_mul, Complex.conj_conj, mul_comm (u t), ← mul_assoc, mul_comm (v t),
        complexUnitDir_mul_conj_self (hne_sec t ht), one_mul]
  have htail : |∫ t in (b - ε)..b, TauCeti.angleDeriv (deriv γ) t| < η / 3 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := K) (a := b - ε) (b := b)
      (f := TauCeti.angleDeriv (deriv γ)) fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht
        exact (hC t ⟨by linarith [ht.1], ht.2⟩).trans (le_max_left C 1)
    rw [Real.norm_eq_abs, show b - (b - ε) = ε by ring, abs_of_pos hε_pos] at hle
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * K)] at hε_K; linarith
  have harg_pt : ∀ t ∈ Icc a (b - ε), |Complex.arg (w t)| < η / 3 := fun t ht ↦ by
    simpa [Real.dist_eq, Complex.arg_one] using
      harg_r₀ (by rw [dist_eq_norm]; exact (hw_near t ht).trans_le (min_le_left _ _))
  rw [TauCeti.turningIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals
    ((hang_cont.mono (Icc_subset_Icc le_rfl (by linarith : b - ε ≤ b))).intervalIntegrable_of_Icc
      (by linarith))
    ((hang_cont.mono (Icc_subset_Icc (by linarith : a ≤ b - ε) le_rfl)).intervalIntegrable_of_Icc
      (by linarith)), hint_lift, abs_lt]
  have harg_b := abs_lt.mp (harg_pt (b - ε) (right_mem_Icc.mpr (by linarith)))
  have harg_a := abs_lt.mp (harg_pt a (left_mem_Icc.mpr (by linarith)))
  rw [abs_lt] at htail; constructor <;> linarith

private lemma bisector_re_eq {u₁ u₂ : ℂ} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) :
    (starRingEnd ℂ (u₁ + u₂) * u₁).re = ‖u₁ + u₂‖ ^ 2 / 2 ∧
    (starRingEnd ℂ (u₁ + u₂) * u₂).re = ‖u₁ + u₂‖ ^ 2 / 2 := by
  have hsq : ‖u₁ + u₂‖ ^ 2 = 2 + 2 * (starRingEnd ℂ u₁ * u₂).re := by
    have hn : ∀ u : ℂ, ‖u‖ = 1 → u.re ^ 2 + u.im ^ 2 = 1 := fun u hu ↦ by
      have := congrArg (· ^ 2) hu; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]
    nlinarith [hn u₁ h1, hn u₂ h2]
  have hself : ∀ u : ℂ, ‖u‖ = 1 → (starRingEnd ℂ u * u).re = 1 := fun u hu ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have : (starRingEnd ℂ u₂ * u₁).re = (starRingEnd ℂ u₁ * u₂).re := by
    simp [Complex.mul_re]; ring
  constructor <;> (rw [map_add, add_mul, Complex.add_re, hsq]; linarith [hself u₁ h1, hself u₂ h2])

private lemma arg_bisector_sub {u₁ u₂ : ℂ} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (hne : u₂ ≠ -u₁) :
    Complex.arg (starRingEnd ℂ (complexUnitDir (u₁ + u₂)) * u₂) -
      Complex.arg (starRingEnd ℂ (complexUnitDir (u₁ + u₂)) * u₁) =
      Complex.arg (starRingEnd ℂ u₁ * u₂) := by
  have hsum_ne : u₁ + u₂ ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_right h)
  set v₀ := complexUnitDir (u₁ + u₂); have hv₀ := norm_complexUnitDir hsum_ne
  have hre_s := bisector_re_eq h1 h2
  have hc_pos : 0 < ‖u₁ + u₂‖⁻¹ * (‖u₁ + u₂‖ ^ 2 / 2) := by positivity
  have hα1 := Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (by rw [conj_complexUnitDir_mul_re, hre_s.1]; exact hc_pos))
  have hα2 := Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (by rw [conj_complexUnitDir_mul_re, hre_s.2]; exact hc_pos))
  have hexp_eq : Complex.exp (Complex.I * ((Complex.arg (starRingEnd ℂ v₀ * u₂) -
      Complex.arg (starRingEnd ℂ v₀ * u₁) : ℝ) : ℂ)) = starRingEnd ℂ u₁ * u₂ := by
    have hu1 : ‖starRingEnd ℂ v₀ * u₁‖ = 1 := by rw [norm_mul, RCLike.norm_conj, hv₀, h1, mul_one]
    have hu2 : ‖starRingEnd ℂ v₀ * u₂‖ = 1 := by rw [norm_mul, RCLike.norm_conj, hv₀, h2, mul_one]
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, exp_I_mul_arg_of_norm_eq_one hu2,
      exp_I_mul_arg_of_norm_eq_one hu1, div_eq_mul_inv, mul_inv, inv_eq_conj_of_norm_eq_one h1,
      inv_eq_conj_of_norm_eq_one (by simpa using hv₀), Complex.conj_conj,
      show starRingEnd ℂ v₀ * u₂ * (v₀ * starRingEnd ℂ u₁) =
        (starRingEnd ℂ v₀ * v₀) * (starRingEnd ℂ u₁ * u₂) by ring,
      complexUnitDir_mul_conj_self hsum_ne, one_mul]
  rw [← hexp_eq, mul_comm Complex.I, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
    ⟨by linarith [(abs_lt.mp hα1).2, (abs_lt.mp hα2).1],
     by linarith [(abs_lt.mp hα1).1, (abs_lt.mp hα2).2]⟩]

private lemma continuousOn_cornerSecant {γ₁ γ₂ : ℝ → ℂ} {a b ε : ℝ} (hγ₁ : ContDiff ℝ 1 γ₁)
    (hγ₂ : ContDiff ℝ 1 γ₂) (hne : ∀ s ∈ Icc 0 ε, γ₂ (b + s) - γ₁ (a - (ε - s)) ≠ 0) :
    ContinuousOn (fun s ↦ complexUnitDir (γ₂ (b + s) - γ₁ (a - (ε - s)))) (Icc 0 ε) :=
  continuousOn_complexUnitDir ((hγ₂.continuous.comp (continuous_const.add continuous_id)).sub
    (hγ₁.continuous.comp (continuous_const.sub (continuous_const.sub continuous_id)))).continuousOn
    hne

/-- At any non-cusp corner joining regular `C¹` arcs `γ₁` (ending at `a`) and `γ₂` (starting at
`b`), the secant angle lift across `[0, ε]` approaches the principal turning angle in `(-π, π)`.
-/
theorem eventually_noncusp_corner_angle_bound {γ₁ γ₂ : ℝ → ℂ} {a b η : ℝ}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ a = γ₂ b)
    (hv₁ : deriv γ₁ a ≠ 0) (hv₂ : deriv γ₂ b ≠ 0)
    (hnc : complexUnitDir (deriv γ₂ b) ≠ -complexUnitDir (deriv γ₁ a)) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ s ∈ Icc 0 ε, γ₂ (b + s) - γ₁ (a - (ε - s)) ≠ 0) ∧
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 ε) →
        (∀ s ∈ Icc 0 ε, Complex.exp (Complex.I * (φ s : ℂ)) =
          complexUnitDir (γ₂ (b + s) - γ₁ (a - (ε - s)))) →
        |(φ ε - φ 0) - Complex.arg (starRingEnd ℂ (complexUnitDir (deriv γ₁ a)) *
          complexUnitDir (deriv γ₂ b))| < η := by
  set u₁ := complexUnitDir (deriv γ₁ a); set u₂ := complexUnitDir (deriv γ₂ b)
  have hu₁ : ‖u₁‖ = 1 := norm_complexUnitDir hv₁; have hu₂ : ‖u₂‖ = 1 := norm_complexUnitDir hv₂
  have hsum_ne : u₁ + u₂ ≠ 0 := fun h ↦ hnc (eq_neg_of_add_eq_zero_right h)
  set v₀ := complexUnitDir (u₁ + u₂); have hv₀ : ‖v₀‖ = 1 := norm_complexUnitDir hsum_ne
  set c := ‖u₁ + u₂‖ / 2; have hc_pos : 0 < c := by positivity
  have hre_u : (starRingEnd ℂ v₀ * u₁).re = c ∧ (starRingEnd ℂ v₀ * u₂).re = c := by
    have hre_s := bisector_re_eq hu₁ hu₂; have hnn := norm_ne_zero_iff.mpr hsum_ne
    exact ⟨by rw [conj_complexUnitDir_mul_re, hre_s.1]; dsimp only [c]; field_simp [hnn],
      by rw [conj_complexUnitDir_mul_re, hre_s.2]; dsimp only [c]; field_simp [hnn]⟩
  set m := min ‖deriv γ₁ a‖ ‖deriv γ₂ b‖
  have hm_pos : 0 < m := lt_min (norm_pos_iff.mpr hv₁) (norm_pos_iff.mpr hv₂); set ρ := m * c / 2
  obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.continuousAt_iff.mp (hγ₁.continuous_deriv le_rfl).continuousAt
    ρ (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_b⟩ := Metric.continuousAt_iff.mp (hγ₂.continuous_deriv le_rfl).continuousAt
    ρ (by positivity)
  have hlim1 := ((Complex.continuousAt_arg (Or.inl (by linarith [hre_u.1]))).comp
    (continuous_const_mul (starRingEnd ℂ v₀)).continuousAt).tendsto.comp
    (tendsto_complexUnitDir_sub_left (hγ₁.differentiable one_ne_zero a) hv₁)
  have hlim2 := ((Complex.continuousAt_arg (Or.inl (by linarith [hre_u.2]))).comp
    (continuous_const_mul (starRingEnd ℂ v₀)).continuousAt).tendsto.comp
    (tendsto_complexUnitDir_sub_right (hγ₂.differentiable one_ne_zero b) hv₂)
  filter_upwards [self_mem_nhdsWithin, ev_lt hδ₁, ev_lt hδ₂,
    hlim1.eventually (Metric.ball_mem_nhds _ (half_pos hη)),
    hlim2.eventually (Metric.ball_mem_nhds _ (half_pos hη))]
    with ε (hε_pos : 0 < ε) hε1 hε2 h1_ball h2_ball
  have hpos_re : ∀ s ∈ Icc 0 ε,
      0 < (starRingEnd ℂ v₀ * (γ₂ (b + s) - γ₁ (a - (ε - s)))).re := fun s hs ↦ by
    have he2 : ‖(γ₂ (b + s) - γ₂ b) - s • deriv γ₂ b‖ ≤ ρ * s := by
      simpa [add_sub_cancel_left] using norm_sub_deriv_mul_le hγ₂ (by linarith [hs.1] : b ≤ b + s)
        (z := b) (ρ := ρ) fun τ hτ ↦ by rw [← dist_eq_norm]; exact (hδ₂_b (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]; linarith [hτ.2, hs.2])).le
    have he1 : ‖(γ₁ a - γ₁ (a - (ε - s))) - (ε - s) • deriv γ₁ a‖ ≤ ρ * (ε - s) := by
      simpa [sub_sub_cancel] using norm_sub_deriv_mul_le hγ₁
        (by linarith [hs.2] : a - (ε - s) ≤ a) (z := a) (ρ := ρ) fun τ hτ ↦ by
          rw [← dist_eq_norm]; exact (hδ₁_b (by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]; linarith [hτ.1, hs.1])).le
    set lin := s • deriv γ₂ b + (ε - s) • deriv γ₁ a
    set err := (γ₂ (b + s) - γ₁ (a - (ε - s))) - lin
    have herr_re : |(starRingEnd ℂ v₀ * err).re| ≤ ρ * ε := (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, RCLike.norm_conj, hv₀, one_mul, show err = ((γ₂ (b + s) - γ₂ b) -
        s • deriv γ₂ b) + ((γ₁ a - γ₁ (a - (ε - s))) - (ε - s) • deriv γ₁ a) by
          dsimp only [err, lin]; rw [hjoin]; abel]
      exact (norm_add_le _ _).trans (by linarith [he1, he2])
    have hlin_re : m * c * ε ≤ (starRingEnd ℂ v₀ * lin).re := by
      have hdv : ∀ z : ℂ, z ≠ 0 → z = ‖z‖ • complexUnitDir z := fun z hz ↦ by
        rw [complexUnitDir_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
      dsimp only [lin]; rw [hdv (deriv γ₁ a) hv₁, hdv (deriv γ₂ b) hv₂, mul_add, smul_smul,
        smul_smul, Complex.add_re, mul_smul_re, mul_smul_re, hre_u.1, hre_u.2]
      have := mul_le_mul_of_nonneg_right (min_le_right ‖deriv γ₁ a‖ ‖deriv γ₂ b‖) hs.1
      have := mul_le_mul_of_nonneg_right (min_le_left ‖deriv γ₁ a‖ ‖deriv γ₂ b‖)
        (sub_nonneg.mpr hs.2)
      nlinarith [hc_pos.le]
    rw [show starRingEnd ℂ v₀ * (γ₂ (b + s) - γ₁ (a - (ε - s))) =
        starRingEnd ℂ v₀ * lin + starRingEnd ℂ v₀ * err by dsimp only [err]; ring, Complex.add_re]
    dsimp only [ρ] at herr_re; linarith [(abs_le.mp herr_re).1, show 0 < m * c * ε by positivity]
  have hne : ∀ s ∈ Icc 0 ε, γ₂ (b + s) - γ₁ (a - (ε - s)) ≠ 0 := fun s hs h0 ↦ by
    have h := hpos_re s hs; rw [h0, mul_zero, Complex.zero_re] at h; exact lt_irrefl 0 h
  refine ⟨hne, fun φ hφ_cont hφ_exp ↦ ?_⟩
  rw [angleLift_sub_eq_arg_sub_of_slitPlane hε_pos.le hv₀ hφ_cont
      (continuousOn_cornerSecant hγ₁ hγ₂ hne) hφ_exp fun s hs ↦ Or.inl (by
        change 0 < (starRingEnd ℂ v₀ * ((‖_‖⁻¹ : ℝ) • _)).re; rw [mul_smul_re]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hne s hs))) (hpos_re s hs)),
    show γ₂ (b + 0) - γ₁ (a - (ε - 0)) = γ₁ a - γ₁ (a - ε) by rw [add_zero, sub_zero, hjoin],
    show γ₂ (b + ε) - γ₁ (a - (ε - ε)) = γ₂ (b + ε) - γ₂ b by rw [sub_self, sub_zero, hjoin],
    ← arg_bisector_sub hu₁ hu₂ hnc]
  dsimp only [Function.comp_def] at h1_ball h2_ball
  rw [Real.dist_eq, abs_lt] at h1_ball h2_ball; rw [abs_lt]; constructor <;> linarith

/-- At a cusp corner (`outTangent = -inTangent`) whose local orthogonal secants point strictly into
the `θ ∈ {π, -π}` half-plane (holding for both keratoid and rhamphoid cusps), the secant angle lift
across `[0, ε]` approaches `θ`. -/
theorem eventually_cusp_corner_angle_bound {γ₁ γ₂ : ℝ → ℂ} {a b θ δ η : ℝ}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ a = γ₂ b)
    (hv₁ : deriv γ₁ a ≠ 0) (hv₂ : deriv γ₂ b ≠ 0)
    (hcusp_tan : complexUnitDir (deriv γ₂ b) = -complexUnitDir (deriv γ₁ a))
    (hθ : θ = Real.pi ∨ θ = -Real.pi) (hδ : 0 < δ)
    (hside : ∀ s ∈ Ico (a - δ) a, ∀ t ∈ Ioc b (b + δ),
      (starRingEnd ℂ (complexUnitDir (deriv γ₁ a)) * (γ₂ t - γ₁ s)).re = 0 →
      0 < θ * (starRingEnd ℂ (complexUnitDir (deriv γ₁ a)) * (γ₂ t - γ₁ s)).im) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ s ∈ Icc 0 ε, γ₂ (b + s) - γ₁ (a - (ε - s)) ≠ 0) →
      ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 ε) →
        (∀ s ∈ Icc 0 ε, Complex.exp (Complex.I * (φ s : ℂ)) =
          complexUnitDir (γ₂ (b + s) - γ₁ (a - (ε - s)))) →
        |(φ ε - φ 0) - θ| < η := by
  set u₁ := complexUnitDir (deriv γ₁ a); have hu₁ : ‖u₁‖ = 1 := norm_complexUnitDir hv₁
  have hcm1 : starRingEnd ℂ u₁ * u₁ = 1 := complexUnitDir_mul_conj_self hv₁
  set rot : ℂ := if θ = Real.pi then Complex.I else -Complex.I
  set v₀ : ℂ := rot * u₁
  have hrot_norm : ‖rot‖ = 1 := by
    rcases hθ with rfl | rfl
    · simp [rot]
    · simp [rot, show -Real.pi ≠ Real.pi by linarith [Real.pi_pos]]
  have hv₀ : ‖v₀‖ = 1 := by rw [norm_mul, hrot_norm, hu₁, mul_one]
  have hconj_v₀ : ∀ z : ℂ, starRingEnd ℂ v₀ * z = starRingEnd ℂ rot * (starRingEnd ℂ u₁ * z) :=
    fun z ↦ by dsimp only [v₀]; rw [map_mul, mul_assoc]
  have hv₀_u1 : starRingEnd ℂ v₀ * u₁ = starRingEnd ℂ rot := by rw [hconj_v₀, hcm1, mul_one]
  have hv₀_u2 : starRingEnd ℂ v₀ * (-u₁) = -starRingEnd ℂ rot := by
    rw [mul_neg, hv₀_u1]
  have hrot_im : (starRingEnd ℂ rot).im ≠ 0 := by
    rcases hθ with rfl | rfl
    · simp [rot]
    · simp [rot, show -Real.pi ≠ Real.pi by linarith [Real.pi_pos]]
  have harg_diff : Complex.arg (-starRingEnd ℂ rot) - Complex.arg (starRingEnd ℂ rot) = θ := by
    rcases hθ with rfl | rfl
    · simp only [rot, ↓reduceIte, Complex.conj_I, neg_neg, Complex.arg_I, Complex.arg_neg_I]; ring
    · simp only [rot, show -Real.pi ≠ Real.pi by linarith [Real.pi_pos], ↓reduceIte, map_neg,
        Complex.conj_I, neg_neg, Complex.arg_I, Complex.arg_neg_I]; ring
  have hlim0 : Tendsto (fun ε : ℝ ↦ starRingEnd ℂ v₀ * complexUnitDir (γ₁ a - γ₁ (a - ε)))
      (𝓝[>] 0) (𝓝 (starRingEnd ℂ rot)) := by
    simpa only [Function.comp_def, show complexUnitDir (deriv γ₁ a) = u₁ from rfl, hv₀_u1] using
      ((continuous_const_mul (starRingEnd ℂ v₀)).continuousAt.tendsto).comp
        (tendsto_complexUnitDir_sub_left (hγ₁.differentiable one_ne_zero a) hv₁)
  have hlimε : Tendsto (fun ε : ℝ ↦ starRingEnd ℂ v₀ * complexUnitDir (γ₂ (b + ε) - γ₂ b))
      (𝓝[>] 0) (𝓝 (-starRingEnd ℂ rot)) := by
    simpa only [Function.comp_def, hcusp_tan, show complexUnitDir (deriv γ₁ a) = u₁ from rfl,
      hv₀_u2] using
      ((continuous_const_mul (starRingEnd ℂ v₀)).continuousAt.tendsto).comp
        (tendsto_complexUnitDir_sub_right (hγ₂.differentiable one_ne_zero b) hv₂)
  have harg0 : Tendsto (fun ε : ℝ ↦ Complex.arg (starRingEnd ℂ v₀ *
      complexUnitDir (γ₁ a - γ₁ (a - ε)))) (𝓝[>] 0) (𝓝 (Complex.arg (starRingEnd ℂ rot))) :=
    (Complex.continuousAt_arg (Or.inr hrot_im)).tendsto.comp hlim0
  have hargε : Tendsto (fun ε : ℝ ↦ Complex.arg (starRingEnd ℂ v₀ *
      complexUnitDir (γ₂ (b + ε) - γ₂ b))) (𝓝[>] 0) (𝓝 (Complex.arg (-starRingEnd ℂ rot))) :=
    (Complex.continuousAt_arg (Or.inr (by simpa using hrot_im))).tendsto.comp hlimε
  have him0 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (starRingEnd ℂ v₀ * complexUnitDir (γ₁ a - γ₁ (a - ε))).im ≠ 0 :=
    (Complex.continuous_im.continuousAt.tendsto.comp hlim0).eventually
      (isOpen_ne.mem_nhds hrot_im)
  have himε : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (starRingEnd ℂ v₀ * complexUnitDir (γ₂ (b + ε) - γ₂ b)).im ≠ 0 :=
    (Complex.continuous_im.continuousAt.tendsto.comp hlimε).eventually
      (isOpen_ne.mem_nhds (by simpa using hrot_im))
  filter_upwards [self_mem_nhdsWithin, ev_lt hδ, him0, himε,
    harg0.eventually (Metric.ball_mem_nhds _ (half_pos hη)),
    hargε.eventually (Metric.ball_mem_nhds _ (half_pos hη))]
    with ε (hε_pos : 0 < ε) hε_δ h0_im hε_im h0_ball hε_ball hne φ hφ_cont hφ_exp
  let w : ℝ → ℂ := fun s ↦ complexUnitDir (γ₂ (b + s) - γ₁ (a - (ε - s)))
  have hw0 : w 0 = complexUnitDir (γ₁ a - γ₁ (a - ε)) := by dsimp only [w]; simp [hjoin]
  have hwε : w ε = complexUnitDir (γ₂ (b + ε) - γ₂ b) := by dsimp only [w]; simp [hjoin]
  have hslit : ∀ s ∈ Icc 0 ε,
      0 < (starRingEnd ℂ v₀ * w s).re ∨ (starRingEnd ℂ v₀ * w s).im ≠ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact Or.inr (by rw [hw0]; exact h0_im)
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact Or.inr (by rw [hwε]; exact hε_im)
      · set z := γ₂ (b + s) - γ₁ (a - (ε - s))
        set q := starRingEnd ℂ u₁ * z
        have hr_pos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hne s hs))
        have hws : starRingEnd ℂ v₀ * w s = ‖z‖⁻¹ • (starRingEnd ℂ rot * q) := by
          dsimp only [w]; rw [complexUnitDir_def, mul_smul_comm, hconj_v₀]
        have hs_mem : a - (ε - s) ∈ Ico (a - δ) a := ⟨by linarith, by linarith⟩
        have ht_mem : b + s ∈ Ioc b (b + δ) := ⟨by linarith, by linarith⟩
        by_cases hq_re : q.re = 0
        · left
          have hpos := hside (a - (ε - s)) hs_mem (b + s) ht_mem hq_re
          rw [hws, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rcases hθ with rfl | rfl
          · have hq_im : 0 < q.im := pos_of_mul_pos_right hpos Real.pi_pos.le
            have : (starRingEnd ℂ rot * q).re = q.im := by simp [rot]
            rw [this]; exact mul_pos hr_pos hq_im
          · have hq_im : q.im < 0 := by nlinarith [Real.pi_pos]
            have : (starRingEnd ℂ rot * q).re = -q.im := by
              simp [rot, show -Real.pi ≠ Real.pi by linarith [Real.pi_pos]]
            rw [this]; exact mul_pos hr_pos (neg_pos.mpr hq_im)
        · right
          rw [hws, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          rcases hθ with rfl | rfl
          · have : (starRingEnd ℂ rot * q).im = -q.re := by simp [rot]
            rw [this]; exact mul_ne_zero hr_pos.ne' (neg_ne_zero.mpr hq_re)
          · have : (starRingEnd ℂ rot * q).im = q.re := by
              simp [rot, show -Real.pi ≠ Real.pi by linarith [Real.pi_pos]]
            rw [this]; exact mul_ne_zero hr_pos.ne' hq_re
  rw [angleLift_sub_eq_arg_sub_of_slitPlane (u := w) hε_pos.le hv₀ hφ_cont
      (continuousOn_cornerSecant hγ₁ hγ₂ hne) hφ_exp hslit, hw0, hwε, ← harg_diff]
  rw [Real.dist_eq, abs_lt] at h0_ball hε_ball
  rw [abs_lt]; constructor <;> linarith

end LocalSecants

end EuclideanGeometry
