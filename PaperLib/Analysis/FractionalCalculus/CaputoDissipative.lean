module

public import PaperLib.Analysis.FractionalCalculus.CaputoAutonomous

import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Equivalence
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall

/-!
# Local Asymptotic Stability of Strictly Dissipative Scalar Caputo Systems

Establishes local asymptotic stability for scalar autonomous Caputo fractional differential
systems ${}^C D_{0^+}^q y(t) = f(y(t))$ of order $q \in (0, 1)$ under strict local
dissipativity around an equilibrium $x_e \in \mathbb{R}$, via quadratic Lyapunov energy
estimates, uniform $q$-Hölder trajectory regularity, and Marchaud–Caputo comparison at local
oscillation maxima:

1. **Zero-equilibrium theorem**:
   `ODE.isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_real` proves
   `IsCaputoLocallyAsymptoticallyStable q f 0` whenever `f` is continuous on `(-r, r)`,
   `f 0 = 0`, and `x * f x < 0` on `(-r, r) \ {0}`.
2. **Translated-equilibrium theorem**:
   `ODE.isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_at_real` extends the
   theorem to any equilibrium `xₑ : ℝ` satisfying `(x - xₑ) * f x < 0` on
   `(xₑ - r, xₑ + r) \ {xₑ}`.
3. **Sharpness and cubic witness**: `ODE.isCaputoLyapunovStable_zero`,
   `ODE.not_isCaputoLocallyAsymptoticallyStable_of_zero`, and
   `ODE.isCaputoLocallyAsymptoticallyStable_neg_cube` confirm that strict dissipativity is
   essential (the zero vector field is Lyapunov stable but not locally asymptotically stable) and
   that non-Lipschitz-like polynomial dissipation `x ↦ -(x ^ 3)` at `0` is locally
   asymptotically stable.

## Main declarations

* `ODE.isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_real`: local asymptotic
  stability at `0` for strictly dissipative scalar Caputo systems of order `q ∈ (0, 1)`.
* `ODE.isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_at_real`: local asymptotic
  stability at an arbitrary equilibrium `xₑ : ℝ`.
* `ODE.isCaputoLyapunovStable_zero`, `ODE.not_isCaputoLocallyAsymptoticallyStable_of_zero`:
  Lyapunov stability and failure of asymptotic stability for the zero vector field.
* `ODE.isCaputoLocallyAsymptoticallyStable_neg_cube`: local asymptotic stability at `0` for
  `x ↦ -(x ^ 3)`.

## References

* Gheorghe Ivan, *A general method for stability controllability in the theory of
  fractional-order differential systems*, arXiv:2210.12751 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Set
open scoped Real Topology

section Helpers

private lemma integrableOn_sub_rpow_Ioo {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo a t) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ p) volume a t := by
    simpa [sub_self] using (h0.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp h1

private lemma integral_sub_rpow_Ioo {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    (∫ s in Ioo a t, (t - s) ^ p) = (t - a) ^ (p + 1) / (p + 1) := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) t, sub_self,
      integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_and_integral_sub_rpow_neg_Ioc {q a b t : ℝ}
    (hq0 : 0 < q) (hab : a ≤ b) (hbt : b < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-1 - q)) (Ioc a b) ∧
      q * ∫ s in Ioc a b, (t - s) ^ (-1 - q) = (t - b) ^ (-q) - (t - a) ^ (-q) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-1 - q)) (Icc a b) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (by linarith [hs.2, hbt])
  refine ⟨hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-1 - q)) t]
  have hnot : (0 : ℝ) ∉ uIcc (t - b) (t - a) := by
    rw [uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩)]
  have hne : (-q : ℝ) ≠ 0 := by linarith
  rw [show (-1 - q + 1 : ℝ) = -q by ring]
  field_simp [hq0.ne', hne]
  ring

private lemma caputoGlobalSol_sq_holder {q r : ℝ} {f : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hf_cont : ContinuousOn f (Ioo (-r) r))
    {y : ℝ → ℝ} (hy : IsCaputoGlobalSol q f y) (hy_bd : ∀ t ≥ 0, |y t| < r / 2) :
    ∃ C_u > 0, ∀ s t, 0 ≤ s → s ≤ t → |y t ^ 2 - y s ^ 2| ≤ C_u * (t - s) ^ q := by
  have hsub : Icc (-(r / 2)) (r / 2) ⊆ Ioo (-r) r := fun x hx ↦
    ⟨by linarith [hx.1, hr], by linarith [hx.2, hr]⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.mono hsub)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hf_bd : ∀ t ≥ 0, |f (y t)| ≤ M := fun t ht ↦ by
    have hmem : y t ∈ Icc (-(r / 2)) (r / 2) := mem_Icc.mpr (abs_le.mp (hy_bd t ht).le)
    calc |f (y t)| = ‖f (y t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ M₀ := hM₀ (y t) hmem
      _ ≤ M := le_max_left M₀ 1
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hGq1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  let C_y : ℝ := 2 * M / Real.Gamma (q + 1)
  have hCy_pos : 0 < C_y := by positivity
  refine ⟨r * C_y, mul_pos hr hCy_pos, fun s t hs hst ↦ ?_⟩
  have hy_diff : |y t - y s| ≤ C_y * (t - s) ^ q := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp [sub_self, Real.zero_rpow hq0.ne']
    have ht0 : 0 ≤ t := hs.trans hlt.le
    have hvt := hy.eq_add_riemannLiouvilleIntegral hq0 hq1 ht0
    have hvs := hy.eq_add_riemannLiouvilleIntegral hq0 hq1 hs
    let g : ℝ → ℝ := fun τ ↦ f (y τ)
    have hdiff : y t - y s =
        riemannLiouvilleIntegral q 0 g t - riemannLiouvilleIntegral q 0 g s := by linarith
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      hf_cont.comp (hy.continuousOn.mono Icc_subset_Ici_self)
        fun τ hτ ↦ hsub (mem_Icc.mpr (abs_le.mp (hy_bd τ hτ.1).le))
    have hint_t_rl : IntegrableOn (fun τ ↦ ((t - τ) ^ (q - 1) / Real.Gamma q) * g τ) (Ioo 0 t) := by
      have h := hg_cont.riemannLiouvilleIntegrable hq0
      rw [riemannLiouvilleIntegrable_iff] at h
      exact h.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo
    have hint_s_rl : IntegrableOn (fun τ ↦ ((s - τ) ^ (q - 1) / Real.Gamma q) * g τ) (Ioo 0 s) := by
      have h := (hg_cont.mono (Icc_subset_Icc_right hlt.le)).riemannLiouvilleIntegrable hq0
      rw [riemannLiouvilleIntegrable_iff] at h
      exact h.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo
    have hint_t : IntegrableOn (fun τ ↦ (t - τ) ^ (q - 1) * g τ) (Ioo 0 t) := by
      have h1 : IntegrableOn (fun τ ↦ Real.Gamma q * (((t - τ) ^ (q - 1) / Real.Gamma q) * g τ))
          (Ioo 0 t) := hint_t_rl.const_mul (Real.Gamma q)
      exact h1.congr_fun (fun τ _ ↦ by dsimp only; field_simp [hGq.ne']) measurableSet_Ioo
    have hint_s : IntegrableOn (fun τ ↦ (s - τ) ^ (q - 1) * g τ) (Ioo 0 s) := by
      have h1 : IntegrableOn (fun τ ↦ Real.Gamma q * (((s - τ) ^ (q - 1) / Real.Gamma q) * g τ))
          (Ioo 0 s) := hint_s_rl.const_mul (Real.Gamma q)
      exact h1.congr_fun (fun τ _ ↦ by dsimp only; field_simp [hGq.ne']) measurableSet_Ioo
    have hint_t_Ioc : IntegrableOn (fun τ ↦ (t - τ) ^ (q - 1) * g τ) (Ioc 0 t) :=
      (integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm).mpr hint_t
    have hsplit_g : (∫ τ in Ioo 0 t, (t - τ) ^ (q - 1) * g τ) =
        (∫ τ in Ioo 0 s, (t - τ) ^ (q - 1) * g τ) +
          ∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hs hlt.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_t_Ioc.mono_set (Ioc_subset_Ioc_right hlt.le))
          (hint_t_Ioc.mono_set (Ioc_subset_Ioc_left hs)),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hrl_t_eq : riemannLiouvilleIntegral q 0 g t =
        (Real.Gamma q)⁻¹ * ∫ τ in Ioo 0 t, (t - τ) ^ (q - 1) * g τ := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
      rw [smul_eq_mul]; ring
    have hrl_s_eq : riemannLiouvilleIntegral q 0 g s =
        (Real.Gamma q)⁻¹ * ∫ τ in Ioo 0 s, (s - τ) ^ (q - 1) * g τ := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
      rw [smul_eq_mul]; ring
    have hsub_eq : y t - y s = (Real.Gamma q)⁻¹ *
        ((∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ) +
          ∫ τ in Ioo 0 s, ((t - τ) ^ (q - 1) - (s - τ) ^ (q - 1)) * g τ) := by
      rw [hdiff, hrl_t_eq, hrl_s_eq, hsplit_g,
        show (∫ τ in Ioo 0 s, (t - τ) ^ (q - 1) * g τ) +
            (∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ) =
          (∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ) +
            (∫ τ in Ioo 0 s, (t - τ) ^ (q - 1) * g τ) by ring]
      have hint_sub : (∫ τ in Ioo 0 s, (t - τ) ^ (q - 1) * g τ) -
            (∫ τ in Ioo 0 s, (s - τ) ^ (q - 1) * g τ) =
          ∫ τ in Ioo 0 s, ((t - τ) ^ (q - 1) - (s - τ) ^ (q - 1)) * g τ := by
        rw [← integral_sub (hint_t.mono_set (Ioo_subset_Ioo_right hlt.le)) hint_s]
        refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
        ring
      rw [← mul_sub, add_sub_assoc, hint_sub]
    have hterm1 : |∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ| ≤ M * ((t - s) ^ q / q) := by
      have hdom : IntegrableOn (fun τ : ℝ ↦ M * (t - τ) ^ (q - 1)) (Ioo s t) :=
        (integrableOn_sub_rpow_Ioo (by linarith) hlt.le).const_mul M
      have hnorm : ‖∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ‖ ≤
          ∫ τ in Ioo s t, M * (t - τ) ^ (q - 1) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have htτ : 0 < t - τ := sub_pos.mpr hτ.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htτ _)]
        calc (t - τ) ^ (q - 1) * |g τ| ≤ (t - τ) ^ (q - 1) * M :=
              mul_le_mul_of_nonneg_left (hf_bd τ (hs.trans hτ.1.le))
                (Real.rpow_nonneg htτ.le _)
          _ = M * (t - τ) ^ (q - 1) := by ring
      rw [Real.norm_eq_abs, integral_const_mul, integral_sub_rpow_Ioo (by linarith) hlt.le,
        show q - 1 + 1 = q by ring] at hnorm
      exact hnorm
    have hpow_Ioc : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (q - 1)) (Ioc 0 t) :=
      (integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm).mpr
        (integrableOn_sub_rpow_Ioo (p := q - 1) (by linarith) ht0)
    have hpow_split : (∫ τ in Ioo 0 t, (t - τ) ^ (q - 1)) =
        (∫ τ in Ioo 0 s, (t - τ) ^ (q - 1)) + ∫ τ in Ioo s t, (t - τ) ^ (q - 1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hs hlt.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hpow_Ioc.mono_set (Ioc_subset_Ioc_right hlt.le))
          (hpow_Ioc.mono_set (Ioc_subset_Ioc_left hs)),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hpow_0s : (∫ τ in Ioo 0 s, (t - τ) ^ (q - 1)) = (t ^ q - (t - s) ^ q) / q := by
      have h0t := integral_sub_rpow_Ioo (p := q - 1) (a := 0) (t := t) (by linarith) ht0
      have hst' := integral_sub_rpow_Ioo (p := q - 1) (a := s) (t := t) (by linarith) hlt.le
      rw [sub_zero, show q - 1 + 1 = q by ring] at h0t
      rw [show q - 1 + 1 = q by ring] at hst'
      rw [sub_div]
      linarith
    have hterm2 : |∫ τ in Ioo 0 s, ((t - τ) ^ (q - 1) - (s - τ) ^ (q - 1)) * g τ| ≤
        M * ((t - s) ^ q / q) := by
      have hi_s : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (q - 1)) (Ioo 0 s) :=
        integrableOn_sub_rpow_Ioo (by linarith) hs
      have hi_t : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (q - 1)) (Ioo 0 s) :=
        (integrableOn_sub_rpow_Ioo (by linarith) ht0).mono_set (Ioo_subset_Ioo_right hlt.le)
      have hdom : IntegrableOn (fun τ : ℝ ↦ M * ((s - τ) ^ (q - 1) - (t - τ) ^ (q - 1)))
          (Ioo 0 s) := (hi_s.sub hi_t).const_mul M
      have hnorm : ‖∫ τ in Ioo 0 s, ((t - τ) ^ (q - 1) - (s - τ) ^ (q - 1)) * g τ‖ ≤
          ∫ τ in Ioo 0 s, M * ((s - τ) ^ (q - 1) - (t - τ) ^ (q - 1)) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsτ : 0 < s - τ := sub_pos.mpr hτ.2
        have hle_pow : (t - τ) ^ (q - 1) ≤ (s - τ) ^ (q - 1) :=
          Real.rpow_le_rpow_of_nonpos hsτ (by linarith [hlt]) (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr hle_pow), neg_sub]
        calc ((s - τ) ^ (q - 1) - (t - τ) ^ (q - 1)) * |g τ|
            ≤ ((s - τ) ^ (q - 1) - (t - τ) ^ (q - 1)) * M :=
              mul_le_mul_of_nonneg_left (hf_bd τ hτ.1.le) (sub_nonneg.mpr hle_pow)
          _ = M * ((s - τ) ^ (q - 1) - (t - τ) ^ (q - 1)) := by ring
      rw [Real.norm_eq_abs, integral_const_mul, integral_sub hi_s hi_t,
        integral_sub_rpow_Ioo (by linarith) hs, sub_zero, show q - 1 + 1 = q by ring, hpow_0s]
        at hnorm
      have hsq_le : s ^ q ≤ t ^ q := Real.rpow_le_rpow hs hlt.le hq0.le
      have hq_le : s ^ q / q - (t ^ q - (t - s) ^ q) / q ≤ (t - s) ^ q / q := by
        have hnum : s ^ q - (t ^ q - (t - s) ^ q) ≤ (t - s) ^ q := by linarith
        simpa [sub_div] using div_le_div_of_nonneg_right hnum hq0.le
      exact hnorm.trans (mul_le_mul_of_nonneg_left hq_le hM_pos.le)
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hGq)]
    calc (Real.Gamma q)⁻¹ * |(∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ) +
            ∫ τ in Ioo 0 s, ((t - τ) ^ (q - 1) - (s - τ) ^ (q - 1)) * g τ|
        ≤ (Real.Gamma q)⁻¹ * (|∫ τ in Ioo s t, (t - τ) ^ (q - 1) * g τ| +
            |∫ τ in Ioo 0 s, ((t - τ) ^ (q - 1) - (s - τ) ^ (q - 1)) * g τ|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ (Real.Gamma q)⁻¹ * (M * ((t - s) ^ q / q) + M * ((t - s) ^ q / q)) := by
          gcongr
      _ = C_y * (t - s) ^ q := by
          dsimp only [C_y]
          rw [Real.Gamma_add_one hq0.ne']
          field_simp [hGq.ne', hq0.ne']
          ring
  have hsum_bd : |y t + y s| ≤ r := by
    have ht_lt : |y t| < r / 2 := hy_bd t (hs.trans hst)
    have hs_lt : |y s| < r / 2 := hy_bd s hs
    exact (abs_add_le (y t) (y s)).trans (by linarith)
  calc |y t ^ 2 - y s ^ 2| = |y t + y s| * |y t - y s| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ r * (C_y * (t - s) ^ q) := mul_le_mul hsum_bd hy_diff (abs_nonneg _) hr.le
    _ = (r * C_y) * (t - s) ^ q := by ring

private lemma integrableOn_deriv_sq {r t : ℝ} {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ y s)
    (hy_int : IntegrableOn (deriv y) (Ioo 0 t)) (hy_bd : ∀ s ∈ Icc 0 t, |y s| ≤ r / 2) :
    IntegrableOn (deriv fun s ↦ y s ^ 2) (Ioo 0 t) := by
  have hd_eq : ∀ s ∈ Ioo 0 t, deriv (fun τ ↦ y τ ^ 2) s = 2 * y s * deriv y s := fun s hs ↦ by
    have hd := (hy_diff s hs).hasDerivAt.pow 2
    rw [show (fun τ ↦ y τ ^ 2) = y ^ 2 from rfl, hd.deriv]
    ring
  have hm : AEStronglyMeasurable (deriv fun s ↦ y s ^ 2) (volume.restrict (Ioo 0 t)) := by
    have hm1 : ContinuousOn (fun s ↦ 2 * y s) (Ioo 0 t) :=
      continuousOn_const.mul (hy_cont.mono Ioo_subset_Icc_self)
    refine ((hm1.aestronglyMeasurable measurableSet_Ioo).mul hy_int.1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hd_eq s hs).symm
  refine (hy_int.norm.const_mul r).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [hd_eq s hs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have hys : 2 * |y s| ≤ r := by linarith [hy_bd s (Ioo_subset_Icc_self hs)]
  calc 2 * |y s| * |deriv y s| ≤ r * |deriv y s| :=
        mul_le_mul_of_nonneg_right hys (abs_nonneg _)
    _ = r * ‖deriv y s‖ := by rw [Real.norm_eq_abs]

private lemma exists_neg_dissipative_bound {r c : ℝ} {f : ℝ → ℝ}
    (hr : 0 < r) (hc0 : 0 < c) (hcr : c ≤ (r / 2) ^ 2)
    (hf_cont : ContinuousOn f (Ioo (-r) r))
    (hdiss : ∀ x ∈ Ioo (-r) r, x ≠ 0 → x * f x < 0) :
    ∃ η > 0, ∀ x : ℝ, c ≤ x ^ 2 → |x| ≤ r / 2 → 2 * x * f x ≤ -η := by
  let K : Set ℝ := Icc (-r / 2) (-Real.sqrt c) ∪ Icc (Real.sqrt c) (r / 2)
  have hsqrt_le : Real.sqrt c ≤ r / 2 := by
    calc Real.sqrt c ≤ Real.sqrt ((r / 2) ^ 2) := Real.sqrt_le_sqrt hcr
      _ = r / 2 := Real.sqrt_sq (by positivity)
  have hK_cpt : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_ne : K.Nonempty := ⟨r / 2, Or.inr ⟨hsqrt_le, le_rfl⟩⟩
  have hK_sub : K ⊆ Ioo (-r) r := by
    rintro x (hx | hx)
    · exact ⟨by linarith [hx.1, hr], by linarith [hx.2, Real.sqrt_nonneg c, hr]⟩
    · exact ⟨by linarith [hx.1, Real.sqrt_nonneg c, hr], by linarith [hx.2, hr]⟩
  have hg_cont : ContinuousOn (fun x : ℝ ↦ 2 * x * f x) K :=
    (continuousOn_const.mul continuousOn_id).mul (hf_cont.mono hK_sub)
  obtain ⟨x_max, hx_max, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hg_cont
  have hx_ne : x_max ≠ 0 := by
    rcases hx_max with h1 | h2
    · linarith [h1.2, Real.sqrt_pos.mpr hc0]
    · linarith [h2.1, Real.sqrt_pos.mpr hc0]
  have hneg : 2 * x_max * f x_max < 0 := by
    have := hdiss x_max (hK_sub hx_max) hx_ne
    linarith
  refine ⟨-(2 * x_max * f x_max), neg_pos.mpr hneg, fun x hxc hxr ↦ ?_⟩
  have hsqrt_x : Real.sqrt c ≤ |x| := by
    calc Real.sqrt c ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hxc
      _ = |x| := Real.sqrt_sq_eq_abs x
  have hx_mem : x ∈ K := by
    rcases le_total x 0 with hx0 | hx0
    · rw [abs_of_nonpos hx0] at hsqrt_x hxr
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg hx0] at hsqrt_x hxr
      exact Or.inr ⟨by linarith, by linarith⟩
  have hle : 2 * x * f x ≤ 2 * x_max * f x_max := hmax hx_mem
  linarith

private lemma exists_local_lipschitz_of_differentiableAt {u : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ s ∈ Ico (t - δ) t, |u t - u s| ≤ L * (t - s) := by
  have hlim := hu.hasDerivAt.tendsto_slope_zero
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖h⁻¹ • (u (t + h) - u t) - deriv u t‖ < 1 :=
    (Metric.tendsto_nhds.mp hlim) 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hbd⟩ := hev
  refine ⟨|deriv u t| + 1, δ₁ / 2, half_pos hδ₁, fun s hs ↦ ?_⟩
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2.ne
  have hdist : dist (s - t) 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_sub_comm, abs_of_pos hts]
    linarith [hs.1, hδ₁]
  have h1 := hbd hdist hne
  rw [smul_eq_mul, add_sub_cancel, Real.norm_eq_abs] at h1
  have hmul : |(s - t)⁻¹ * (u s - u t)| ≤ |deriv u t| + 1 := by
    have htri := abs_sub_abs_le_abs_sub ((s - t)⁻¹ * (u s - u t)) (deriv u t)
    linarith
  rw [abs_mul, abs_inv, abs_sub_comm s t, abs_of_pos hts] at hmul
  rw [abs_sub_comm (u t) (u s)]
  calc |u s - u t| = (t - s) * ((t - s)⁻¹ * |u s - u t|) := by
        field_simp [hts.ne']
    _ ≤ (t - s) * (|deriv u t| + 1) := mul_le_mul_of_nonneg_left hmul hts.le
    _ = (|deriv u t| + 1) * (t - s) := by ring

private lemma integrableOn_marchaud_kernel_of_differentiableAt {q t : ℝ}
    (hq1 : q < 1) (ht : 0 < t) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 t)) (hu_diff : DifferentiableAt ℝ u t) :
    IntegrableOn (fun s ↦ (t - s) ^ (-1 - q) * (u t - u s)) (Ioo 0 t) := by
  obtain ⟨L, δ₀, hδ₀, hlip⟩ := exists_local_lipschitz_of_differentiableAt hu_diff
  have hL_nn : 0 ≤ L := by
    let s₀ := t - min (δ₀ / 2) (t / 2)
    have hmem : s₀ ∈ Ico (t - δ₀) t := ⟨by linarith [min_le_left (δ₀ / 2) (t / 2)], by
      linarith [lt_min (half_pos hδ₀) (half_pos ht)]⟩
    have hpos : 0 < t - s₀ := sub_pos.mpr hmem.2
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hlip s₀ hmem)) hpos
  let s₁ := max (t / 2) (t - δ₀ / 2)
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (half_pos ht) (le_max_left _ _)
  have hs₁_lt : s₁ < t := max_lt (by linarith) (by linarith)
  rw [← Ioo_union_Ico_eq_Ioo hs₁_pos hs₁_lt.le]
  refine IntegrableOn.union ?_ ?_
  · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    have hc1 : ContinuousOn (fun s ↦ (t - s) ^ (-1 - q)) (Icc 0 s₁) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (by linarith [hs.2, hs₁_lt])
    exact hc1.mul (continuousOn_const.sub (hu_cont.mono (Icc_subset_Icc_right hs₁_lt.le)))
  · have hdom : IntegrableOn (fun s : ℝ ↦ L * (t - s) ^ (-q)) (Ico s₁ t) :=
      ((integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm).mpr
        (integrableOn_sub_rpow_Ioo (p := -q) (by linarith) hs₁_lt.le)).const_mul L
    have hmeas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - q) * (u t - u s))
        (volume.restrict (Ico s₁ t)) := by
      have hm : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-1 - q) * (u t - u s))
          (volume.restrict (Ioo s₁ t)) := by
        have hc1 : ContinuousOn (fun s ↦ (t - s) ^ (-1 - q)) (Ioo s₁ t) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.2.ne')
        have hc2 : ContinuousOn (fun s ↦ u t - u s) (Ioo s₁ t) :=
          continuousOn_const.sub (hu_cont.mono fun s hs ↦ ⟨hs₁_pos.le.trans hs.1.le, hs.2.le⟩)
        exact (hc1.mul hc2).aestronglyMeasurable measurableSet_Ioo
      exact hm.mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hmem : s ∈ Ico (t - δ₀) t :=
      ⟨le_trans (by linarith [le_max_right (t / 2) (t - δ₀ / 2)]) hs.1, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hts _)]
    calc (t - s) ^ (-1 - q) * |u t - u s|
        ≤ (t - s) ^ (-1 - q) * (L * (t - s)) :=
          mul_le_mul_of_nonneg_left (hlip s hmem) (Real.rpow_nonneg hts.le _)
      _ = L * ((t - s) ^ (-1 - q) * (t - s) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = L * (t - s) ^ (-q) := by rw [← Real.rpow_add hts]; congr 2; ring

private lemma riemannLiouvilleIntegrable_deriv_sq {q r t : ℝ}
    (hq1 : q < 1) {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ y s)
    (hy_rl : RiemannLiouvilleIntegrable (1 - q) 0 (deriv y) t)
    (hy_bd : ∀ s ∈ Icc 0 t, |y s| ≤ r / 2) :
    IntegrableOn (fun s ↦ (t - s) ^ (-q) • deriv (fun τ ↦ y τ ^ 2) s) (Ioo 0 t) := by
  have hG : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (sub_pos.mpr hq1)
  have hrl_y : IntegrableOn (fun s ↦ (t - s) ^ (-q) * deriv y s) (Ioo 0 t) := by
    rw [riemannLiouvilleIntegrable_iff] at hy_rl
    have h1 : IntegrableOn (fun s ↦ Real.Gamma (1 - q) *
        (((t - s) ^ (1 - q - 1) / Real.Gamma (1 - q)) • deriv y s)) (Ioo 0 t) :=
      hy_rl.const_mul (Real.Gamma (1 - q))
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [smul_eq_mul, show 1 - q - 1 = -q by ring]
    field_simp [hG.ne']
  have hd_eq : ∀ s ∈ Ioo 0 t, deriv (fun τ ↦ y τ ^ 2) s = 2 * y s * deriv y s := fun s hs ↦ by
    have hd := (hy_diff s hs).hasDerivAt.pow 2
    rw [show (fun τ ↦ y τ ^ 2) = y ^ 2 from rfl, hd.deriv]
    ring
  have hm : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-q) • deriv (fun τ ↦ y τ ^ 2) s)
      (volume.restrict (Ioo 0 t)) := by
    have hm1 : ContinuousOn (fun s ↦ 2 * y s) (Ioo 0 t) :=
      continuousOn_const.mul (hy_cont.mono Ioo_subset_Icc_self)
    refine ((hm1.aestronglyMeasurable measurableSet_Ioo).mul hrl_y.1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [Pi.mul_apply, smul_eq_mul, hd_eq s hs]
    ring
  refine (hrl_y.norm.const_mul r).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [smul_eq_mul, hd_eq s hs,
    show (t - s) ^ (-q) * (2 * y s * deriv y s) = (2 * y s) * ((t - s) ^ (-q) * deriv y s) by
      ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have hys : 2 * |y s| ≤ r := by linarith [hy_bd s (Ioo_subset_Icc_self hs)]
  exact mul_le_mul_of_nonneg_right hys (abs_nonneg _)

end Helpers

section MainTheorems

private lemma case_lower_bound_contradiction {q r : ℝ} {f : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hf_cont : ContinuousOn f (Ioo (-r) r))
    (hdiss : ∀ x ∈ Ioo (-r) r, x ≠ 0 → x * f x < 0)
    (hf0 : f 0 = 0) {y : ℝ → ℝ} (hy : IsCaputoGlobalSol q f y)
    (hy_bd : ∀ t ≥ 0, |y t| < r / 2)
    (hlower : ∃ c₁ > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, c₁ ≤ y t ^ 2) : False := by
  obtain ⟨c₁, hc₁, T₀, hT₀, hc₁_ge⟩ := hlower
  have hc₁_r : c₁ ≤ (r / 2) ^ 2 := by
    calc c₁ ≤ y T₀ ^ 2 := hc₁_ge T₀ le_rfl
      _ = |y T₀| ^ 2 := (sq_abs _).symm
      _ ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hy_bd T₀ hT₀).le 2
  obtain ⟨η, hη, hη_bd⟩ := exists_neg_dissipative_bound hr hc₁ hc₁_r hf_cont hdiss
  let u : ℝ → ℝ := fun s ↦ y s ^ 2
  have hGq1 : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  let t : ℝ := T₀ + ((u 0 + 1) * Real.Gamma (q + 1) / η) ^ (1 / q)
  have hΔ_pos : 0 < ((u 0 + 1) * Real.Gamma (q + 1) / η) ^ (1 / q) := by
    have hu0 : 0 ≤ u 0 := sq_nonneg _
    exact Real.rpow_pos_of_pos (by positivity) _
  have ht_gt_T₀ : T₀ < t := by dsimp only [t]; linarith
  have ht_pos : 0 < t := lt_of_le_of_lt hT₀ ht_gt_T₀
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (hy.continuousOn.mono Icc_subset_Ici_self).pow 2
  have hu_diff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ u s := fun s hs ↦
    (hy.differentiableAt hs.1).pow 2
  have hu_int : IntegrableOn (deriv u) (Ioo 0 t) :=
    integrableOn_deriv_sq (hy.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ hy.differentiableAt hs.1) (hy.integrableOn_deriv ht_pos)
      fun s hs ↦ (hy_bd s hs.1).le
  have hinv := riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hq0 hq1 ht_pos.le
    hu_cont hu_diff hu_int
  have hcap_le : ∀ s ∈ Ioo 0 t, caputoDeriv q 0 u s ≤ 2 * y s * f (y s) := fun s hs ↦ by
    have hsq := caputoDeriv_sq_le_of_differentiableAt hq0 hq1 hs.1
      (hy.continuousOn.mono Icc_subset_Ici_self) (fun τ hτ ↦ hy.differentiableAt hτ.1)
      (hy.differentiableAt hs.1) (hy.riemannLiouvilleIntegrable hs.1)
    rw [hy.caputoDeriv_eq hs.1] at hsq
    exact hsq
  have hrl_cap : RiemannLiouvilleIntegrable q 0 (caputoDeriv q 0 u) t :=
    riemannLiouvilleIntegrable_caputoDeriv_of_integrableOn_deriv hq0 hq1 ht_pos.le hu_int
  have hsub : Icc (-(r / 2)) (r / 2) ⊆ Ioo (-r) r := fun x hx ↦
    ⟨by linarith [hx.1, hr], by linarith [hx.2, hr]⟩
  let g : ℝ → ℝ := fun s ↦ 2 * y s * f (y s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuousOn_const.mul (hy.continuousOn.mono Icc_subset_Ici_self)).mul
      (hf_cont.comp (hy.continuousOn.mono Icc_subset_Ici_self)
        fun s hs ↦ hsub (mem_Icc.mpr (abs_le.mp (hy_bd s hs.1).le)))
  have hrl_g : RiemannLiouvilleIntegrable q 0 g t := hg_cont.riemannLiouvilleIntegrable hq0
  have hmono1 : u t - u 0 ≤ riemannLiouvilleIntegral q 0 g t := by
    rw [← hinv]
    exact riemannLiouvilleIntegral_mono_on hq0 hrl_cap hrl_g hcap_le
  let ind : ℝ → ℝ := (Ioo T₀ t).indicator (fun _ ↦ -η)
  have hg_le_ind : ∀ s ∈ Ioo 0 t, g s ≤ ind s := fun s hs ↦ by
    dsimp only [g, ind]
    by_cases hmem : s ∈ Ioo T₀ t
    · rw [indicator_of_mem hmem]
      exact hη_bd (y s) (hc₁_ge s hmem.1.le) (hy_bd s hs.1.le).le
    · rw [indicator_of_notMem hmem]
      have hs_mem : y s ∈ Ioo (-r) r := hsub (mem_Icc.mpr (abs_le.mp (hy_bd s hs.1.le).le))
      by_cases hy0 : y s = 0
      · simp [hy0, hf0]
      · have hneg : y s * f (y s) < 0 := hdiss (y s) hs_mem hy0
        linarith
  have hrl_ind : RiemannLiouvilleIntegrable q 0 ind t := by
    rw [riemannLiouvilleIntegrable_iff]
    have hsub_oo : Ioo T₀ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hT₀
    have hint_oo : IntegrableOn (fun s ↦ ((t - s) ^ (q - 1) / Real.Gamma q) • (-η)) (Ioo T₀ t) := by
      have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (q - 1)) (Ioo T₀ t) :=
        integrableOn_sub_rpow_Ioo (p := q - 1) (by linarith) ht_gt_T₀.le
      have h2 : IntegrableOn (fun s : ℝ ↦ (-η / Real.Gamma q) * (t - s) ^ (q - 1)) (Ioo T₀ t) :=
        h1.const_mul (-η / Real.Gamma q)
      refine h2.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      rw [smul_eq_mul]; ring
    have hcongr : (fun s ↦ ((t - s) ^ (q - 1) / Real.Gamma q) • ind s) =
        (Ioo T₀ t).indicator (fun s ↦ ((t - s) ^ (q - 1) / Real.Gamma q) • (-η)) := by
      ext s
      by_cases hmem : s ∈ Ioo T₀ t
      · simp [ind, indicator_of_mem hmem]
      · simp [ind, indicator_of_notMem hmem]
    rw [hcongr, integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
      inter_eq_left.mpr hsub_oo]
    exact hint_oo
  have hmono2 : riemannLiouvilleIntegral q 0 g t ≤ riemannLiouvilleIntegral q 0 ind t :=
    riemannLiouvilleIntegral_mono_on hq0 hrl_g hrl_ind hg_le_ind
  have hind_eval : riemannLiouvilleIntegral q 0 ind t = -η * (t - T₀) ^ q / Real.Gamma (q + 1) := by
    rw [riemannLiouvilleIntegral_def]
    have hcongr : (fun s ↦ ((t - s) ^ (q - 1) / Real.Gamma q) • ind s) =
        (Ioo T₀ t).indicator (fun s ↦ ((t - s) ^ (q - 1) / Real.Gamma q) * (-η)) := by
      ext s
      by_cases hmem : s ∈ Ioo T₀ t
      · simp [ind, indicator_of_mem hmem, smul_eq_mul]
      · simp [ind, indicator_of_notMem hmem]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ congrFun hcongr s),
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_left hT₀),
      integral_mul_const, integral_div, integral_sub_rpow_Ioo (by linarith) ht_gt_T₀.le,
      show q - 1 + 1 = q by ring, Real.Gamma_add_one hq0.ne']
    field_simp [hq0.ne', hGq.ne']
  have hpow_eval : (t - T₀) ^ q = (u 0 + 1) * Real.Gamma (q + 1) / η := by
    have ht_eq : t - T₀ = ((u 0 + 1) * Real.Gamma (q + 1) / η) ^ (1 / q) := by
      dsimp only [t]; ring
    rw [ht_eq, one_div, Real.rpow_inv_rpow (by positivity) hq0.ne']
  have hind_val : riemannLiouvilleIntegral q 0 ind t = -(u 0 + 1) := by
    rw [hind_eval, hpow_eval]
    field_simp [hη.ne', hGq1.ne']
  have hut_neg : u t ≤ -1 := by linarith [hmono1, hmono2, hind_val]
  have hut_nn : 0 ≤ u t := sq_nonneg _
  linarith

private lemma case_oscillatory_contradiction {q r : ℝ} {f : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hf_cont : ContinuousOn f (Ioo (-r) r))
    (hdiss : ∀ x ∈ Ioo (-r) r, x ≠ 0 → x * f x < 0)
    {y : ℝ → ℝ} (hy : IsCaputoGlobalSol q f y)
    (hy_bd : ∀ t ≥ 0, |y t| < r / 2)
    (hc₀_ex : ∃ c₀ > 0, ∀ T ≥ 0, ∃ t ≥ T, c₀ ≤ y t ^ 2)
    (hosc : ∀ c₁ > 0, ∀ T ≥ 0, ∃ t ≥ T, y t ^ 2 < c₁) : False := by
  obtain ⟨C_u, hCu_pos, hCu⟩ := caputoGlobalSol_sq_holder hq0 hq1 hr hf_cont hy hy_bd
  obtain ⟨c₀, hc₀, hc₀_ge⟩ := hc₀_ex
  let u : ℝ → ℝ := fun t ↦ y t ^ 2
  let B : ℝ := (r / 2) ^ 2
  have hB_pos : 0 < B := by positivity
  have hu_bd : ∀ t ≥ 0, 0 ≤ u t ∧ u t ≤ B := fun t ht ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp only [u, B]
    rw [← sq_abs (y t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy_bd t ht).le 2
  let S : ℕ → Set ℝ := fun N ↦ u '' Ici (N : ℝ)
  have hS_ne : ∀ N : ℕ, (S N).Nonempty := fun N ↦ ⟨u N, N, le_rfl, rfl⟩
  have hS_bdd : ∀ N : ℕ, BddAbove (S N) := fun N ↦ ⟨B, by
    rintro _ ⟨t, ht, rfl⟩
    exact (hu_bd t ((Nat.cast_nonneg N).trans ht)).2⟩
  have hc₀_sSup : ∀ N : ℕ, c₀ ≤ sSup (S N) := fun N ↦ by
    obtain ⟨t, ht, hct⟩ := hc₀_ge (N : ℝ) (Nat.cast_nonneg N)
    exact hct.trans (le_csSup (hS_bdd N) ⟨t, ht, rfl⟩)
  let L : ℝ := ⨅ N : ℕ, sSup (S N)
  have h_bddBelow : BddBelow (Set.range fun N : ℕ ↦ sSup (S N)) :=
    ⟨c₀, by rintro _ ⟨N, rfl⟩; exact hc₀_sSup N⟩
  have hL_ge : c₀ ≤ L := le_ciInf hc₀_sSup
  have hL_pos : 0 < L := lt_of_lt_of_le hc₀ hL_ge
  have hL_le_B : L ≤ B := (ciInf_le h_bddBelow 0).trans (csSup_le (hS_ne 0) (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hu_bd t (by simpa using ht)).2))
  have hL_half_le : L / 2 ≤ B := by linarith
  obtain ⟨η, hη, hη_bd⟩ := exists_neg_dissipative_bound hr (half_pos hL_pos) hL_half_le
    hf_cont hdiss
  let Δ₀ : ℝ := (L / (4 * C_u)) ^ (1 / q)
  have hΔ₀_pos : 0 < Δ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hΔ₀_pow : Δ₀ ^ q = L / (4 * C_u) := by
    dsimp only [Δ₀]
    rw [one_div, Real.rpow_inv_rpow (by positivity) hq0.ne']
  let G1q : ℝ := Real.Gamma (1 - q)
  have hG1q : 0 < G1q := Real.Gamma_pos_of_pos (sub_pos.mpr hq1)
  let ε : ℝ := min (L / 8) (G1q * η * Δ₀ ^ q / 16)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt_L : ε < L / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hε_lt_η : 2 * ε / Δ₀ ^ q < G1q * η / 4 := by
    have h1 : ε ≤ G1q * η * Δ₀ ^ q / 16 := min_le_right _ _
    have h2 : 2 * ε / Δ₀ ^ q ≤ G1q * η / 8 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hΔ₀_pos q)]
      calc 2 * ε ≤ 2 * (G1q * η * Δ₀ ^ q / 16) := by linarith
        _ = G1q * η / 8 * Δ₀ ^ q := by ring
    linarith [mul_pos hG1q hη]
  have hN₀_ex : ∃ N₀ : ℕ, sSup (S N₀) < L + ε := by
    by_contra h
    push Not at h
    have hle : L + ε ≤ L := le_ciInf h
    linarith
  obtain ⟨N₀, hN₀⟩ := hN₀_ex
  let T₀ : ℝ := (N₀ : ℝ)
  have hT₀_nn : 0 ≤ T₀ := Nat.cast_nonneg N₀
  have hu_upper : ∀ s ≥ T₀, u s ≤ sSup (S N₀) := fun s hs ↦
    le_csSup (hS_bdd N₀) ⟨s, hs, rfl⟩
  have hu_lt_eps : ∀ s ≥ T₀, u s < L + ε := fun s hs ↦ (hu_upper s hs).trans_lt hN₀
  let M₁ : ℝ := max ((8 * B / (G1q * η)) ^ (1 / q))
    (T₀ + 1 + (8 * q * T₀ * B / (G1q * η)) ^ (1 / (1 + q)))
  have hM₁_ge_T₀ : T₀ + 1 ≤ M₁ := by
    have hnn : 0 ≤ (8 * q * T₀ * B / (G1q * η)) ^ (1 / (1 + q)) :=
      Real.rpow_nonneg (by positivity) _
    exact le_trans (by linarith) (le_max_right _ _)
  have hM₁_nn : 0 ≤ M₁ := le_trans (by linarith) hM₁_ge_T₀
  obtain ⟨T₁, hT₁_ge, hT₁_lt⟩ := hosc (L / 4) (by positivity) M₁ hM₁_nn
  have hT₁_gt_T₀ : T₀ + 1 ≤ T₁ := hM₁_ge_T₀.trans hT₁_ge
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_bd1 : T₁ ^ (-q) * B < G1q * η / 4 := by
    have h1 : (8 * B / (G1q * η)) ^ (1 / q) ≤ T₁ := (le_max_left _ _).trans hT₁_ge
    have hpow : 8 * B / (G1q * η) ≤ T₁ ^ q := by
      have heq : 8 * B / (G1q * η) = ((8 * B / (G1q * η)) ^ (1 / q)) ^ q := by
        rw [one_div, Real.rpow_inv_rpow (by positivity) hq0.ne']
      rw [heq]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hq0.le
    rw [Real.rpow_neg hT₁_pos.le, inv_mul_eq_div, div_lt_iff₀ (Real.rpow_pos_of_pos hT₁_pos q)]
    have h2 : 4 * B / (G1q * η) < T₁ ^ q := by
      have : 0 < 4 * B / (G1q * η) := by positivity
      have heq8 : 8 * B / (G1q * η) = 2 * (4 * B / (G1q * η)) := by ring
      linarith
    have h3 : (4 * B / (G1q * η)) * (G1q * η / 4) = B := by
      field_simp [hG1q.ne', hη.ne']
    calc B = (4 * B / (G1q * η)) * (G1q * η / 4) := h3.symm
      _ < T₁ ^ q * (G1q * η / 4) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ = G1q * η / 4 * T₁ ^ q := by ring
  have hT₁_bd2 : q * T₀ * (T₁ - T₀) ^ (-1 - q) * B < G1q * η / 4 := by
    rcases eq_or_lt_of_le hT₀_nn with hT₀0 | hT₀_pos
    · rw [← hT₀0]
      simpa using mul_pos hG1q hη
    · have h1 : (8 * q * T₀ * B / (G1q * η)) ^ (1 / (1 + q)) ≤ T₁ - T₀ := by
        have hM := (le_max_right ((8 * B / (G1q * η)) ^ (1 / q))
          (T₀ + 1 + (8 * q * T₀ * B / (G1q * η)) ^ (1 / (1 + q)))).trans hT₁_ge
        linarith
      have hT₁₀_pos : 0 < T₁ - T₀ := by linarith
      have hpow : 8 * q * T₀ * B / (G1q * η) ≤ (T₁ - T₀) ^ (1 + q) := by
        have heq : 8 * q * T₀ * B / (G1q * η) =
            ((8 * q * T₀ * B / (G1q * η)) ^ (1 / (1 + q))) ^ (1 + q) := by
          rw [one_div, Real.rpow_inv_rpow (by positivity) (by linarith)]
        rw [heq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by linarith)
      rw [show (-1 - q : ℝ) = -(1 + q) by ring, Real.rpow_neg hT₁₀_pos.le,
        mul_assoc (q * T₀), mul_comm ((T₁ - T₀) ^ (1 + q))⁻¹, ← mul_assoc,
        ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hT₁₀_pos (1 + q))]
      have h2 : 4 * q * T₀ * B / (G1q * η) < (T₁ - T₀) ^ (1 + q) := by
        have : 0 < 4 * q * T₀ * B / (G1q * η) := by positivity
        have heq8 : 8 * q * T₀ * B / (G1q * η) =
            2 * (4 * q * T₀ * B / (G1q * η)) := by ring
        linarith
      have h3 : (4 * q * T₀ * B / (G1q * η)) * (G1q * η / 4) = q * T₀ * B := by
        field_simp [hG1q.ne', hη.ne']
      calc q * T₀ * B = (4 * q * T₀ * B / (G1q * η)) * (G1q * η / 4) := h3.symm
        _ < (T₁ - T₀) ^ (1 + q) * (G1q * η / 4) :=
          mul_lt_mul_of_pos_right h2 (by positivity)
        _ = G1q * η / 4 * (T₁ - T₀) ^ (1 + q) := by ring
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (T₁ + 1)
  have hL_lt_S : L - ε < sSup (S N₁) := by
    have := ciInf_le h_bddBelow N₁
    linarith
  obtain ⟨_, ⟨T₂, hT₂_mem, rfl⟩, hT₂_gt⟩ := (lt_csSup_iff (hS_bdd N₁) (hS_ne N₁)).mp hL_lt_S
  have hT₂_ge : T₁ + 1 ≤ T₂ := hN₁.trans hT₂_mem
  have hT₁₂ : T₁ ≤ T₂ := by linarith
  have hu_cont_Icc : ContinuousOn u (Icc T₁ T₂) :=
    (hy.continuousOn.mono fun s hs ↦ show 0 ≤ s by linarith [hs.1]).pow 2
  obtain ⟨tStar, htStar_mem, htStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨T₁, left_mem_Icc.mpr hT₁₂⟩ hu_cont_Icc
  have hu_tStar_gt : 3 * L / 4 < u tStar := by
    have h1 : u T₂ ≤ u tStar := htStar_max ⟨hT₁₂, le_rfl⟩
    linarith
  have hu_diff_gt : L / 4 < u tStar - u T₁ := by linarith
  have hT₁_lt_tStar : T₁ < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1 with hEq | hlt
    · exfalso; rw [← hEq] at hu_diff_gt; linarith
    · exact hlt
  have htStar_gt_T₀ : T₀ < tStar := by linarith
  have htStar_pos : 0 < tStar := by linarith
  have hΔ₀_le : Δ₀ ≤ tStar - T₁ := by
    have hhol := hCu T₁ tStar hT₁_pos.le hT₁_lt_tStar.le
    rw [abs_of_pos (by linarith : 0 < u tStar - u T₁)] at hhol
    have hpow_gt : Δ₀ ^ q < (tStar - T₁) ^ q := by
      rw [hΔ₀_pow]
      calc L / (4 * C_u) = L / 4 / C_u := by ring
        _ < (u tStar - u T₁) / C_u := div_lt_div_of_pos_right hu_diff_gt hCu_pos
        _ ≤ (tStar - T₁) ^ q := (div_le_iff₀' hCu_pos).mpr hhol
    have h1 : Δ₀ = (Δ₀ ^ q) ^ (1 / q) := by
      rw [one_div, Real.rpow_rpow_inv hΔ₀_pos.le hq0.ne']
    have h2 : tStar - T₁ = ((tStar - T₁) ^ q) ^ (1 / q) := by
      rw [one_div, Real.rpow_rpow_inv (sub_pos.mpr hT₁_lt_tStar).le hq0.ne']
    rw [h1, h2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hΔ₀_pos.le _) hpow_gt.le (by positivity)
  have hu_tStar_cont : ContinuousOn u (Icc 0 tStar) :=
    (hy.continuousOn.mono Icc_subset_Ici_self).pow 2
  have hu_tStar_diff : ∀ s ∈ Ioo 0 tStar, HasDerivAt u (deriv u s) s := fun s hs ↦
    ((hy.differentiableAt hs.1).pow 2).hasDerivAt
  have hy_tStar_diff : ∀ s ∈ Ioo 0 tStar, DifferentiableAt ℝ y s := fun s hs ↦
    hy.differentiableAt hs.1
  have hu_tStar_diff_at : DifferentiableAt ℝ u tStar :=
    (hy.differentiableAt htStar_pos).pow 2
  obtain ⟨L_lip, δ_lip, hδ_lip, hlip⟩ :=
    exists_local_lipschitz_of_differentiableAt hu_tStar_diff_at
  have hu_rl_int : IntegrableOn (fun s ↦ (tStar - s) ^ (-q) • deriv u s) (Ioo 0 tStar) :=
    riemannLiouvilleIntegrable_deriv_sq hq1
      (hy.continuousOn.mono Icc_subset_Ici_self) hy_tStar_diff
      (hy.riemannLiouvilleIntegrable htStar_pos) fun s hs ↦ (hy_bd s hs.1).le
  have heq_mc : marchaudCaputoDeriv q 0 u tStar = caputoDeriv q 0 u tStar :=
    marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt hq1 htStar_pos hδ_lip hu_tStar_cont
      hu_tStar_diff hu_rl_int fun s hs ↦ by
        simpa [Real.norm_eq_abs] using hlip s hs
  have hcap_le : caputoDeriv q 0 u tStar ≤ -η := by
    have hsq := caputoDeriv_sq_le_of_differentiableAt hq0 hq1 htStar_pos
      (hy.continuousOn.mono Icc_subset_Ici_self)
      hy_tStar_diff (hy.differentiableAt htStar_pos) (hy.riemannLiouvilleIntegrable htStar_pos)
    rw [hy.caputoDeriv_eq htStar_pos] at hsq
    have hd := hη_bd (y tStar) (by dsimp [u] at hu_tStar_gt; linarith)
      (hy_bd tStar htStar_pos.le).le
    exact hsq.trans hd
  have hmc_upper : marchaudCaputoRaw q 0 u tStar ≤ -(G1q * η) := by
    have hdef : marchaudCaputoRaw q 0 u tStar = G1q * marchaudCaputoDeriv q 0 u tStar := by
      rw [marchaudCaputoDeriv_def, smul_eq_mul, mul_inv_cancel_left₀ hG1q.ne']
    rw [hdef, heq_mc]
    calc G1q * caputoDeriv q 0 u tStar ≤ G1q * (-η) :=
          mul_le_mul_of_nonneg_left hcap_le hG1q.le
      _ = -(G1q * η) := by ring
  let G : ℝ → ℝ := fun s ↦ (tStar - s) ^ (-1 - q) * (u tStar - u s)
  have hG_int_oo : IntegrableOn G (Ioo 0 tStar) :=
    integrableOn_marchaud_kernel_of_differentiableAt hq1 htStar_pos hu_tStar_cont
      hu_tStar_diff_at
  have hG_int : IntegrableOn G (Ioc 0 tStar) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm).mpr hG_int_oo
  have hsplit_all : (∫ s in Ioo 0 tStar, G s) =
      (∫ s in Ioc 0 T₀, G s) + (∫ s in Ioc T₀ T₁, G s) + ∫ s in Ioc T₁ tStar, G s := by
    have h1 : (∫ s in Ioc 0 tStar, G s) = (∫ s in Ioc 0 T₁, G s) + ∫ s in Ioc T₁ tStar, G s := by
      rw [← Ioc_union_Ioc_eq_Ioc hT₁_pos.le hT₁_lt_tStar.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hG_int.mono_set (Ioc_subset_Ioc_right hT₁_lt_tStar.le))
          (hG_int.mono_set (Ioc_subset_Ioc_left hT₁_pos.le))]
    have h2 : (∫ s in Ioc 0 T₁, G s) = (∫ s in Ioc 0 T₀, G s) + ∫ s in Ioc T₀ T₁, G s := by
      rw [← Ioc_union_Ioc_eq_Ioc hT₀_nn (by linarith),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hG_int.mono_set (Ioc_subset_Ioc_right hT₁_lt_tStar.le)).mono_set
            (Ioc_subset_Ioc_right (by linarith)))
          ((hG_int.mono_set (Ioc_subset_Ioc_right hT₁_lt_tStar.le)).mono_set
            (Ioc_subset_Ioc_left hT₀_nn))]
    rw [← integral_Ioc_eq_integral_Ioo, h1, h2]
  have hterm_bdry : -(G1q * η / 4) < tStar ^ (-q) * (u tStar - u 0) := by
    have hu0 : u 0 ≤ B := (hu_bd 0 le_rfl).2
    have hut : 0 ≤ u tStar := (hu_bd tStar htStar_pos.le).1
    have hpow : tStar ^ (-q) ≤ T₁ ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hT₁_pos hT₁_lt_tStar.le (by linarith)
    have hpow_nn : 0 ≤ tStar ^ (-q) := Real.rpow_nonneg htStar_pos.le _
    calc -(G1q * η / 4) < -(T₁ ^ (-q) * B) := neg_lt_neg hT₁_bd1
      _ ≤ -(tStar ^ (-q) * B) := neg_le_neg (mul_le_mul_of_nonneg_right hpow hB_pos.le)
      _ = tStar ^ (-q) * (-B) := by ring
      _ ≤ tStar ^ (-q) * (u tStar - u 0) :=
        mul_le_mul_of_nonneg_left (by linarith only [hu0, hut]) hpow_nn
  have hterm_0T₀ : -(G1q * η / 4) < q * ∫ s in Ioc 0 T₀, G s := by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ -((T₁ - T₀) ^ (-1 - q) * B)) (Ioc 0 T₀) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hle_pt : ∀ s ∈ Ioc 0 T₀, -((T₁ - T₀) ^ (-1 - q) * B) ≤ G s := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1.le
      have hts : 0 < tStar - s := sub_pos.mpr (lt_of_le_of_lt hs.2 htStar_gt_T₀)
      have hT₁₀ : 0 < T₁ - T₀ := sub_pos.mpr (by linarith only [hT₁_gt_T₀])
      have hdiff_le : T₁ - T₀ ≤ tStar - s := sub_le_sub hT₁_lt_tStar.le hs.2
      have hpow_le : (tStar - s) ^ (-1 - q) ≤ (T₁ - T₀) ^ (-1 - q) :=
        Real.rpow_le_rpow_of_nonpos hT₁₀ hdiff_le (by linarith only [hq0])
      have hpow_nn : 0 ≤ (tStar - s) ^ (-1 - q) := Real.rpow_nonneg hts.le _
      have hu_s : -B ≤ u tStar - u s := by
        linarith only [(hu_bd tStar htStar_pos.le).1, (hu_bd s hs0).2]
      calc -((T₁ - T₀) ^ (-1 - q) * B) = (T₁ - T₀) ^ (-1 - q) * (-B) := by ring
        _ ≤ (tStar - s) ^ (-1 - q) * (-B) :=
          mul_le_mul_of_nonpos_right hpow_le (neg_nonpos.mpr hB_pos.le)
        _ ≤ (tStar - s) ^ (-1 - q) * (u tStar - u s) := mul_le_mul_of_nonneg_left hu_s hpow_nn
    have hint_ge := setIntegral_mono_on hc_int
      (hG_int.mono_set (Ioc_subset_Ioc_right (by linarith only [htStar_gt_T₀])))
      measurableSet_Ioc hle_pt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT₀_nn] at hint_ge
    have hmul := mul_le_mul_of_nonneg_left hint_ge hq0.le
    have hrew : q * (T₀ * -((T₁ - T₀) ^ (-1 - q) * B)) = -(q * T₀ * (T₁ - T₀) ^ (-1 - q) * B) := by
      ring
    linarith only [hmul, hrew, hT₁_bd2]
  have hterm_T₀T₁ : -(G1q * η / 4) < q * ∫ s in Ioc T₀ T₁, G s := by
    obtain ⟨hk_int, hk_eval⟩ := integrableOn_and_integral_sub_rpow_neg_Ioc hq0
      (show T₀ ≤ T₁ by linarith) hT₁_lt_tStar
    have hle_pt : ∀ s ∈ Ioc T₀ T₁, (-2 * ε) * (tStar - s) ^ (-1 - q) ≤ G s := fun s hs ↦ by
      have hus : u s < L + ε := hu_lt_eps s hs.1.le
      have hts : 0 < tStar - s := by linarith [hs.2, hT₁_lt_tStar]
      have hpow_nn : 0 ≤ (tStar - s) ^ (-1 - q) := Real.rpow_nonneg hts.le _
      have hdiff : -2 * ε ≤ u tStar - u s := by
        have h1 : u T₂ ≤ u tStar := htStar_max ⟨hT₁₂, le_rfl⟩
        dsimp [u] at hT₂_gt hus ⊢
        linarith
      calc (-2 * ε) * (tStar - s) ^ (-1 - q) = (tStar - s) ^ (-1 - q) * (-2 * ε) := by ring
        _ ≤ (tStar - s) ^ (-1 - q) * (u tStar - u s) := mul_le_mul_of_nonneg_left hdiff hpow_nn
    have hint_ge := setIntegral_mono_on (hk_int.const_mul (-2 * ε))
      (hG_int.mono_set (Ioc_subset_Ioc hT₀_nn hT₁_lt_tStar.le)) measurableSet_Ioc hle_pt
    rw [integral_const_mul] at hint_ge
    have hq_int : q * ∫ s in Ioc T₀ T₁, (tStar - s) ^ (-1 - q) ≤ Δ₀ ^ (-q) := by
      rw [hk_eval]
      have h1 : (tStar - T₁) ^ (-q) ≤ Δ₀ ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos hΔ₀_pos hΔ₀_le (by linarith)
      have h2 : 0 ≤ (tStar - T₀) ^ (-q) := Real.rpow_nonneg (by linarith) _
      linarith
    have hmul_le : -(2 * ε / Δ₀ ^ q) ≤ q * ∫ s in Ioc T₀ T₁, G s := by
      calc -(2 * ε / Δ₀ ^ q) = (-2 * ε) * Δ₀ ^ (-q) := by
            rw [Real.rpow_neg hΔ₀_pos.le]; ring
        _ ≤ (-2 * ε) * (q * ∫ s in Ioc T₀ T₁, (tStar - s) ^ (-1 - q)) :=
            mul_le_mul_of_nonpos_left hq_int (by linarith)
        _ = q * ((-2 * ε) * ∫ s in Ioc T₀ T₁, (tStar - s) ^ (-1 - q)) := by ring
        _ ≤ q * ∫ s in Ioc T₀ T₁, G s := mul_le_mul_of_nonneg_left hint_ge hq0.le
    linarith
  have hterm_T₁tStar : 0 ≤ q * ∫ s in Ioc T₁ tStar, G s := by
    refine mul_nonneg hq0.le (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_)
    have hs_mem : s ∈ Icc T₁ T₂ := ⟨hs.1.le, hs.2.trans htStar_mem.2⟩
    have hus : u s ≤ u tStar := htStar_max hs_mem
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (sub_nonneg.mpr hus)
  have hmc_lower : -(G1q * η) < marchaudCaputoRaw q 0 u tStar := by
    rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr htStar_pos)]
    simp only [sub_zero, smul_eq_mul]
    change -(G1q * η) < tStar ^ (-q) * (u tStar - u 0) + q * ∫ s in Ioo 0 tStar, G s
    rw [hsplit_all]
    have hexp : tStar ^ (-q) * (u tStar - u 0) +
          q * ((∫ s in Ioc 0 T₀, G s) + (∫ s in Ioc T₀ T₁, G s) + ∫ s in Ioc T₁ tStar, G s) =
        tStar ^ (-q) * (u tStar - u 0) + q * (∫ s in Ioc 0 T₀, G s) +
          q * (∫ s in Ioc T₀ T₁, G s) + q * (∫ s in Ioc T₁ tStar, G s) := by ring
    rw [hexp]
    linarith only [hterm_bdry, hterm_0T₀, hterm_T₀T₁, hterm_T₁tStar, mul_pos hG1q hη]
  linarith only [hmc_upper, hmc_lower]

/-- **Local asymptotic stability of strictly dissipative scalar Caputo systems at `0`**:
for order `0 < q < 1`, if `f : ℝ → ℝ` is continuous on `(-r, r)` (`r > 0`) with `f 0 = 0` and
strictly dissipative (`x * f x < 0` for `x ∈ (-r, r) \ {0}`), then `0` is locally
asymptotically stable for ${}^C D_{0^+}^q y(t) = f(y(t))$. -/
theorem isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_real
    {q r : ℝ} {f : ℝ → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hf_cont : ContinuousOn f (Ioo (-r) r)) (hf0 : f 0 = 0)
    (hdiss : ∀ x ∈ Ioo (-r) r, x ≠ 0 → x * f x < 0) :
    IsCaputoLocallyAsymptoticallyStable q f 0 := by
  have hstab : IsCaputoLyapunovStable q f 0 := by
    refine isCaputoLyapunovStable_of_inner_nonpos hq0 hq1 hf0 hr fun x hx ↦ ?_
    rw [sub_zero, Real.norm_eq_abs] at hx
    simp only [sub_zero, RCLike.inner_apply, conj_trivial]
    by_cases hx0 : x = 0
    · simp [hx0, hf0]
    · rw [mul_comm]
      exact (hdiss x (abs_lt.mp hx) hx0).le
  obtain ⟨δ, hδ, hglobal⟩ := hstab.norm_lt_of_global (by positivity : 0 < r / 2)
  rw [isCaputoLocallyAsymptoticallyStable_iff]
  refine ⟨hstab, δ, hδ, fun y hy h0 ↦ ?_⟩
  have hy_bd : ∀ t ≥ 0, |y t| < r / 2 := fun t ht ↦ by
    simpa [sub_zero, Real.norm_eq_abs] using hglobal y hy h0 t ht
  by_contra hnot
  have hnot_sq : ¬ Tendsto (fun t ↦ y t ^ 2) atTop (𝓝 0) := by
    intro hsq
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (y t ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at hsqrt
    rw [tendsto_zero_iff_norm_tendsto_zero] at hnot
    simp only [Real.norm_eq_abs] at hnot
    exact hnot hsqrt
  rw [Metric.tendsto_atTop] at hnot_sq
  push Not at hnot_sq
  obtain ⟨c₀, hc₀, hfreq⟩ := hnot_sq
  have hc₀_ex : ∃ c₀ > 0, ∀ T ≥ 0, ∃ t ≥ T, c₀ ≤ y t ^ 2 := by
    refine ⟨c₀, hc₀, fun T hT ↦ ?_⟩
    obtain ⟨t, ht, hdist⟩ := hfreq (max T 0)
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
    exact ⟨t, (le_max_left T 0).trans ht, hdist⟩
  by_cases hcase : ∃ c₁ > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, c₁ ≤ y t ^ 2
  · exact case_lower_bound_contradiction hq0 hq1 hr hf_cont hdiss hf0 hy hy_bd hcase
  · push Not at hcase
    exact case_oscillatory_contradiction hq0 hq1 hr hf_cont hdiss hy hy_bd hc₀_ex hcase

/-- **Local asymptotic stability of strictly dissipative scalar Caputo systems at an equilibrium
`xₑ : ℝ`**: for order `0 < q < 1`, if `f : ℝ → ℝ` is continuous on `(xₑ - r, xₑ + r)` (`r > 0`)
with `f xₑ = 0` and `(x - xₑ) * f x < 0` on `(xₑ - r, xₑ + r) \ {xₑ}`, then `xₑ` is locally
asymptotically stable for ${}^C D_{0^+}^q y(t) = f(y(t))$. -/
theorem isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_at_real
    {q r : ℝ} {f : ℝ → ℝ} {xₑ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (hf_cont : ContinuousOn f (Ioo (xₑ - r) (xₑ + r))) (hxₑ : f xₑ = 0)
    (hdiss : ∀ x ∈ Ioo (xₑ - r) (xₑ + r), x ≠ xₑ → (x - xₑ) * f x < 0) :
    IsCaputoLocallyAsymptoticallyStable q f xₑ := by
  rw [← isCaputoLocallyAsymptoticallyStable_sub_const_iff]
  refine isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_real hq0 hq1 hr ?_
    (by simpa using hxₑ) fun z hz hz0 ↦ ?_
  · exact hf_cont.comp (continuousOn_const.add continuousOn_id) fun z hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have hmem : xₑ + z ∈ Ioo (xₑ - r) (xₑ + r) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hne : xₑ + z ≠ xₑ := fun h ↦ hz0 (by linarith)
    simpa [add_sub_cancel_left] using hdiss (xₑ + z) hmem hne

/-- The zero vector field on `ℝ` is Lyapunov stable at `0` for every fractional order
`0 < q < 1`. -/
theorem isCaputoLyapunovStable_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsCaputoLyapunovStable q (fun _ : ℝ ↦ (0 : ℝ)) 0 :=
  isCaputoLyapunovStable_of_inner_nonpos hq0 hq1 rfl zero_lt_one fun _ _ ↦ by simp

/-- The zero vector field on `ℝ` is **not** locally asymptotically stable at `0`: arbitrarily
small nonzero constant trajectories are global Caputo solutions that fail to converge to `0`. -/
theorem not_isCaputoLocallyAsymptoticallyStable_of_zero
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ IsCaputoLocallyAsymptoticallyStable q (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  rw [isCaputoLocallyAsymptoticallyStable_iff]
  rintro ⟨_, δ, hδ, hattr⟩
  let y : ℝ → ℝ := fun t ↦ Real.causalMittagLeffler q 0 0 t • (δ / 2)
  have hlin : IsCaputoLinearSol q 0 (0 : ℝ →L[ℝ] ℝ) y :=
    isCaputoLinearSol_causalMittagLeffler_smul hq0 hq1 (by simp)
  have hsol : IsCaputoGlobalSol q (fun _ : ℝ ↦ (0 : ℝ)) y :=
    (isCaputoGlobalSol_linear_iff (L := (0 : ℝ →L[ℝ] ℝ)) (y := y)).mpr hlin
  have hy0 : y 0 = δ / 2 := by simp [y, hq0]
  have h0 : ‖y 0 - 0‖ < δ := by
    rw [hy0, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  have htend := hattr y hsol h0
  have hev : y =ᶠ[atTop] fun _ ↦ δ / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [y, Real.causalMittagLeffler_of_ge ht]
  exact absurd (tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds) (half_pos hδ).ne

/-- The strictly dissipative non-linear cubic vector field `x ↦ -(x ^ 3)` on `ℝ` is locally
asymptotically stable at `0` for every fractional order `0 < q < 1`. -/
theorem isCaputoLocallyAsymptoticallyStable_neg_cube {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsCaputoLocallyAsymptoticallyStable q (fun x : ℝ ↦ -(x ^ 3)) 0 := by
  refine isCaputoLocallyAsymptoticallyStable_of_strictly_dissipative_real hq0 hq1 zero_lt_one
    (continuousOn_id.pow 3).neg (by simp) fun x _ hx0 ↦ ?_
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  nlinarith

end MainTheorems

end ODE
