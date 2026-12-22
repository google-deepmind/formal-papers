module

public import PaperLib.Analysis.SturmLiouville.FundamentalSolutions

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Horizontal-Strip High-Frequency Asymptotics for Sturm–Liouville Solutions

Uniform horizontal-strip high-frequency asymptotic estimates for the canonical left-endpoint
Carathéodory fundamental solutions $\varphi(\rho, x)$ and $S(\rho, x)$ of
$-y'' + q(x) y = \rho^2 y$ on $[0, L]$ for real-valued $q \in L^2(0, L)$, proved under
standard Lean axioms.

## Main declarations

* `SturmLiouville.exists_strip_asymptotic_phiSol_sinSol`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

private lemma cosh_le_cosh_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) : Real.cosh a ≤ Real.cosh b := by
  have h1 : 0 ≤ (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have h_exp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) =
      (Real.exp |b| + Real.exp (-|b|)) - (Real.exp |a| + Real.exp (-|a|)) := by
    rw [neg_add, Real.exp_add]
    linear_combination -Real.exp (-|a|) * h_exp |b| + Real.exp (-|b|) * h_exp |a|
  rw [← Real.cosh_abs a, ← Real.cosh_abs b, Real.cosh_eq, Real.cosh_eq]
  linarith

private lemma integrableOn_Icc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Icc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Icc_iff_integrableOn_Ioo]

private lemma intervalIntegrable_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable q volume a b := by
  have hIcc : IntegrableOn q (Icc 0 L) volume := integrableOn_Icc_of_memLp_two hq
  rw [intervalIntegrable_iff]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

private lemma hasSum_real_pow_div_factorial (R : ℝ) :
    HasSum (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).congr_fun fun m ↦ ?_
  rfl

private lemma integral_mul_pow_primitive {f : ℝ → ℝ} {L x : ℝ}
    (hf : IntervalIntegrable f volume 0 L) (hx : x ∈ Icc 0 L) (m : ℕ) :
    (∫ t in (0 : ℝ)..x, f t * (∫ u in (0 : ℝ)..t, f u) ^ m) =
      (∫ u in (0 : ℝ)..x, f u) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u
  induction m generalizing x with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one, Nat.cast_one, div_one]
  | succ m ih =>
    have hsub_uIcc : uIcc 0 x ⊆ uIcc 0 L :=
      uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2)
    have hfx : IntervalIntegrable f volume 0 x := hf.mono_set hsub_uIcc
    have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
      hfx.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hF_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt F (f t) t := by
      filter_upwards [hfx.ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    let I_m : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u * F u ^ m
    have hint_m : IntervalIntegrable (fun u ↦ f u * F u ^ m) volume 0 x :=
      hfx.mul_continuousOn (hF_ac.continuousOn.pow m)
    have hIm_ac : AbsolutelyContinuousOnInterval I_m 0 x :=
      hint_m.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hIm_ae : ∀ᵐ t, t ∈ uIoc 0 x → HasDerivAt I_m (f t * F t ^ m) t := by
      filter_upwards [hint_m.ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    have hibp := hIm_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hF_ac hIm_ae hF_ae
    have hIm_eq : ∀ t ∈ Icc 0 x, I_m t = F t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun t ht ↦
      ih ⟨ht.1, ht.2.trans hx.2⟩
    have hIm0 : I_m 0 = 0 := by simp [I_m]
    have hF0 : F 0 = 0 := by simp [F]
    have hImx : I_m x = F x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := hIm_eq x ⟨hx.1, le_rfl⟩
    have hleft : (∫ t in (0 : ℝ)..x, I_m t * f t) =
        (1 / ((m + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      rw [hIm_eq t ht, pow_succ]; ring
    have hright : (∫ t in (0 : ℝ)..x, (f t * F t ^ m) * F t) =
        ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [pow_succ]; ring
    rw [hleft, hright, hImx, hIm0, hF0] at hibp
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; field_simp [hm1]; ring
    have hcomb : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        (∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)) =
        F x ^ (m + 2) / ((m + 1 : ℕ) : ℝ) := by
      rw [h1]; linear_combination hibp
    calc ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)
        = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
            ((((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              ∫ t in (0 : ℝ)..x, f t * F t ^ (m + 1)) := by field_simp [hm1, hm2]
      _ = (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (F x ^ (m + 2) / ((m + 1 : ℕ) : ℝ)) := by
          rw [hcomb]
      _ = F x ^ (m + 2) / ((m + 2 : ℕ) : ℝ) := by field_simp [hm1, hm2]

private lemma norm_sub_mul_sphericalBesselJ_zero_le_div_norm {L x s B : ℝ} (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hs : s ∈ Icc 0 x) {ρ : ℂ} (hρ_im : |ρ.im| ≤ B) (hρ0 : ρ ≠ 0) :
    ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ ≤ Real.cosh (B * L) / ‖ρ‖ := by
  have hxs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
  have hxsL : x - s ≤ L := by linarith [hx.2, hs.1]
  set u : ℝ := (x - s) / L
  have hu : u ∈ Icc (-1 : ℝ) 1 := ⟨by have : 0 ≤ u := div_nonneg hxs0 hL.le; linarith,
    (div_le_one hL).mpr hxsL⟩
  have hLu : (L : ℂ) * (u : ℂ) = ((x - s : ℝ) : ℂ) := by
    dsimp [u]; push_cast; field_simp [hL.ne']
  have him : |(ρ * L).im| ≤ |B * L| := by
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans hρ_im
    have h1 : (ρ * L).im = ρ.im * L := by simp
    rw [abs_of_nonneg (mul_nonneg hB_nn hL.le), h1, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_right hρ_im hL.le
  have hsin : ‖sin (ρ * ((x - s : ℝ) : ℂ))‖ ≤ Real.cosh (B * L) := by
    rw [← hLu, ← mul_assoc]
    exact (Complex.norm_sin_mul_le_cosh (ρ * L) hu).trans (cosh_le_cosh_of_abs_le him)
  have hmul_sin : ρ * (((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ))) =
      sin (ρ * ((x - s : ℝ) : ℂ)) := by
    rw [← mul_assoc]
    exact Complex.mul_sphericalBesselJ_zero_eq_sin _
  have hnorm_eq : ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ))‖ * ‖ρ‖ =
      ‖sin (ρ * ((x - s : ℝ) : ℂ))‖ := by
    rw [mul_comm, ← norm_mul, hmul_sin]
  rw [le_div_iff₀ (norm_pos_iff.mpr hρ0), ← Complex.ofReal_sub, hnorm_eq]
  exact hsin

private lemma norm_sinSol_le_strip {q : ℝ → ℝ} {L B : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ_im : |ρ.im| ≤ B) (hρ1 : 1 ≤ ‖ρ‖)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    ‖sinSol q ρ x‖ ≤
      (Real.cosh (B * L) * Real.exp (Real.cosh (B * L) * ∫ u in (0 : ℝ)..L, |q u|)) / ‖ρ‖ := by
  have hρ0 : ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  let K : ℝ := Real.cosh (B * L)
  let Q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, |q u|
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hint_abs : IntervalIntegrable (fun u ↦ |q u|) volume 0 L :=
    (intervalIntegrable_q hq h0L hLL).norm
  have hpic : ∀ m : ℕ, ∀ t ∈ Icc 0 L,
      ‖cauchyPicard q ρ 0 1 m t‖ ≤ (K / ‖ρ‖) * (K * Q t) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro t ht
      simp only [cauchyPicard_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [cauchyBase_def, zero_mul, zero_add, one_mul]
      have h0 := norm_sub_mul_sphericalBesselJ_zero_le_div_norm hL ht ⟨le_rfl, ht.1⟩ hρ_im hρ0
      simpa only [Complex.ofReal_zero, sub_zero] using h0
    | succ m ih =>
      intro t ht
      rw [cauchyPicard_succ, duhamelStep_def]
      have hQ_cont : ContinuousOn Q (Icc 0 L) := by
        rw [← uIcc_of_le hL.le]
        exact (hint_abs.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      have hK_nn : 0 ≤ K := by dsimp [K]; positivity
      have hρ_pos : 0 < ‖ρ‖ := by linarith
      have hK_div_le : K / ‖ρ‖ ≤ K := div_le_self hK_nn hρ1
      have hnorm_le' : ‖∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (t - s)) *
          (q s : ℂ) * cauchyPicard q ρ 0 1 m s‖ ≤
          (K ^ (m + 1) * (K / ‖ρ‖) / (m.factorial : ℝ)) * ∫ s in (0 : ℝ)..t, |q s| * Q s ^ m := by
        rw [← intervalIntegral.integral_const_mul]
        have hg_int : IntervalIntegrable
            (fun s ↦ (K ^ (m + 1) * (K / ‖ρ‖) / (m.factorial : ℝ)) * (|q s| * Q s ^ m))
            volume 0 t :=
          ((hint_abs.mono_set
            (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))).mul_continuousOn
            ((hQ_cont.mono (uIcc_subset_Icc h0L ht)).pow m)).const_mul _
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hg_int
        filter_upwards with s hs
        have hsIcc : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
        have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans ht.2⟩
        have hk := (norm_sub_mul_sphericalBesselJ_zero_le_div_norm hL ht hsIcc hρ_im hρ0).trans
          hK_div_le
        have hy := ih s hsL
        calc ‖((t - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (t - s)) *
                (q s : ℂ) * cauchyPicard q ρ 0 1 m s‖
            = ‖((t - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (t - s))‖ *
                ‖(q s : ℂ)‖ * ‖cauchyPicard q ρ 0 1 m s‖ := by simp only [norm_mul]
          _ ≤ K * |q s| * ((K / ‖ρ‖) * (K * Q s) ^ m / (m.factorial : ℝ)) := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hy
                (norm_nonneg _) (mul_nonneg hK_nn (abs_nonneg _))
          _ = (K ^ (m + 1) * (K / ‖ρ‖) / (m.factorial : ℝ)) * (|q s| * Q s ^ m) := by
              rw [mul_pow, pow_succ]; ring
      refine hnorm_le'.trans ?_
      rw [integral_mul_pow_primitive hint_abs ht m]
      have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hmul_eq : K ^ (m + 1) * (K / ‖ρ‖) / (m.factorial : ℝ) *
          (Q t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
          (K / ‖ρ‖) * (K * Q t) ^ (m + 1) / ((m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        rw [mul_pow]; field_simp [hm1, hmfac]
      exact le_of_eq hmul_eq
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hQ_le : Q x ≤ Q L :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
  have hQ_nn : 0 ≤ Q x := intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
  have hsum : HasSum (fun m : ℕ ↦ (K / ‖ρ‖) * ((K * Q L) ^ m / (m.factorial : ℝ)))
      ((K / ‖ρ‖) * Real.exp (K * Q L)) :=
    (hasSum_real_pow_div_factorial (K * Q L)).mul_left (K / ‖ρ‖)
  have hnorm : ∀ m : ℕ, ‖cauchyPicard q ρ 0 1 m x‖ ≤
      (K / ‖ρ‖) * ((K * Q L) ^ m / (m.factorial : ℝ)) := by
    intro m
    calc ‖cauchyPicard q ρ 0 1 m x‖ ≤ (K / ‖ρ‖) * (K * Q x) ^ m / (m.factorial : ℝ) := hpic m x hx
      _ ≤ (K / ‖ρ‖) * (K * Q L) ^ m / (m.factorial : ℝ) := by gcongr
      _ = (K / ‖ρ‖) * ((K * Q L) ^ m / (m.factorial : ℝ)) := mul_div_assoc _ _ _
  rw [sinSol_def, cauchySol_def]
  have hsum_norm : Summable (fun m : ℕ ↦ ‖cauchyPicard q ρ 0 1 m x‖) :=
    hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
  calc ‖∑' m : ℕ, cauchyPicard q ρ 0 1 m x‖
      ≤ ∑' m : ℕ, ‖cauchyPicard q ρ 0 1 m x‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ (K / ‖ρ‖) * Real.exp (K * Q L) :=
        (hsum_norm.tsum_le_tsum hnorm hsum.summable).trans_eq hsum.tsum_eq
    _ = (K * Real.exp (K * Q L)) / ‖ρ‖ := by ring

/-- Uniform horizontal-strip high-frequency asymptotics for $\varphi(\rho, x)$ and $S(\rho, x)$:
for every strip half-width $B \ge 0$, there exists $C > 0$ such that for all $\rho \in \mathbb{C}$
with $|\mathrm{Im}\,\rho| \le B$ and $C \le \|\rho\|$ and all $x \in [0, L]$,
$\|\varphi(\rho, x) - \cos(\rho x)\| \le C / \|\rho\|$ and
$\|\rho S(\rho, x) - \sin(\rho x)\| \le C / \|\rho\|$. -/
theorem exists_strip_asymptotic_phiSol_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > 0, ∀ ρ : ℂ, |ρ.im| ≤ B → C ≤ ‖ρ‖ → ∀ x ∈ Icc 0 L,
      ‖phiSol q ρ x - Complex.cos (ρ * x)‖ ≤ C / ‖ρ‖ ∧
        ‖ρ * sinSol q ρ x - Complex.sin (ρ * x)‖ ≤ C / ‖ρ‖ := by
  let K : ℝ := Real.cosh (B * L)
  let M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  let C₁ : ℝ := K ^ 2 * M₁ * Real.exp (L * K * M₁)
  let C₂ : ℝ := K ^ 2 * M₁ * Real.exp (K * M₁)
  let C : ℝ := 1 + C₁ + C₂
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hint_abs : IntervalIntegrable (fun u ↦ |q u|) volume 0 L :=
    (intervalIntegrable_q hq h0L hLL).norm
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C, by dsimp [C]; linarith, fun ρ hρ_im hρ_norm x hx ↦ ?_⟩
  have hρ1 : 1 ≤ ‖ρ‖ := by dsimp [C] at hρ_norm; linarith
  have hρ0 : ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hM₁_x : (∫ s in (0 : ℝ)..x, |q s|) ≤ M₁ :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
  refine ⟨?_, ?_⟩
  · have hduh := cauchySol_eq_duhamel hL hq ρ 1 0 hx
    rw [cauchyBase_def, one_mul, zero_mul, zero_mul, add_zero] at hduh
    change phiSol q ρ x = Complex.cos (ρ * x) + duhamelStep q ρ (phiSol q ρ) x at hduh
    have hdiff_eq : phiSol q ρ x - Complex.cos (ρ * x) = duhamelStep q ρ (phiSol q ρ) x := by
      rw [hduh]; ring
    rw [hdiff_eq, duhamelStep_def]
    have hphi_bound : ∀ s ∈ Icc 0 L, ‖phiSol q ρ s‖ ≤ K * Real.exp (L * K * M₁) := by
      intro s hs
      have him : abs (|ρ.im| * L) ≤ |B * L| := by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hL.le), abs_of_nonneg (mul_nonneg hB hL.le)]
        exact mul_le_mul_of_nonneg_right hρ_im hL.le
      have hcosh_le : Real.cosh (|ρ.im| * L) ≤ K := cosh_le_cosh_of_abs_le him
      have hQ_le : (∫ u in (0 : ℝ)..s, |q u|) ≤ M₁ :=
        intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
      have hQ_nn : 0 ≤ ∫ u in (0 : ℝ)..s, |q u| :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      have hA_nn : 0 ≤ L * Real.cosh (|ρ.im| * L) := by positivity
      have hC₀_nn : 0 ≤ (‖(1 : ℂ)‖ + ‖(0 : ℂ)‖ * L) * Real.cosh (|ρ.im| * L) := by positivity
      rw [phiSol_def]
      refine (norm_cauchySol_le hL hq ρ 1 0 hs).trans ?_
      simp only [norm_one, norm_zero, zero_mul, add_zero, one_mul]
      gcongr
    have hg_int : IntervalIntegrable
        (fun s ↦ ((K / ‖ρ‖) * (K * Real.exp (L * K * M₁))) * |q s|) volume 0 x :=
      (hint_abs.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))).const_mul _
    calc ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
            (q s : ℂ) * phiSol q ρ s‖
        ≤ ∫ s in (0 : ℝ)..x, ((K / ‖ρ‖) * (K * Real.exp (L * K * M₁))) * |q s| := by
          refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ hg_int
          filter_upwards with s hs
          have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
          have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2⟩
          have hk := norm_sub_mul_sphericalBesselJ_zero_le_div_norm hL hx hsIcc hρ_im hρ0
          have hy := hphi_bound s hsL
          have hK_div_nn : 0 ≤ K / ‖ρ‖ := by positivity
          calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
                  (q s : ℂ) * phiSol q ρ s‖
              = ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ *
                  ‖(q s : ℂ)‖ * ‖phiSol q ρ s‖ := by simp only [norm_mul]
            _ ≤ (K / ‖ρ‖) * |q s| * (K * Real.exp (L * K * M₁)) := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hy
                  (norm_nonneg _) (mul_nonneg hK_div_nn (abs_nonneg _))
            _ = ((K / ‖ρ‖) * (K * Real.exp (L * K * M₁))) * |q s| := by ring
      _ = ((K / ‖ρ‖) * (K * Real.exp (L * K * M₁))) * ∫ s in (0 : ℝ)..x, |q s| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((K / ‖ρ‖) * (K * Real.exp (L * K * M₁))) * M₁ := by
          have : 0 ≤ (K / ‖ρ‖) * (K * Real.exp (L * K * M₁)) := by positivity
          gcongr
      _ = C₁ / ‖ρ‖ := by dsimp [C₁]; ring
      _ ≤ C / ‖ρ‖ := by
          have hC₁_le : C₁ ≤ C := by dsimp [C]; linarith
          gcongr
  · have hduh := cauchySol_eq_duhamel hL hq ρ 0 1 hx
    rw [cauchyBase_def, zero_mul, zero_add, one_mul] at hduh
    change sinSol q ρ x =
      (x : ℂ) * sphericalBesselJ 0 (ρ * x) + duhamelStep q ρ (sinSol q ρ) x at hduh
    have hmul_sin : ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) = Complex.sin (ρ * x) := by
      rw [← mul_assoc]
      exact Complex.mul_sphericalBesselJ_zero_eq_sin _
    have hdiff_eq : ρ * sinSol q ρ x - Complex.sin (ρ * x) =
        ρ * duhamelStep q ρ (sinSol q ρ) x := by
      calc ρ * sinSol q ρ x - Complex.sin (ρ * x)
          = ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x) +
              duhamelStep q ρ (sinSol q ρ) x) - Complex.sin (ρ * x) := by rw [hduh]
        _ = (ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) - Complex.sin (ρ * x)) +
              ρ * duhamelStep q ρ (sinSol q ρ) x := by ring
        _ = ρ * duhamelStep q ρ (sinSol q ρ) x := by rw [hmul_sin, sub_self, zero_add]
    rw [hdiff_eq, norm_mul, duhamelStep_def]
    have hg_int : IntervalIntegrable
        (fun s ↦ ((K / ‖ρ‖) * ((K * Real.exp (K * M₁)) / ‖ρ‖)) * |q s|) volume 0 x :=
      (hint_abs.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2))).const_mul _
    have hstep_le : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
        (q s : ℂ) * sinSol q ρ s‖ ≤ C₂ / ‖ρ‖ ^ 2 := by
      calc ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
              (q s : ℂ) * sinSol q ρ s‖
          ≤ ∫ s in (0 : ℝ)..x, ((K / ‖ρ‖) * ((K * Real.exp (K * M₁)) / ‖ρ‖)) * |q s| := by
            refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ hg_int
            filter_upwards with s hs
            have hsIcc : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
            have hsL : s ∈ Icc 0 L := ⟨hsIcc.1, hsIcc.2.trans hx.2⟩
            have hk := norm_sub_mul_sphericalBesselJ_zero_le_div_norm hL hx hsIcc hρ_im hρ0
            have hy := norm_sinSol_le_strip hL hq hρ_im hρ1 hsL
            have hK_div_nn : 0 ≤ K / ‖ρ‖ := by positivity
            calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
                    (q s : ℂ) * sinSol q ρ s‖
                = ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s))‖ *
                    ‖(q s : ℂ)‖ * ‖sinSol q ρ s‖ := by simp only [norm_mul]
              _ ≤ (K / ‖ρ‖) * |q s| * ((K * Real.exp (K * M₁)) / ‖ρ‖) := by
                  rw [Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hy
                    (norm_nonneg _) (mul_nonneg hK_div_nn (abs_nonneg _))
              _ = ((K / ‖ρ‖) * ((K * Real.exp (K * M₁)) / ‖ρ‖)) * |q s| := by ring
        _ = ((K / ‖ρ‖) * ((K * Real.exp (K * M₁)) / ‖ρ‖)) * ∫ s in (0 : ℝ)..x, |q s| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((K / ‖ρ‖) * ((K * Real.exp (K * M₁)) / ‖ρ‖)) * M₁ := by
            have : 0 ≤ (K / ‖ρ‖) * ((K * Real.exp (K * M₁)) / ‖ρ‖) := by positivity
            gcongr
        _ = C₂ / ‖ρ‖ ^ 2 := by dsimp [C₂]; ring
    have hρ_pos : 0 < ‖ρ‖ := by linarith
    calc ‖ρ‖ * ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
            (q s : ℂ) * sinSol q ρ s‖
        ≤ ‖ρ‖ * (C₂ / ‖ρ‖ ^ 2) := mul_le_mul_of_nonneg_left hstep_le hρ_pos.le
      _ = C₂ / ‖ρ‖ := by field_simp [hρ_pos.ne']
      _ ≤ C / ‖ρ‖ := by
          have hC₂_le : C₂ ≤ C := by dsimp [C]; linarith
          gcongr

end SturmLiouville
