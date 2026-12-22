module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.InghamFamilyBounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Ingham Zero-Density Estimate via the Fourth Moment of Dirichlet $L$-Functions

This module establishes the unconditional reduction from an $L$-function fourth-moment hypothesis
to Ingham's zero-density estimate for complex Dirichlet characters modulo $l \ge 1$.
Specifically, assuming that for every $\varepsilon' > 0$ there exists $C_4 > 0$ such that
\[
  \sum_{\chi \bmod l} \int_{-T}^T \bigl|L(1/2 + i t, \chi)\bigr|^4 \, \mathrm{d}t
  \le C_4 (l T)^{1 + \varepsilon'}
\]
for all $l \ge 1$ and $T \ge 1$, it follows that for every $\varepsilon > 0$ there exists $C > 0$
such that for all $l \ge 1$, $1 / 2 \le \sigma \le 1$, and $T \ge 1$,
\[
  \sum_{\chi \bmod l} N(\sigma, T, \chi) \le C (l T)^{\frac{3 - 3\sigma}{2 - \sigma} + \varepsilon}.
\]

The proof combines the `1`-separated zero-family bound
`DirichletCharacter.ingham_one_separated_family_bound` of
`PaperLib.NumberTheory.LFunctions.InghamFamilyBounds` with boundary reductions near
$\sigma = 1/2$ and $\sigma = 1$, a principal-character low-height strip estimate, and a
unit-bucket representative extraction modulo $3$.

## Main declarations

- `DirichletCharacter.zeroDensityOrder_one_eq_zetaZeroOrder`: equality of `zeroDensityOrder 1 ρ`
  and `RiemannZeta.zetaZeroOrder ρ` throughout the open critical strip `0 < ρ.re < 1`.
- `DirichletCharacter.exists_zeroDensitySum_ingham_of_fourthMoment`: Ingham's zero-density bound
  deduced from the character-averaged fourth moment on the critical line.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset
open scoped Topology

namespace DirichletCharacter

/-- Logarithmic absorption into arbitrarily small positive powers for `x ≥ 1`. -/
private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have h := Real.log_le_rpow_div (by linarith : 0 ≤ x) hε
  simpa only [div_eq_inv_mul] using h

/-- Lower bound `1 / 2 ≤ Real.log 2` via `Real.add_one_le_exp (-1 / 2)`. -/
private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by ring, Real.exp_neg]
    calc (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 2 := by norm_num
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

/-- Boundary exponent bound near `σ = 1 / 2`: if `1 / 2 ≤ σ ≤ 1 / 2 + min (1 / 8) (ε / 8)` with
`0 < ε`, then `1 + ε / 2 ≤ (3 - 3 * σ) / (2 - σ) + ε`. -/
private lemma one_add_half_eps_le_ingham_exp {σ ε : ℝ} (hε : 0 < ε) (_hlo : 1 / 2 ≤ σ)
    (hhi : σ ≤ 1 / 2 + min (1 / 8) (ε / 8)) :
    1 + ε / 2 ≤ (3 - 3 * σ) / (2 - σ) + ε := by
  have hδ1 : σ ≤ 5 / 8 := by linarith [min_le_left (1 / 8 : ℝ) (ε / 8)]
  have hδε : σ ≤ 1 / 2 + ε / 8 := by linarith [min_le_right (1 / 8 : ℝ) (ε / 8)]
  have hden : (1 : ℝ) ≤ 2 - σ := by linarith
  have hnum : (2 * σ - 1) / (2 - σ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hid : 1 - (3 - 3 * σ) / (2 - σ) = (2 * σ - 1) / (2 - σ) := by
    field_simp [show (2 - σ) ≠ 0 by linarith]; ring
  linarith

/-- Throughout the open critical strip `0 < ρ.re < 1`, `zeroDensityOrder 1 ρ` coincides with
`RiemannZeta.zetaZeroOrder ρ`. -/
theorem zeroDensityOrder_one_eq_zetaZeroOrder (l : ℕ) [NeZero l] {ρ : ℂ}
    (hlo : 0 < ρ.re) (hhi : ρ.re < 1) :
    zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ = RiemannZeta.zetaZeroOrder ρ := by
  have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hhi
  have hchg : zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ =
      zeroDensityOrder (1 : DirichletCharacter ℂ 1) ρ := by
    rw [← changeLevel_one (one_dvd l), zeroDensityOrder_changeLevel (one_dvd l) _ hlo]
  have hmod1 : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta := LFunction_modOne_eq
  have hord_zeta : zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ =
      analyticOrderNatAt riemannZeta ρ := by
    rw [hchg, zeroDensityOrder_eq_analyticOrderNatAt_LFunction _ hlo hhi, hmod1]
  have hev : riemannZeta₁ =ᶠ[𝓝 ρ] (fun z : ℂ ↦ z - 1) * riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
    simp only [Pi.mul_apply]
    rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
  have hζ_an : AnalyticAt ℂ riemannZeta ρ :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) ρ hρ1
  have hord_eq : analyticOrderAt riemannZeta ρ = analyticOrderAt riemannZeta₁ ρ := by
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul hlin_an hζ_an,
      hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add]
  have hm := RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq ρ
  rw [(RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicOrderAt_eq] at hm
  have henat : analyticOrderAt riemannZeta₁ ρ = (RiemannZeta.zetaZeroOrder ρ : ℕ∞) :=
    ENat.map_natCast_injective
      (hm.trans (ENat.map_natCast (Nat.cast : ℕ → ℤ) (RiemannZeta.zetaZeroOrder ρ)).symm)
  rw [hord_zeta, analyticOrderNatAt, hord_eq, henat, ENat.toNat_natCast]

/-- Unit-height multiplicity bound for critical-strip zeros grouped by `⌊ρ.im⌋ = k`. -/
private lemma exists_sum_zeroDensityOrder_floor_bucket_le :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) {σ T : ℝ} {S : Finset ℂ} (k : ℤ),
        0 < σ → 1 ≤ T →
        (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ ⌊ρ.im⌋ = k) →
        S.Nonempty →
        ((∑ ρ ∈ S, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤ C_u * Real.log ((l : ℝ) * (T + 4)) := by
  obtain ⟨C_dir, hC_dir, hdir⟩ := exists_dirichletZeroCount_unit_band_le
  obtain ⟨C_ζ, hC_ζ, hζ⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨max (2 * C_dir) C_ζ, by positivity, ?_⟩
  intro l _ χ σ T S k hσ hT hS_cond hS_ne
  obtain ⟨ρ₀, hρ₀⟩ := hS_ne
  obtain ⟨_, _, _, hρ₀_im, hρ₀_k⟩ := hS_cond ρ₀ hρ₀
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  have hk_lo0 : (k : ℝ) ≤ ρ₀.im := hρ₀_k ▸ Int.floor_le ρ₀.im
  have hk_hi0 : ρ₀.im < (k : ℝ) + 1 := hρ₀_k ▸ Int.lt_floor_add_one ρ₀.im
  have hk_abs : |(k : ℝ)| ≤ T + 1 := by
    have := abs_le.mp hρ₀_im
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog_ge : Real.log 2 ≤ Real.log ((l : ℝ) * (T + 4)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := (Real.log_pos one_lt_two).le.trans hlog_ge
  by_cases hχ : χ = 1
  · subst hχ
    have hsub : S ⊆ RiemannZeta.zetaZerosInClosedBall
        ((2 : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I) 4 := by
      intro ρ hρ
      obtain ⟨hL, hre_lo, hre_hi, _, hρ_k⟩ := hS_cond ρ hρ
      have h0 : 0 < ρ.re := hσ.trans_le hre_lo
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre_hi
      have hζ_zero : riemannZeta ρ = 0 := by
        rw [← changeLevel_one (one_dvd l)] at hL
        rw [← LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
        exact (LFunction_changeLevel_eq_zero_iff (1 : DirichletCharacter ℂ 1) (one_dvd l)
          h0.ne' (.inr hρ1)).mp hL
      refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hre : |(ρ - ((2 : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I)).re| ≤ 2 := by
          simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hk_lo : (k : ℝ) ≤ ρ.im := hρ_k ▸ Int.floor_le ρ.im
        have hk_hi : ρ.im < (k : ℝ) + 1 := hρ_k ▸ Int.lt_floor_add_one ρ.im
        have him : |(ρ - ((2 : ℂ) + (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      · exact (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ_zero
    have hsum_eq : ∑ ρ ∈ S, zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ =
        ∑ ρ ∈ S, RiemannZeta.zetaZeroOrder ρ :=
      Finset.sum_congr rfl fun ρ hρ ↦ by
        obtain ⟨_, hre_lo, hre_hi, _, _⟩ := hS_cond ρ hρ
        exact zeroDensityOrder_one_eq_zetaZeroOrder l (hσ.trans_le hre_lo) hre_hi
    have hsum_le : ((∑ ρ ∈ S, zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ : ℕ) : ℝ) ≤
        C_ζ * Real.log (|(k : ℝ) + 1 / 2| + 2) := by
      rw [hsum_eq]
      exact (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hsub)).trans
        (hζ ((k : ℝ) + 1 / 2))
    have harg_le : |(k : ℝ) + 1 / 2| + 2 ≤ (l : ℝ) * (T + 4) := by
      have h1 : |(k : ℝ) + 1 / 2| ≤ |(k : ℝ)| + 1 / 2 := (abs_add_le _ _).trans (by norm_num)
      nlinarith
    calc ((∑ ρ ∈ S, zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ : ℕ) : ℝ)
        ≤ C_ζ * Real.log (|(k : ℝ) + 1 / 2| + 2) := hsum_le
      _ ≤ C_ζ * Real.log ((l : ℝ) * (T + 4)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le) hC_ζ.le
      _ ≤ max (2 * C_dir) C_ζ * Real.log ((l : ℝ) * (T + 4)) := by
          gcongr; exact le_max_right _ _
  · let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    set q₀ : ℕ := χ.conductor
    set χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hχ₀_prim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ <| by
      rw [← χ.changeLevel_primitiveCharacter]
      exact (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h1
    have hq₀_le : (q₀ : ℝ) ≤ (l : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos l) χ.conductor_dvd_level)
    have hsub : S ⊆ dirichletZeroFinset χ₀ ((k : ℝ) - 1) ((k : ℝ) + 1) := by
      intro ρ hρ
      obtain ⟨hL, hre_lo, hre_hi, _, hρ_k⟩ := hS_cond ρ hρ
      have h0 : 0 < ρ.re := hσ.trans_le hre_lo
      have hL₀ : χ₀.LFunction ρ = 0 := by
        rw [← χ.changeLevel_primitiveCharacter] at hL
        exact (LFunction_changeLevel_eq_zero_iff χ₀ χ.conductor_dvd_level h0.ne'
          (.inl hχ₀_ne)).mp hL
      have hk_lo : (k : ℝ) ≤ ρ.im := hρ_k ▸ Int.floor_le ρ.im
      have hk_hi : ρ.im < (k : ℝ) + 1 := hρ_k ▸ Int.lt_floor_add_one ρ.im
      exact (mem_dirichletZeroFinset hχ₀_ne).mpr ⟨hL₀, h0, hre_hi, by linarith, by linarith⟩
    have hsum_eq : ∑ ρ ∈ S, zeroDensityOrder χ ρ = ∑ ρ ∈ S, dirichletZeroOrder χ₀ ρ :=
      Finset.sum_congr rfl fun ρ hρ ↦ by
        have h0 : 0 < ρ.re := hσ.trans_le (hS_cond ρ hρ).2.1
        calc zeroDensityOrder χ ρ
            = zeroDensityOrder (changeLevel χ.conductor_dvd_level χ₀) ρ := by
              rw [χ.changeLevel_primitiveCharacter]
          _ = zeroDensityOrder χ₀ ρ := zeroDensityOrder_changeLevel χ.conductor_dvd_level χ₀ h0
          _ = dirichletZeroOrder χ₀ ρ := zeroDensityOrder_of_ne_one hχ₀_ne ρ
    have hcnt : ((∑ ρ ∈ S, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤
        C_dir * Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4)) := by
      rw [hsum_eq]
      have hle : ∑ ρ ∈ S, dirichletZeroOrder χ₀ ρ ≤
          dirichletZeroCount χ₀ ((k : ℝ) - 1) ((k : ℝ) + 1) := by
        rw [dirichletZeroCount_def]
        exact Finset.sum_le_sum_of_subset hsub
      exact (Nat.cast_le.mpr hle).trans (hdir χ₀ hχ₀_prim hχ₀_ne (k : ℝ))
    have hlog_bd : Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4)) ≤ 2 * Real.log ((l : ℝ) * (T + 4)) := by
      have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₀)
      have hmul : (q₀ : ℝ) * (|(k : ℝ)| + 4) ≤ 2 * ((l : ℝ) * (T + 4)) := by
        have h5 : |(k : ℝ)| + 4 ≤ 2 * (T + 4) := by linarith
        calc (q₀ : ℝ) * (|(k : ℝ)| + 4) ≤ (l : ℝ) * (2 * (T + 4)) :=
              mul_le_mul hq₀_le h5 (by positivity) (by positivity)
          _ = 2 * ((l : ℝ) * (T + 4)) := by ring
      calc Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4))
          ≤ Real.log (2 * ((l : ℝ) * (T + 4))) := Real.log_le_log (by positivity) hmul
        _ = Real.log 2 + Real.log ((l : ℝ) * (T + 4)) :=
            Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log ((l : ℝ) * (T + 4)) := by linarith
    calc ((∑ ρ ∈ S, zeroDensityOrder χ ρ : ℕ) : ℝ)
        ≤ C_dir * Real.log ((q₀ : ℝ) * (|(k : ℝ)| + 4)) := hcnt
      _ ≤ C_dir * (2 * Real.log ((l : ℝ) * (T + 4))) := by gcongr
      _ = (2 * C_dir) * Real.log ((l : ℝ) * (T + 4)) := by ring
      _ ≤ max (2 * C_dir) C_ζ * Real.log ((l : ℝ) * (T + 4)) := by
          gcongr; exact le_max_left _ _

/-- **Ingham zero-density reduction from the fourth moment**: assuming the character-averaged
fourth-moment bound `∑_{χ mod l} ∫_{-T}^{T} |L(1/2 + i t, χ)|^4 dt ≪_{ε'} (l T)^{1 + ε'}` for
every `ε' > 0`, the total multiplicity-weighted zero-density sum satisfies
`∑_{χ mod l} N(σ, T, χ) ≪_ε (l T)^{(3 - 3σ)/(2 - σ) + ε}` for all `l ≥ 1`, `1/2 ≤ σ ≤ 1`,
and `T ≥ 1`. -/
theorem exists_zeroDensitySum_ingham_of_fourthMoment {ε : ℝ} (hε : 0 < ε)
    (h4 : ∀ ε' : ℝ, 0 < ε' → ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (l : ℕ) [NeZero l] (T : ℝ), 1 ≤ T →
        ∑ χ : DirichletCharacter ℂ l,
          ∫ t in (-T)..T, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 ≤
            C₄ * ((l : ℝ) * T) ^ (1 + ε')) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (σ T : ℝ),
      1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
        DirichletCharacter.zeroDensitySum l σ T ≤
          C * ((l : ℝ) * T) ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
  classical
  let δ₀ : ℝ := min (1 / 8) (ε / 8)
  obtain ⟨C_sep, Q₁, hC_sep, hQ₁4, hsep_bd⟩ := ingham_one_separated_family_bound hε h4
  obtain ⟨C_u, hC_u, hu_bd⟩ := exists_sum_zeroDensityOrder_floor_bucket_le
  obtain ⟨C_half, hC_half, hhalf_bd⟩ :=
    exists_zeroDensitySum_half_rpow_le (ε := ε / 2) (by linarith)
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_zeroDensitySum_le_log
  obtain ⟨C_one, hC_one, hone_bd⟩ := exists_zeroDensityCount_le_log
  let C_low : ℝ := C_one * 216 * ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε
  let C_main : ℝ := 3 * C_u * (Real.log 5 + (ε / 2 : ℝ)⁻¹) * C_sep
  let C_small : ℝ := C_log * Q₁ * Real.log (5 * Q₁)
  let C : ℝ := C_half + C_small + C_low + C_main
  have hC_pos : 0 < C := by
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlog5Q : 0 < Real.log (5 * Q₁) := Real.log_pos (by linarith)
    positivity
  refine ⟨C, hC_pos, fun l _ σ T hσ_lo hσ_hi hT ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
  set Q : ℝ := (l : ℝ) * T
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hexp_nn : 0 ≤ (3 - 3 * σ) / (2 - σ) + ε := by
    have hden : 0 < 2 - σ := by linarith
    have hnum : 0 ≤ (3 - 3 * σ) / (2 - σ) := div_nonneg (by linarith) hden.le
    linarith
  have hQ_pow_ge1 : 1 ≤ Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := Real.one_le_rpow hQ1 hexp_nn
  rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt
  · rw [zeroDensitySum_one_eq_zero]
    positivity
  by_cases hσ_near : σ ≤ 1 / 2 + δ₀
  · have hanti := zeroDensitySum_anti_sigma l (T := T) hσ_lo
    have hhalf := hhalf_bd l T hT
    have hexp_le : 1 + ε / 2 ≤ (3 - 3 * σ) / (2 - σ) + ε :=
      one_add_half_eps_le_ingham_exp hε hσ_lo hσ_near
    have hQ_le : Q ^ (1 + ε / 2) ≤ Q ^ ((3 - 3 * σ) / (2 - σ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 hexp_le
    calc zeroDensitySum l σ T ≤ zeroDensitySum l (1 / 2) T := hanti
      _ ≤ C_half * Q ^ (1 + ε / 2) := hhalf
      _ ≤ C_half * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by gcongr
      _ ≤ C * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
          have hlog5Q : 0 < Real.log (5 * Q₁) := Real.log_pos (by linarith)
          dsimp only [C]; linarith [show 0 < C_small + C_low + C_main by positivity]
  have hσ_mid : 1 / 2 + δ₀ ≤ σ := le_of_not_ge hσ_near
  by_cases hQ_small : Q < Q₁
  · have hsum := hlog_bd l σ T (by linarith) hT
    have h5Q : (l : ℝ) * (T + 4) ≤ 5 * Q₁ := by dsimp only [Q] at hQ_small ⊢; nlinarith
    have hlog5Q : Real.log ((l : ℝ) * (T + 4)) ≤ Real.log (5 * Q₁) :=
      Real.log_le_log (by positivity) h5Q
    have hQ_le : (l : ℝ) * T ≤ Q₁ := by dsimp only [Q] at hQ_small; exact hQ_small.le
    have hlog5Q_pos : 0 < Real.log (5 * Q₁) := Real.log_pos (by linarith)
    have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    calc zeroDensitySum l σ T
        ≤ C_log * (l : ℝ) * T * Real.log ((l : ℝ) * (T + 4)) := hsum
      _ = C_log * ((l : ℝ) * T) * Real.log ((l : ℝ) * (T + 4)) := by ring
      _ ≤ C_log * Q₁ * Real.log (5 * Q₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ_le hC_log.le) hlog5Q hlog_nn
            (mul_nonneg hC_log.le (by positivity))
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_small * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) :=
          mul_le_mul_of_nonneg_left hQ_pow_ge1 (by dsimp only [C_small]; positivity)
      _ ≤ C * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
          dsimp only [C]; linarith [show 0 < C_half + C_low + C_main by positivity]
  have hQQ₁ : Q₁ ≤ Q := le_of_not_gt hQ_small
  have hQ4 : 4 ≤ Q := hQ₁4.trans hQQ₁
  let L₀ : ℝ := 2 * Real.log (2 * Q) + 4
  have hL₀_pos : 0 ≤ L₀ := by
    have := Real.log_nonneg (by linarith : 1 ≤ 2 * Q)
    dsimp only [L₀]; linarith
  have hlog2Q_ge1 : 1 ≤ Real.log (2 * Q) := by
    have h8 : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * Q := by norm_num; linarith
    have hlog := Real.log_le_log (by positivity) h8
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith [one_half_le_log_two]
  let S : DirichletCharacter ℂ l → Finset ℂ := fun χ ↦
    (zeroDensityFinset χ σ T).filter (fun ρ ↦ χ ≠ 1 ∨ L₀ ≤ |ρ.im|)
  have hlow_term : (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) ≤
      C_low * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
    have hchg := zeroDensityCount_changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) σ L₀
    rw [changeLevel_one] at hchg
    have h1 := hone_bd (1 : DirichletCharacter ℂ 1) σ L₀ (by linarith) hL₀_pos
    rw [← hchg] at h1
    have hL₀1 : L₀ + 1 ≤ 12 * Real.log (2 * Q) := by dsimp only [L₀]; linarith
    have hL₀4 : Real.log ((1 : ℕ) * (L₀ + 4)) ≤ 18 * Real.log (2 * Q) := by
      have hlog_le : Real.log ((1 : ℕ) * (L₀ + 4)) ≤ (L₀ + 4) - 1 := by
        simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < ((1 : ℕ) : ℝ) * (L₀ + 4))
      dsimp only [L₀] at hlog_le ⊢
      linarith
    have hlog2 : (Real.log (2 * Q)) ^ 2 ≤ ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε * Q ^ ε := by
      have hlog1 := log_le_inv_mul_rpow (by linarith : 1 ≤ 2 * Q) (by linarith : 0 < ε / 2)
      have hsq := pow_le_pow_left₀ (by linarith) hlog1 2
      have hpow2 : ((2 * Q) ^ (ε / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ ε * Q ^ ε := by
        rw [← Real.rpow_natCast ((2 * Q) ^ (ε / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith),
          show (ε / 2 : ℝ) * (2 : ℕ) = ε by push_cast; ring,
          Real.mul_rpow (by norm_num) (by linarith)]
      calc (Real.log (2 * Q)) ^ 2 ≤ ((ε / 2 : ℝ)⁻¹) ^ 2 * ((2 * Q) ^ (ε / 2 : ℝ)) ^ 2 := by
            rwa [mul_pow] at hsq
        _ = ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε * Q ^ ε := by rw [hpow2]; ring
    have hQε : Q ^ ε ≤ Q ^ ((3 - 3 * σ) / (2 - σ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by
        have hden : 0 < 2 - σ := by linarith
        linarith [div_nonneg (by linarith : 0 ≤ 3 - 3 * σ) hden.le])
    have hlog_prod : (L₀ + 1) * Real.log (((1 : ℕ) : ℝ) * (L₀ + 4)) ≤
        216 * ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
      have hlog_nn4 : 0 ≤ Real.log (((1 : ℕ) : ℝ) * (L₀ + 4)) := by
        refine Real.log_nonneg ?_
        norm_num; dsimp only [L₀]; linarith
      calc (L₀ + 1) * Real.log (((1 : ℕ) : ℝ) * (L₀ + 4))
          ≤ (12 * Real.log (2 * Q)) * (18 * Real.log (2 * Q)) := by gcongr
        _ = 216 * (Real.log (2 * Q)) ^ 2 := by ring
        _ ≤ 216 * (((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε * Q ^ ε) := by gcongr
        _ = 216 * ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε * Q ^ ε := by ring
        _ ≤ 216 * ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) :=
            mul_le_mul_of_nonneg_left hQε (by positivity)
    calc (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ)
        ≤ C_one * (L₀ + 1) * Real.log (((1 : ℕ) : ℝ) * (L₀ + 4)) := h1
      _ = C_one * ((L₀ + 1) * Real.log (((1 : ℕ) : ℝ) * (L₀ + 4))) := by ring
      _ ≤ C_one * (216 * ((ε / 2 : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ ε *
            Q ^ ((3 - 3 * σ) / (2 - σ) + ε)) := by gcongr
      _ = C_low * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by dsimp only [C_low]; ring
  have hsum_split : zeroDensitySum l σ T ≤
      (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) +
        ∑ χ : DirichletCharacter ℂ l, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) := by
    have h_each : ∀ χ : DirichletCharacter ℂ l,
        (zeroDensityCount χ σ T : ℝ) ≤
          (if χ = 1 then (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) else 0) +
            ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) := fun χ ↦ by
      by_cases hχ : χ = 1
      · subst hχ
        simp only [↓reduceIte]
        have hsub : zeroDensityFinset (1 : DirichletCharacter ℂ l) σ T ⊆
            zeroDensityFinset (1 : DirichletCharacter ℂ l) σ L₀ ∪
              S (1 : DirichletCharacter ℂ l) := fun ρ hρ ↦ by
          by_cases him : L₀ ≤ |ρ.im|
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, Or.inr him⟩)
          · obtain ⟨hL, h0, h1, hre, _⟩ := mem_zeroDensityFinset.mp hρ
            exact Finset.mem_union_left _
              (mem_zeroDensityFinset.mpr ⟨hL, h0, h1, hre, (not_le.mp him).le⟩)
        have hnat : zeroDensityCount (1 : DirichletCharacter ℂ l) σ T ≤
            zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ +
              ∑ ρ ∈ S (1 : DirichletCharacter ℂ l),
                zeroDensityOrder (1 : DirichletCharacter ℂ l) ρ := by
          rw [zeroDensityCount_def, zeroDensityCount_def]
          have h1 := Finset.sum_le_sum_of_subset
            (f := zeroDensityOrder (1 : DirichletCharacter ℂ l)) hsub
          have h2 := Finset.sum_union_inter
            (s₁ := zeroDensityFinset (1 : DirichletCharacter ℂ l) σ L₀)
            (s₂ := S (1 : DirichletCharacter ℂ l))
            (f := zeroDensityOrder (1 : DirichletCharacter ℂ l))
          omega
        exact_mod_cast hnat
      · simp only [hχ, ↓reduceIte, zero_add]
        have hSeq : S χ = zeroDensityFinset χ σ T := by
          ext ρ; simp [S, hχ]
        rw [zeroDensityCount_def, hSeq]
    calc zeroDensitySum l σ T
        = ∑ χ : DirichletCharacter ℂ l, (zeroDensityCount χ σ T : ℝ) := zeroDensitySum_def l σ T
      _ ≤ ∑ χ : DirichletCharacter ℂ l,
            ((if χ = 1 then (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) else 0) +
              ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun χ _ ↦ h_each χ
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  let Kset : DirichletCharacter ℂ l → Finset ℤ := fun χ ↦ (S χ).image (fun ρ ↦ ⌊ρ.im⌋)
  let B : DirichletCharacter ℂ l → ℤ → Finset ℂ := fun χ k ↦ (S χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k)
  let rep : DirichletCharacter ℂ l → ℤ → ℂ := fun χ k ↦
    if h : (B χ k).Nonempty then h.choose else 0
  have hrep_mem : ∀ χ k, k ∈ Kset χ → rep χ k ∈ B χ k := fun χ k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨ρ, hρ, hρ_eq⟩
    have hne : (B χ k).Nonempty := ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hρ_eq⟩⟩
    dsimp only [rep]
    split_ifs
    exact hne.choose_spec
  let R_mod : ℤ → DirichletCharacter ℂ l → Finset ℂ := fun r χ ↦
    ((Kset χ).filter (fun k ↦ k % 3 = r)).image (rep χ)
  have hS_part : ∀ χ : DirichletCharacter ℂ l,
      ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤
        C_u * Real.log ((l : ℝ) * (T + 4)) *
          ∑ r ∈ ({0, 1, 2} : Finset ℤ), ((R_mod r χ).card : ℝ) := by
    intro χ
    have hdisj_k : (Kset χ : Set ℤ).PairwiseDisjoint (B χ) := fun k₁ _ k₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbiUnion_k : (Kset χ).biUnion (B χ) = S χ := by
      ext ρ
      simp only [Kset, B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hρS, _⟩; exact hρS
      · intro hρS; exact ⟨⌊ρ.im⌋, ⟨ρ, hρS, rfl⟩, hρS, rfl⟩
    have hsum_k : ∑ ρ ∈ S χ, zeroDensityOrder χ ρ =
        ∑ k ∈ Kset χ, ∑ ρ ∈ B χ k, zeroDensityOrder χ ρ := by
      rw [← hbiUnion_k, Finset.sum_biUnion hdisj_k]
    have hK_part : Kset χ = ({0, 1, 2} : Finset ℤ).biUnion
        fun r ↦ (Kset χ).filter (fun k ↦ k % 3 = r) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hk
        have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
        have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
        refine ⟨k % 3, by omega, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    have hdisj_r : (({0, 1, 2} : Finset ℤ) : Set ℤ).PairwiseDisjoint
        fun r ↦ (Kset χ).filter (fun k ↦ k % 3 = r) := fun r₁ _ r₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hbucket_bd : ∀ k ∈ Kset χ,
        ((∑ ρ ∈ B χ k, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤ C_u * Real.log ((l : ℝ) * (T + 4)) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ρ₀, hρ₀, hρ₀_k⟩
      refine hu_bd χ (σ := σ) (T := T) k (by linarith only [hσ_lo]) hT (fun ρ hρ ↦ ?_)
        ⟨ρ₀, Finset.mem_filter.mpr ⟨hρ₀, hρ₀_k⟩⟩
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hρk⟩
      obtain ⟨hL, _, h1, hre, him⟩ := mem_zeroDensityFinset.mp (Finset.mem_filter.mp hρS).1
      exact ⟨hL, hre, h1, him, hρk⟩
    have hcard_eq : ∀ r : ℤ,
        ((R_mod r χ).card : ℝ) = (((Kset χ).filter (fun k ↦ k % 3 = r)).card : ℝ) := by
      intro r
      have hinj : Set.InjOn (rep χ) ↑((Kset χ).filter (fun k ↦ k % 3 = r)) := by
        intro k₁ hk₁ k₂ hk₂ heq
        have h1 : rep χ k₁ ∈ B χ k₁ := hrep_mem χ k₁ (Finset.mem_filter.mp hk₁).1
        have h2 : rep χ k₂ ∈ B χ k₂ := hrep_mem χ k₂ (Finset.mem_filter.mp hk₂).1
        rw [heq] at h1
        exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      dsimp only [R_mod]
      rw [Finset.card_image_of_injOn hinj]
    have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    calc ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ)
        = ∑ k ∈ Kset χ, ((∑ ρ ∈ B χ k, zeroDensityOrder χ ρ : ℕ) : ℝ) := by
          rw [hsum_k, Nat.cast_sum]
      _ ≤ ∑ _k ∈ Kset χ, (C_u * Real.log ((l : ℝ) * (T + 4))) := Finset.sum_le_sum hbucket_bd
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) * ((Kset χ).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), (((Kset χ).filter (fun k ↦ k % 3 = r)).card : ℝ) := by
          congr 1
          conv_lhs => rw [hK_part, Finset.card_biUnion hdisj_r, Nat.cast_sum]
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), ((R_mod r χ).card : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ (hcard_eq r).symm
  have hR_mod_bd : ∀ r ∈ ({0, 1, 2} : Finset ℤ),
      ∑ χ : DirichletCharacter ℂ l, ((R_mod r χ).card : ℝ) ≤
        C_sep * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
    intro r _
    refine hsep_bd (R_mod r) hT hQQ₁ hσ_mid hσ_lt ?_ ?_
    · intro χ ρ hρ
      rcases Finset.mem_image.mp hρ with ⟨k, hk_f, rfl⟩
      have hmem : rep χ k ∈ B χ k := hrep_mem χ k (Finset.mem_filter.mp hk_f).1
      have hρS := (Finset.mem_filter.mp hmem).1
      obtain ⟨hρF, hcond⟩ := Finset.mem_filter.mp hρS
      obtain ⟨hL, _, h1, hre, him⟩ := mem_zeroDensityFinset.mp hρF
      exact ⟨hre, h1, him, hL, hcond⟩
    · intro χ ρ₁ hρ₁ ρ₂ hρ₂ hne
      rcases Finset.mem_image.mp hρ₁ with ⟨k₁, hk₁_f, rfl⟩
      rcases Finset.mem_image.mp hρ₂ with ⟨k₂, hk₂_f, rfl⟩
      have hne_k : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
      have hm₁ : rep χ k₁ ∈ B χ k₁ := hrep_mem χ k₁ (Finset.mem_filter.mp hk₁_f).1
      have hm₂ : rep χ k₂ ∈ B χ k₂ := hrep_mem χ k₂ (Finset.mem_filter.mp hk₂_f).1
      have hk₁_r : k₁ % 3 = r := (Finset.mem_filter.mp hk₁_f).2
      have hk₂_r : k₂ % 3 = r := (Finset.mem_filter.mp hk₂_f).2
      have hfl₁ : ⌊(rep χ k₁).im⌋ = k₁ := (Finset.mem_filter.mp hm₁).2
      have hfl₂ : ⌊(rep χ k₂).im⌋ = k₂ := (Finset.mem_filter.mp hm₂).2
      have hlo₁ : (k₁ : ℝ) ≤ (rep χ k₁).im := by
        have h := Int.floor_le (rep χ k₁).im
        rwa [hfl₁] at h
      have hhi₁ : (rep χ k₁).im < (k₁ : ℝ) + 1 := by
        have h := Int.lt_floor_add_one (rep χ k₁).im
        rwa [hfl₁] at h
      have hlo₂ : (k₂ : ℝ) ≤ (rep χ k₂).im := by
        have h := Int.floor_le (rep χ k₂).im
        rwa [hfl₂] at h
      have hhi₂ : (rep χ k₂).im < (k₂ : ℝ) + 1 := by
        have h := Int.lt_floor_add_one (rep χ k₂).im
        rwa [hfl₂] at h
      have hk_diff : k₁ + 3 ≤ k₂ ∨ k₂ + 3 ≤ k₁ := by omega
      rcases hk_diff with h | h
      · have hle : (k₁ : ℝ) + 3 ≤ (k₂ : ℝ) := by exact_mod_cast h
        exact le_abs.mpr (Or.inr (by linarith only [hlo₂, hhi₁, hle]))
      · have hle : (k₂ : ℝ) + 3 ≤ (k₁ : ℝ) := by exact_mod_cast h
        exact le_abs.mpr (Or.inl (by linarith only [hlo₁, hhi₂, hle]))
  have hlog_Q : Real.log ((l : ℝ) * (T + 4)) ≤ (Real.log 5 + (ε / 2 : ℝ)⁻¹) * Q ^ (ε / 2) := by
    have h5 : (l : ℝ) * (T + 4) ≤ 5 * Q := by dsimp only [Q]; nlinarith
    have hlog1 : Real.log ((l : ℝ) * (T + 4)) ≤ Real.log 5 + Real.log Q := by
      calc Real.log ((l : ℝ) * (T + 4)) ≤ Real.log (5 * Q) := Real.log_le_log (by positivity) h5
        _ = Real.log 5 + Real.log Q := Real.log_mul (by norm_num) (by linarith)
    have hlog2 := log_le_inv_mul_rpow hQ1 (by linarith : 0 < ε / 2)
    have hQge : 1 ≤ Q ^ (ε / 2) := Real.one_le_rpow hQ1 (by linarith)
    have hlog5_nn : 0 ≤ Real.log 5 := (Real.log_pos (by norm_num)).le
    calc Real.log ((l : ℝ) * (T + 4))
        ≤ Real.log 5 * Q ^ (ε / 2) + (ε / 2 : ℝ)⁻¹ * Q ^ (ε / 2) := by nlinarith
      _ = (Real.log 5 + (ε / 2 : ℝ)⁻¹) * Q ^ (ε / 2) := by ring
  have hmain_term :
      ∑ χ : DirichletCharacter ℂ l, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) ≤
        C_main * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
    have hlog_nn : 0 ≤ Real.log ((l : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    have hpow_tot : Q ^ (ε / 2) * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) =
        Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    calc ∑ χ : DirichletCharacter ℂ l, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ)
        ≤ ∑ χ : DirichletCharacter ℂ l, C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), ((R_mod r χ).card : ℝ) :=
          Finset.sum_le_sum fun χ _ ↦ hS_part χ
      _ = C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ r ∈ ({0, 1, 2} : Finset ℤ), ∑ χ : DirichletCharacter ℂ l, ((R_mod r χ).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ C_u * Real.log ((l : ℝ) * (T + 4)) *
            ∑ _r ∈ ({0, 1, 2} : Finset ℤ), C_sep * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2) := by
          gcongr with r hr
          exact hR_mod_bd r hr
      _ = 3 * C_u * Real.log ((l : ℝ) * (T + 4)) *
            (C_sep * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by
          have hcard3 : ({0, 1, 2} : Finset ℤ).card = 3 := by decide
          rw [Finset.sum_const, hcard3, nsmul_eq_mul]; ring
      _ ≤ 3 * C_u * ((Real.log 5 + (ε / 2 : ℝ)⁻¹) * Q ^ (ε / 2)) *
            (C_sep * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by gcongr
      _ = C_main * (Q ^ (ε / 2) * Q ^ ((3 - 3 * σ) / (2 - σ) + ε / 2)) := by
          dsimp only [C_main]; ring
      _ = C_main * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by rw [hpow_tot]
  calc zeroDensitySum l σ T
      ≤ (zeroDensityCount (1 : DirichletCharacter ℂ l) σ L₀ : ℝ) +
          ∑ χ : DirichletCharacter ℂ l, ((∑ ρ ∈ S χ, zeroDensityOrder χ ρ : ℕ) : ℝ) := hsum_split
    _ ≤ C_low * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) +
          C_main * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := add_le_add hlow_term hmain_term
    _ ≤ C * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by
        have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
        have hlog5Q : 0 < Real.log (5 * Q₁) := Real.log_pos (by linarith)
        have hnonneg : 0 ≤ (C_half + C_small) * Q ^ ((3 - 3 * σ) / (2 - σ) + ε) := by positivity
        dsimp only [C]; linarith

end DirichletCharacter
