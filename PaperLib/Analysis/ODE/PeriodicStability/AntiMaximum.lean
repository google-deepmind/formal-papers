module

public import PaperLib.Analysis.ODE.PeriodicStability.Disconjugacy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.ODE.Periodic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Damped Hill Periodic Anti-Maximum Principle and Sharpness Witnesses

This module proves the unique periodic solvability and strict positivity (anti-maximum principle)
for damped Hill equations `u''(t) + c u'(t) + m(t) u(t) = h(t)` with `0 < c`, `1 ≤ k`, and
`m ∈ Ω_{k, c}`:

## Main declarations

- `ODE.exists_pos_adjoint_green_sol`: positive `2π`-periodic adjoint Green's kernel `ψ` at anchor
  `t₀` for `u''(t) + c u'(t) + m(t) u(t) = h(t)`.
- `ODE.existsUnique_periodic_sol_and_pos_of_dampedTorres`: unique `2π`-periodic `C²` solution for
  every continuous `2π`-periodic forcing `h`, and strict positivity `∀ t, 0 < u t` whenever
  `h ≥ 0` and `∃ t, 0 < h t`.
- `ODE.witness_undamped_quarter_sin_two_zeros`: concrete boundary-sharpness witness
  `u(t) = sin(t / 2)` for `c = 0, m ≡ 1 / 4` having two zeros at `0` and `2π`.
- `ODE.witness_damped_eighth_schurCohn_and_pos`: concrete `[Nontrivial]` active-regime witness
  (`c = 1, m ≡ 1 / 8`, `h(t) = 1 + cos t`) satisfying `ODE.MemDampedTorresSet ⊤ 1 (fun _ ↦ 1 / 8)`,
  strict Schur–Cohn monodromy inequalities, and a strictly positive `2π`-periodic `C²` solution.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator Topology ContDiff

namespace ODE

section AntiMaximumAndWitnesses

private lemma eq_zero_of_adjoint_damped_hill_two_zeros {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    {m q ψ ψ' : ℝ → ℝ} (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m)
    (hq_cont : Continuous q) (hqm : ∀ t, q t ≤ m t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t, HasDerivAt ψ' (c * ψ' t - q t * ψ t) t)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hlen : t₂ - t₁ ≤ 2 * Real.pi)
    (hψ1 : ψ t₁ = 0) (hψ2 : ψ t₂ = 0) :
    ∀ t : ℝ, ψ t = 0 := by
  let z : ℝ → ℝ := fun t ↦ Real.exp (-(c / 2) * t) * ψ t
  have hz_deriv : ∀ t, HasDerivAt z
      (Real.exp (-(c / 2) * t) * (ψ' t - (c / 2) * ψ t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(c / 2) * s))
        (-(c / 2) * Real.exp (-(c / 2) * t)) t :=
      (((hasDerivAt_id' t).const_mul (-(c / 2))).exp).congr_deriv (by ring)
    refine (hexp.mul (hψ t)).congr_deriv ?_; ring
  have hz'_deriv : ∀ t, HasDerivAt (fun s ↦ Real.exp (-(c / 2) * s) * (ψ' s - (c / 2) * ψ s))
      (-(q t - c ^ 2 / 4) * z t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(c / 2) * s))
        (-(c / 2) * Real.exp (-(c / 2) * t)) t :=
      (((hasDerivAt_id' t).const_mul (-(c / 2))).exp).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s ↦ ψ' s - (c / 2) * ψ s)
        ((c * ψ' t - q t * ψ t) - (c / 2) * ψ' t) t :=
      (hψ' t).sub ((hψ t).const_mul (c / 2))
    refine (hexp.mul hlin).congr_deriv ?_; dsimp [z]; ring
  have hz_c1 : ContDiff ℝ 1 z := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hz_deriv t).differentiableAt, ?_⟩
    rw [show deriv z = fun t ↦ Real.exp (-(c / 2) * t) * (ψ' t - (c / 2) * ψ t) from
      funext fun t ↦ (hz_deriv t).deriv]
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (hψ t).continuousAt
    have hψ'_cont : Continuous ψ' := continuous_iff_continuousAt.2 fun t ↦ (hψ' t).continuousAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hψ'_cont.sub (continuous_const.mul hψ_cont))
  have hz1 : z t₁ = 0 := by simp [z, hψ1]
  have hz2 : z t₂ = 0 := by simp [z, hψ2]
  have hz_zero_Icc : ∀ t ∈ Icc t₁ t₂, z t = 0 := by
    by_contra hnot
    push Not at hnot
    have h_strict := integral_deriv_sq_add_gt_integral_mul_sq hc hm_cont hm_per hm_pos hm_mem
      ht₁₂ hlen hz_c1.contDiffOn hz1 hz2 hnot
    let w : ℝ → ℝ := fun s ↦ Real.exp (-(c / 2) * s) * (ψ' s - (c / 2) * ψ s)
    have hw_eq : ∀ s ∈ Ioo t₁ t₂, derivWithin z (Icc t₁ t₂) s = w s := fun s hs ↦ by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), (hz_deriv s).deriv]
    have h_ibp : ∫ s in t₁..t₂, ((derivWithin z (Icc t₁ t₂) s) ^ 2 +
        (c ^ 2 / 4 - q s) * (z s) ^ 2) = 0 := by
      have hzw_deriv : ∀ s ∈ Icc t₁ t₂,
          HasDerivAt (fun x ↦ z x * w x) (w s ^ 2 + (c ^ 2 / 4 - q s) * z s ^ 2) s :=
        fun s _ ↦ ((hz_deriv s).mul (hz'_deriv s)).congr_deriv (by dsimp [w]; ring)
      have hz_cont : Continuous z := hz_c1.continuous
      have hw_cont : Continuous w :=
        continuous_iff_continuousAt.2 fun s ↦ (hz'_deriv s).continuousAt
      have hint_zw : IntervalIntegrable (fun s ↦ w s ^ 2 + (c ^ 2 / 4 - q s) * z s ^ 2)
          volume t₁ t₂ :=
        ((hw_cont.pow 2).add ((continuous_const.sub hq_cont).mul
          (hz_cont.pow 2))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hzw_deriv s (by rwa [uIcc_of_le ht₁₂.le] at hs)) hint_zw
      rw [hz1, hz2, zero_mul, zero_mul, sub_zero] at hftc
      rw [← hftc, intervalIntegral.integral_of_le ht₁₂.le, intervalIntegral.integral_of_le ht₁₂.le,
        ← restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hw_eq s hs]
    have h_le_q : ∫ s in t₁..t₂, ((derivWithin z (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (z s) ^ 2) ≤
        ∫ s in t₁..t₂, m s * (z s) ^ 2 := by
      obtain ⟨_, hz'_cont, _⟩ := contDiffOn_Icc_derivWithin_props ht₁₂ hz_c1.contDiffOn
      have hi1 : IntervalIntegrable
          (fun s ↦ (derivWithin z (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (z s) ^ 2) volume t₁ t₂ :=
        ((hz'_cont.pow 2).add (continuousOn_const.mul (hz_c1.continuous.continuousOn.pow 2))
          ).intervalIntegrable_of_Icc ht₁₂.le
      have hi2 : IntervalIntegrable (fun s ↦ m s * (z s) ^ 2) volume t₁ t₂ :=
        (hm_cont.mul (hz_c1.continuous.pow 2)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable
          (fun s ↦ (derivWithin z (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4 - q s) * (z s) ^ 2)
          volume t₁ t₂ :=
        ((hz'_cont.pow 2).add ((continuousOn_const.sub hq_cont.continuousOn).mul
          (hz_c1.continuous.continuousOn.pow 2))).intervalIntegrable_of_Icc ht₁₂.le
      have hi4 : IntervalIntegrable (fun s ↦ (q s - m s) * (z s) ^ 2) volume t₁ t₂ :=
        ((hq_cont.sub hm_cont).mul (hz_c1.continuous.pow 2)).intervalIntegrable _ _
      have hdiff : (∫ s in t₁..t₂,
          ((derivWithin z (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4) * (z s) ^ 2)) -
          ∫ s in t₁..t₂, m s * (z s) ^ 2 =
          (∫ s in t₁..t₂,
            ((derivWithin z (Icc t₁ t₂) s) ^ 2 + (c ^ 2 / 4 - q s) * (z s) ^ 2)) +
          ∫ s in t₁..t₂, (q s - m s) * (z s) ^ 2 := by
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_add hi3 hi4]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hqm_nonpos : ∫ s in t₁..t₂, (q s - m s) * (z s) ^ 2 ≤ 0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg ht₁₂.le fun s _ ↦ ?_
        have h1 : 0 ≤ m s - q s := sub_nonneg.2 (hqm s)
        nlinarith [sq_nonneg (z s)]
      linarith
    linarith
  have hψ_zero_Icc : ∀ t ∈ Icc t₁ t₂, ψ t = 0 := fun t ht ↦ by
    have h1 := hz_zero_Icc t ht
    dsimp [z] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_ne_zero _)
  have hψ'_t₁ : ψ' t₁ = 0 := by
    have hd_within : HasDerivWithinAt ψ (ψ' t₁) (Icc t₁ t₂) t₁ := (hψ t₁).hasDerivWithinAt
    have hd_zero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc t₁ t₂) t₁ :=
      hasDerivWithinAt_const t₁ (Icc t₁ t₂) 0
    have hd_within0 : HasDerivWithinAt ψ 0 (Icc t₁ t₂) t₁ :=
      hd_zero.congr (fun s hs ↦ hψ_zero_Icc s hs) (hψ_zero_Icc t₁ (left_mem_Icc.2 ht₁₂.le))
    have hud : UniqueDiffWithinAt ℝ (Icc t₁ t₂) t₁ :=
      uniqueDiffOn_Icc ht₁₂ t₁ (left_mem_Icc.2 ht₁₂.le)
    exact (hd_within.derivWithin hud).symm.trans (hd_within0.derivWithin hud)
  have hsol := dampedHill_eq_of_two_mulVec hq_cont (-c)
    (u := ψ) (u' := ψ') hψ (fun t ↦ by simpa [neg_mul] using hψ' t)
  have h0_at_t1 : ![ψ t₁, ψ' t₁] = 0 := by ext i; fin_cases i <;> simp [hψ1, hψ'_t₁]
  have h_init0 : ![ψ 0, ψ' 0] = 0 := by
    have ht1 := hsol t₁
    dsimp only at ht1
    rw [h0_at_t1] at ht1
    have hunit := TauCeti.isUnit_dysonSeriesLeft (continuous_dampedHillCompanion hq_cont (-c)) t₁
    obtain ⟨M_inv, hinv⟩ := hunit.exists_left_inv
    have hmul := congrArg (fun z ↦ M_inv *ᵥ z) ht1
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
    exact hmul.symm
  intro t
  have ht := hsol t
  dsimp only at ht
  rw [h_init0, Matrix.mulVec_zero] at ht
  exact congrFun ht 0

/-- Adjoint periodic Green's kernel `ψ` at anchor `t₀` for `u'' + c u' + m u = h`: `ψ` solves
`ψ'' - c ψ' + m ψ = 0` on `ℝ`, satisfies `ψ(t₀ + 2π) = ψ(t₀)` and `ψ'(t₀) - ψ'(t₀ + 2π) = 1`,
and satisfies `0 < ψ t` for every `t ∈ [t₀, t₀ + 2π]`. -/
lemma exists_pos_adjoint_green_sol {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m) (t₀ : ℝ) :
    ∃ ψ ψ' : ℝ → ℝ, (∀ t, HasDerivAt ψ (ψ' t) t) ∧
      (∀ t, HasDerivAt ψ' (c * ψ' t - m t * ψ t) t) ∧
      ψ (t₀ + 2 * Real.pi) = ψ t₀ ∧ ψ' t₀ - ψ' (t₀ + 2 * Real.pi) = 1 ∧
      ∀ t ∈ Icc t₀ (t₀ + 2 * Real.pi), 0 < ψ t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨t_min, _, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h2pi.le) hm_cont.continuousOn
  set δ : ℝ := m t_min
  have hδ_pos : 0 < δ := hm_pos t_min
  have hδ_le : ∀ t, δ ≤ m t := fun t ↦ by
    let x : ℝ := t - (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
    have hfl := Int.floor_le (t / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    have hm_eq : m t = m x := by
      have hp := hm_per.int_mul (⌊t / (2 * Real.pi)⌋) x
      rw [show x + (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = t by dsimp [x]; ring] at hp
      exact hp
    rw [hm_eq]; exact ht_min ⟨by linarith, by linarith⟩
  set α : ℝ := min δ (c ^ 2 / 8)
  have hα_pos : 0 < α := lt_min hδ_pos (by positivity)
  have hα_le_m : ∀ t, α ≤ m t := fun t ↦ (min_le_left _ _).trans (hδ_le t)
  let B : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s t ↦ dampedHillCompanion (fun τ ↦ (1 - s) * m τ + s * α) (-c) t
  have hB_un : Continuous (Function.uncurry B) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [B]
    · exact continuous_const
    · exact continuous_const
    · exact (((continuous_const.sub continuous_fst).mul
        (hm_cont.comp continuous_snd)).add (continuous_fst.mul continuous_const)).neg
    · exact continuous_const
  let Φ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s t ↦ TauCeti.dysonSeriesLeft (B s) t
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    TauCeti.continuous_parametric_dysonSeriesLeft hB_un
  let M_adj : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Φ s (t₀ + 2 * Real.pi) - Φ s t₀
  have hM_adj_cont : Continuous M_adj :=
    (hΦ_cont.comp (continuous_id.prodMk continuous_const)).sub
      (hΦ_cont.comp (continuous_id.prodMk continuous_const))
  have hM_adj_det_ne : ∀ s ∈ Icc (0 : ℝ) 1, (M_adj s).det ≠ 0 := by
    intro s hs hdet0
    obtain ⟨v₀, hv₀_ne, hv₀_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv₀_eq
    let q_s : ℝ → ℝ := fun τ ↦ (1 - s) * m τ + s * α
    have hqs_cont : Continuous q_s := (continuous_const.mul hm_cont).add continuous_const
    have hqs_per : Function.Periodic q_s (2 * Real.pi) := fun τ ↦ by dsimp [q_s]; rw [hm_per τ]
    have hqs_pos : ∀ τ, 0 < q_s τ := fun τ ↦ by
      dsimp [q_s]
      rcases eq_or_lt_of_le hs.1 with rfl | hsp
      · simp [hm_pos τ]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hm_pos τ).le)
          (mul_pos hsp hα_pos)
    have hqs_le : ∀ τ, q_s τ ≤ m τ := fun τ ↦ by
      dsimp [q_s]
      have h1 : (1 - s) * m τ ≤ (1 - s) * m τ := le_rfl
      have h2 : s * α ≤ s * m τ := mul_le_mul_of_nonneg_left (hα_le_m τ) hs.1
      linarith
    let X : ℝ → Fin 2 → ℝ := fun t ↦ Φ s t *ᵥ v₀
    let ψ : ℝ → ℝ := fun t ↦ X t 0
    let ψ' : ℝ → ℝ := fun t ↦ X t 1
    have h_ode : ∀ t, HasDerivAt ψ (ψ' t) t ∧ HasDerivAt ψ' (c * ψ' t - q_s t * ψ t) t := fun t ↦ by
      have h := hasDerivAt_dampedHill_mulVec hqs_cont (-c) v₀ t
      simpa [X, Φ, B, q_s, ψ, ψ', neg_mul] using h
    have hψ_end : ψ (t₀ + 2 * Real.pi) = ψ t₀ := by
      simpa [ψ, X] using congrFun hv₀_eq 0
    have hψ'_end : ψ' (t₀ + 2 * Real.pi) = ψ' t₀ := by
      simpa [ψ', X] using congrFun hv₀_eq 1
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (h_ode t).1.continuousAt
    have hψ_ne_zero : ∃ t, ψ t ≠ 0 := by
      by_contra h_all0; push Not at h_all0
      have hψ'_0 : ψ' 0 = 0 :=
        ((h_ode 0).1).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall h_all0))
      have hv₀_0 : v₀ = 0 := by
        have hx0 : X 0 = v₀ := by simp [X, Φ, TauCeti.dysonSeriesLeft_zero]
        ext i; fin_cases i
        · simpa [ψ, hx0] using h_all0 0
        · simpa [ψ', hx0] using hψ'_0
      exact hv₀_ne hv₀_0
    have h_per_X : Function.Periodic X (2 * Real.pi) := fun t ↦ by
      let Y : ℝ → Fin 2 → ℝ := fun τ ↦ X (τ + 2 * Real.pi) - X τ
      have hY_deriv : ∀ τ, HasDerivAt Y (B s τ *ᵥ Y τ) τ := fun τ ↦ by
        have hd1' : HasDerivAt (fun x ↦ X (x + 2 * Real.pi))
            (B s (τ + 2 * Real.pi) *ᵥ X (τ + 2 * Real.pi)) τ := by
          have hd1 := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
            (continuous_dampedHillCompanion hqs_cont (-c)) v₀ (τ + 2 * Real.pi)
          simpa [X, Φ, B, q_s] using hd1.comp_add_const τ (2 * Real.pi)
        have hd2 := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
          (continuous_dampedHillCompanion hqs_cont (-c)) v₀ τ
        have hB_per : B s (τ + 2 * Real.pi) = B s τ :=
          periodic_dampedHillCompanion hqs_per (-c) τ
        rw [hB_per] at hd1'
        refine (hd1'.sub hd2).congr_deriv ?_
        rw [Matrix.mulVec_sub]
      have hY_sol := TauCeti.eq_dysonSeriesLeft_mulVec
        (continuous_dampedHillCompanion hqs_cont (-c)) hY_deriv
      have hY_at_t0 : Y t₀ = 0 := by simp [Y, X, hv₀_eq]
      have hY0 : Y 0 = 0 := by
        have ht0 := hY_sol t₀
        rw [hY_at_t0] at ht0
        have hunit := TauCeti.isUnit_dysonSeriesLeft
          (continuous_dampedHillCompanion hqs_cont (-c)) t₀
        obtain ⟨M_inv, hinv⟩ := hunit.exists_left_inv
        have hmul := congrArg (fun z ↦ M_inv *ᵥ z) ht0
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
        exact hmul.symm
      have hYt := hY_sol t
      rw [hY0, Matrix.mulVec_zero] at hYt
      exact sub_eq_zero.1 hYt
    have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun t ↦ congrFun (h_per_X t) 0
    have hψ'_per : Function.Periodic ψ' (2 * Real.pi) := fun t ↦ congrFun (h_per_X t) 1
    have hψ_never_zero : ∀ t, ψ t ≠ 0 := fun t₁ hψt₁ ↦ by
      have hψt₂ : ψ (t₁ + 2 * Real.pi) = 0 := by rw [hψ_per t₁, hψt₁]
      have h0 := eq_zero_of_adjoint_damped_hill_two_zeros hc hm_cont hm_per hm_pos hm_mem
        hqs_cont hqs_le (fun t ↦ (h_ode t).1) (fun t ↦ (h_ode t).2)
        (by linarith : t₁ < t₁ + 2 * Real.pi) (by ring_nf; rfl) hψt₁ hψt₂
      obtain ⟨t₂, ht₂⟩ := hψ_ne_zero
      exact ht₂ (h0 t₂)
    have h_sign : (∀ t, 0 < ψ t) ∨ (∀ t, ψ t < 0) := by
      rcases lt_or_gt_of_ne (hψ_never_zero 0) with h0_lt | h0_gt
      · right; intro t
        rcases lt_or_gt_of_ne (hψ_never_zero t) with ht_lt | ht_gt
        · exact ht_lt
        · exfalso
          rcases le_total t 0 with ht0 | ht0
          · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc' ht0 hψ_cont.continuousOn
              ⟨h0_lt.le, ht_gt.le⟩
            exact hψ_never_zero z hz0
          · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc ht0 hψ_cont.continuousOn
              ⟨h0_lt.le, ht_gt.le⟩
            exact hψ_never_zero z hz0
      · left; intro t
        rcases lt_or_gt_of_ne (hψ_never_zero t) with ht_lt | ht_gt
        · exfalso
          rcases le_total t 0 with ht0 | ht0
          · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc ht0 hψ_cont.continuousOn
              ⟨ht_lt.le, h0_gt.le⟩
            exact hψ_never_zero z hz0
          · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc' ht0 hψ_cont.continuousOn
              ⟨ht_lt.le, h0_gt.le⟩
            exact hψ_never_zero z hz0
        · exact ht_gt
    have h_int_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), q_s t * ψ t = 0 := by
      have hψ'_int : IntervalIntegrable (fun t ↦ c * ψ' t - q_s t * ψ t) volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (continuous_iff_continuousAt.2 fun t ↦ (h_ode t).2.continuousAt)).sub
          (hqs_cont.mul hψ_cont)).intervalIntegrable _ _
      have hftc1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (h_ode t).2) hψ'_int
      have hψ'2pi : ψ' (2 * Real.pi) = ψ' 0 := by simpa using hψ'_per 0
      have hψ_int : IntervalIntegrable ψ' volume 0 (2 * Real.pi) :=
        (continuous_iff_continuousAt.2 fun t ↦ (h_ode t).2.continuousAt).intervalIntegrable _ _
      have hftc2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (h_ode t).1) hψ_int
      have hψ2pi : ψ (2 * Real.pi) = ψ 0 := by simpa using hψ_per 0
      have hqψ_int : IntervalIntegrable (fun t ↦ q_s t * ψ t) volume 0 (2 * Real.pi) :=
        (hqs_cont.mul hψ_cont).intervalIntegrable _ _
      have h_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), (c * ψ' t - q_s t * ψ t) =
          c * (∫ t in (0 : ℝ)..(2 * Real.pi), ψ' t) -
            ∫ t in (0 : ℝ)..(2 * Real.pi), q_s t * ψ t := by
        rw [intervalIntegral.integral_sub (hψ_int.const_mul _) hqψ_int,
          intervalIntegral.integral_const_mul]
      have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), (c * ψ' t - q_s t * ψ t) = 0 := by
        linarith [hftc1, hψ'2pi]
      have h2 : ∫ t in (0 : ℝ)..(2 * Real.pi), ψ' t = 0 := by linarith [hftc2, hψ2pi]
      rw [h1, h2, mul_zero, zero_sub] at h_eq
      linarith
    rcases h_sign with hpos | hneg
    · have h_pos_int : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), q_s t * ψ t :=
        intervalIntegral.integral_pos h2pi (hqs_cont.mul hψ_cont).continuousOn
          (fun t _ ↦ mul_nonneg (hqs_pos t).le (hpos t).le)
          ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
            mul_pos (hqs_pos Real.pi) (hpos Real.pi)⟩
      linarith
    · have h_neg_int : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), -(q_s t * ψ t) :=
        intervalIntegral.integral_pos h2pi (hqs_cont.mul hψ_cont).neg.continuousOn
          (fun t _ ↦ by nlinarith [hqs_pos t, hneg t])
          ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
            by nlinarith [hqs_pos Real.pi, hneg Real.pi]⟩
      rw [intervalIntegral.integral_neg, h_int_zero, neg_zero] at h_neg_int
      exact lt_irrefl 0 h_neg_int
  let v₀ : ℝ → Fin 2 → ℝ := fun s ↦ ((M_adj s).det⁻¹ • (M_adj s).adjugate) *ᵥ ![0, -1]
  have hv₀_cont : ContinuousOn v₀ (Icc 0 1) := by
    have h_mulVec : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A *ᵥ ![0, -1]) := by
      rw [continuous_pi_iff]; intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_add, mul_neg, mul_one]
      exact ((continuous_apply (1 : Fin 2)).comp
        (continuous_apply (A := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)).neg
    have h_inv : ContinuousOn (fun s ↦ (M_adj s).det⁻¹ • (M_adj s).adjugate) (Icc 0 1) :=
      (ContinuousOn.inv₀ hM_adj_cont.matrix_det.continuousOn
        fun s hs ↦ hM_adj_det_ne s hs).smul hM_adj_cont.matrix_adjugate.continuousOn
    exact h_mulVec.comp_continuousOn h_inv
  have hv₀_sol : ∀ s ∈ Icc (0 : ℝ) 1, M_adj s *ᵥ v₀ s = ![0, -1] := fun s hs ↦ by
    dsimp [v₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hM_adj_det_ne s hs),
      one_smul]
  let ψ_s : ℝ → ℝ → ℝ := fun s t ↦ (Φ s t *ᵥ v₀ s) 0
  let ψ'_s : ℝ → ℝ → ℝ := fun s t ↦ (Φ s t *ᵥ v₀ s) 1
  have hψ_s_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ψ_s p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h_mulVec :
        Continuous (fun q : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) ↦ q.1 *ᵥ q.2) := by
      rw [continuous_pi_iff]; intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply 0).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply 0).comp continuous_snd)).add
        (((continuous_apply 1).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply 1).comp continuous_snd))
    have h_pair : ContinuousOn (fun p : ℝ × ℝ ↦ (Φ p.1 p.2, v₀ p.1)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hΦ_cont.continuousOn.prodMk (hv₀_cont.comp continuous_fst.continuousOn fun _ hx ↦ hx.1)
    exact (continuous_apply 0).comp_continuousOn (h_mulVec.comp_continuousOn h_pair)
  have hψ_1_pos : ∀ t ∈ Icc t₀ (t₀ + 2 * Real.pi), 0 < ψ_s 1 t := by
    have h_disc_pos : 0 < c ^ 2 - 4 * α := by nlinarith [min_le_right δ (c ^ 2 / 8)]
    set γ : ℝ := Real.sqrt (c ^ 2 - 4 * α)
    have hγ_pos : 0 < γ := Real.sqrt_pos.2 h_disc_pos
    have hγ_sq : γ ^ 2 = c ^ 2 - 4 * α := Real.sq_sqrt h_disc_pos.le
    set ρ₁ : ℝ := (c + γ) / 2
    set ρ₂ : ℝ := (c - γ) / 2
    have hρ₁_gt : ρ₂ < ρ₁ := by dsimp [ρ₁, ρ₂]; linarith
    have hρ₂_pos : 0 < ρ₂ := by
      have hlt : γ < c := by nlinarith [hγ_pos, hc, hγ_sq, hα_pos]
      dsimp [ρ₂]; linarith
    have hρ₁_pos : 0 < ρ₁ := hρ₂_pos.trans hρ₁_gt
    have hρ₁_eq : ρ₁ ^ 2 - c * ρ₁ + α = 0 := by dsimp [ρ₁]; linear_combination hγ_sq / 4
    have hρ₂_eq : ρ₂ ^ 2 - c * ρ₂ + α = 0 := by dsimp [ρ₂]; linear_combination hγ_sq / 4
    set E₁ : ℝ := Real.exp (ρ₁ * (2 * Real.pi)) - 1
    set E₂ : ℝ := Real.exp (ρ₂ * (2 * Real.pi)) - 1
    have hE₁_pos : 0 < E₁ := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hρ₁_pos h2pi))
    have hE₂_pos : 0 < E₂ := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hρ₂_pos h2pi))
    let G : ℝ → ℝ := fun τ ↦
      (ρ₁ - ρ₂)⁻¹ * (Real.exp (ρ₂ * τ) / E₂ - Real.exp (ρ₁ * τ) / E₁)
    let G' : ℝ → ℝ := fun τ ↦
      (ρ₁ - ρ₂)⁻¹ * (ρ₂ * Real.exp (ρ₂ * τ) / E₂ - ρ₁ * Real.exp (ρ₁ * τ) / E₁)
    have hG_deriv : ∀ τ, HasDerivAt G (G' τ) τ := fun τ ↦ by
      have he1 : HasDerivAt (fun x ↦ Real.exp (ρ₁ * x)) (ρ₁ * Real.exp (ρ₁ * τ)) τ :=
        (((hasDerivAt_id' τ).const_mul ρ₁).exp).congr_deriv (by ring)
      have he2 : HasDerivAt (fun x ↦ Real.exp (ρ₂ * x)) (ρ₂ * Real.exp (ρ₂ * τ)) τ :=
        (((hasDerivAt_id' τ).const_mul ρ₂).exp).congr_deriv (by ring)
      refine (((he2.div_const E₂).sub (he1.div_const E₁)).const_mul (ρ₁ - ρ₂)⁻¹).congr_deriv ?_
      dsimp [G']
    have hG'_deriv : ∀ τ, HasDerivAt G' (c * G' τ - α * G τ) τ := fun τ ↦ by
      have he1 : HasDerivAt (fun x ↦ Real.exp (ρ₁ * x)) (ρ₁ * Real.exp (ρ₁ * τ)) τ :=
        (((hasDerivAt_id' τ).const_mul ρ₁).exp).congr_deriv (by ring)
      have he2 : HasDerivAt (fun x ↦ Real.exp (ρ₂ * x)) (ρ₂ * Real.exp (ρ₂ * τ)) τ :=
        (((hasDerivAt_id' τ).const_mul ρ₂).exp).congr_deriv (by ring)
      refine ((((he2.const_mul ρ₂).div_const E₂).sub
        ((he1.const_mul ρ₁).div_const E₁)).const_mul (ρ₁ - ρ₂)⁻¹).congr_deriv ?_
      dsimp [G, G']
      have h1 : ρ₁ * ρ₁ = c * ρ₁ - α := by linear_combination hρ₁_eq
      have h2 : ρ₂ * ρ₂ = c * ρ₂ - α := by linear_combination hρ₂_eq
      linear_combination ((ρ₁ - ρ₂)⁻¹ * Real.exp (ρ₂ * τ) / E₂) * h2 -
        ((ρ₁ - ρ₂)⁻¹ * Real.exp (ρ₁ * τ) / E₁) * h1
    let g_fn : ℝ → ℝ := fun t ↦ G (t - t₀)
    let g'_fn : ℝ → ℝ := fun t ↦ G' (t - t₀)
    have hg_deriv : ∀ t, HasDerivAt g_fn (g'_fn t) t := fun t ↦
      ((hG_deriv (t - t₀)).comp_sub_const t t₀).congr_deriv (by simp [g'_fn])
    have hg'_deriv : ∀ t, HasDerivAt g'_fn (c * g'_fn t - α * g_fn t) t := fun t ↦
      ((hG'_deriv (t - t₀)).comp_sub_const t t₀).congr_deriv (by simp [g_fn, g'_fn])
    have hg_end : g_fn (t₀ + 2 * Real.pi) = g_fn t₀ := by
      dsimp [g_fn, G]
      rw [add_sub_cancel_left, sub_self, mul_zero, mul_zero, Real.exp_zero]
      have h1 : Real.exp (ρ₂ * (2 * Real.pi)) / E₂ - 1 / E₂ = 1 := by
        dsimp [E₂]; rw [← sub_div, div_self hE₂_pos.ne']
      have h2 : Real.exp (ρ₁ * (2 * Real.pi)) / E₁ - 1 / E₁ = 1 := by
        dsimp [E₁]; rw [← sub_div, div_self hE₁_pos.ne']
      linear_combination (ρ₁ - ρ₂)⁻¹ * h1 - (ρ₁ - ρ₂)⁻¹ * h2
    have hg'_end : g'_fn t₀ - g'_fn (t₀ + 2 * Real.pi) = 1 := by
      dsimp [g'_fn, G']
      rw [add_sub_cancel_left, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
      have h1 : ρ₂ / E₂ - ρ₂ * Real.exp (ρ₂ * (2 * Real.pi)) / E₂ = -ρ₂ := by
        dsimp [E₂]
        rw [← sub_div, show ρ₂ - ρ₂ * Real.exp (ρ₂ * (2 * Real.pi)) =
          -ρ₂ * (Real.exp (ρ₂ * (2 * Real.pi)) - 1) by ring, mul_div_cancel_right₀ _ hE₂_pos.ne']
      have h2 : ρ₁ / E₁ - ρ₁ * Real.exp (ρ₁ * (2 * Real.pi)) / E₁ = -ρ₁ := by
        dsimp [E₁]
        rw [← sub_div, show ρ₁ - ρ₁ * Real.exp (ρ₁ * (2 * Real.pi)) =
          -ρ₁ * (Real.exp (ρ₁ * (2 * Real.pi)) - 1) by ring, mul_div_cancel_right₀ _ hE₁_pos.ne']
      have h3 : (ρ₁ - ρ₂)⁻¹ * (-ρ₂ - (-ρ₁)) = 1 := by
        field_simp [show ρ₁ - ρ₂ ≠ 0 from (sub_pos.2 hρ₁_gt).ne']; ring
      linear_combination (ρ₁ - ρ₂)⁻¹ * h1 - (ρ₁ - ρ₂)⁻¹ * h2 + h3
    have h_g_eq : ∀ t, g_fn t = ψ_s 1 t := by
      have hB1 : B 1 = fun _ ↦ dampedHillCompanion (fun _ ↦ α) (-c) 0 := by
        ext t i j; fin_cases i <;> fin_cases j <;> simp [B]
      have h_g_vec := dampedHill_eq_of_two_mulVec continuous_const (-c) (u := g_fn) (u' := g'_fn)
        hg_deriv (fun t ↦ by simpa [neg_mul] using hg'_deriv t)
      let w₀ : Fin 2 → ℝ := ![g_fn 0, g'_fn 0]
      have h_diff_vec : M_adj 1 *ᵥ (w₀ - v₀ 1) = 0 := by
        rw [Matrix.mulVec_sub, hv₀_sol 1 ⟨zero_le_one, le_rfl⟩, sub_eq_zero]
        have h_t0 := h_g_vec t₀
        have h_t1 := h_g_vec (t₀ + 2 * Real.pi)
        have hΦ1 : ∀ τ, Φ 1 τ =
            TauCeti.dysonSeriesLeft (fun _ ↦ dampedHillCompanion (fun _ ↦ α) (-c) 0) τ := by
          intro τ; simp [Φ, hB1]
        have h_vec_t0 : Φ 1 t₀ *ᵥ w₀ = ![g_fn t₀, g'_fn t₀] := by
          rw [hΦ1]; simpa [w₀, dampedHillCompanion_def] using h_t0.symm
        have h_vec_t1 : Φ 1 (t₀ + 2 * Real.pi) *ᵥ w₀ =
            ![g_fn (t₀ + 2 * Real.pi), g'_fn (t₀ + 2 * Real.pi)] := by
          rw [hΦ1]; simpa [w₀, dampedHillCompanion_def] using h_t1.symm
        rw [Matrix.sub_mulVec, h_vec_t1, h_vec_t0]
        ext i; fin_cases i
        · simp [hg_end]
        · simp; linarith [hg'_end]
      have hw₀_eq : w₀ = v₀ 1 := by
        by_contra hne
        have hdet0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨w₀ - v₀ 1, sub_ne_zero.2 hne, h_diff_vec⟩
        exact hM_adj_det_ne 1 ⟨zero_le_one, le_rfl⟩ hdet0
      intro t
      have ht := h_g_vec t
      have hΦ1t : Φ 1 t =
          TauCeti.dysonSeriesLeft (fun s ↦ dampedHillCompanion (fun _ ↦ α) (-c) s) t := by
        dsimp [Φ]; rw [hB1]; rfl
      dsimp only [ψ_s]
      rw [← hw₀_eq, hΦ1t]
      have ht0 := congrFun ht 0
      simpa [w₀] using ht0
    intro t ht
    rw [← h_g_eq t]
    set τ : ℝ := t - t₀
    have hτ : τ ∈ Icc 0 (2 * Real.pi) := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
    dsimp [g_fn, G]
    refine mul_pos (inv_pos.2 (sub_pos.2 hρ₁_gt)) (sub_pos.2 ?_)
    rw [div_lt_div_iff₀ hE₁_pos hE₂_pos]
    let φ : ℝ → ℝ := fun ρ ↦ Real.exp (ρ * (2 * Real.pi - τ)) - Real.exp (-ρ * τ)
    have hφ_deriv : ∀ ρ : ℝ, HasDerivAt φ
        ((2 * Real.pi - τ) * Real.exp (ρ * (2 * Real.pi - τ)) + τ * Real.exp (-ρ * τ)) ρ :=
      fun ρ ↦ by
        have h1 : HasDerivAt (fun x ↦ Real.exp (x * (2 * Real.pi - τ)))
            ((2 * Real.pi - τ) * Real.exp (ρ * (2 * Real.pi - τ))) ρ :=
          (((hasDerivAt_id' ρ).mul_const (2 * Real.pi - τ)).exp).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x ↦ Real.exp (-x * τ)) (-τ * Real.exp (-ρ * τ)) ρ := by
          have hn : HasDerivAt (fun x : ℝ ↦ -x * τ) (-τ) ρ := by
            simpa using (hasDerivAt_id' ρ).neg.mul_const τ
          exact (hn.exp).congr_deriv (by ring)
        refine (h1.sub h2).congr_deriv ?_; ring
    have hφ_mono : StrictMono φ := strictMono_of_deriv_pos fun ρ ↦ by
      rw [(hφ_deriv ρ).deriv]
      have hA : 0 ≤ 2 * Real.pi - τ := sub_nonneg.2 hτ.2
      have hB : 0 ≤ τ := hτ.1
      have h1 : 0 ≤ (2 * Real.pi - τ) * Real.exp (ρ * (2 * Real.pi - τ)) :=
        mul_nonneg hA (Real.exp_pos _).le
      have h2 : 0 ≤ τ * Real.exp (-ρ * τ) := mul_nonneg hB (Real.exp_pos _).le
      rcases eq_or_lt_of_le hB with hτ0 | hτ_pos
      · have hA_pos : 0 < 2 * Real.pi - τ := by linarith [h2pi]
        exact add_pos_of_pos_of_nonneg (mul_pos hA_pos (Real.exp_pos _)) h2
      · exact add_pos_of_nonneg_of_pos h1 (mul_pos hτ_pos (Real.exp_pos _))
    have hlt := hφ_mono hρ₁_gt
    dsimp [φ] at hlt
    have hmul_pos : 0 < Real.exp (ρ₁ * τ) * Real.exp (ρ₂ * τ) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have h_scaled := mul_lt_mul_of_pos_right hlt hmul_pos
    have hL_eq : (Real.exp (ρ₂ * (2 * Real.pi - τ)) - Real.exp (-ρ₂ * τ)) *
        (Real.exp (ρ₁ * τ) * Real.exp (ρ₂ * τ)) = Real.exp (ρ₁ * τ) * E₂ := by
      dsimp [E₂]
      rw [sub_mul, ← Real.exp_add (ρ₁ * τ) (ρ₂ * τ), ← Real.exp_add, ← Real.exp_add,
        show ρ₂ * (2 * Real.pi - τ) + (ρ₁ * τ + ρ₂ * τ) = ρ₁ * τ + ρ₂ * (2 * Real.pi) by ring,
        show -ρ₂ * τ + (ρ₁ * τ + ρ₂ * τ) = ρ₁ * τ by ring, Real.exp_add]
      ring
    have hR_eq : (Real.exp (ρ₁ * (2 * Real.pi - τ)) - Real.exp (-ρ₁ * τ)) *
        (Real.exp (ρ₁ * τ) * Real.exp (ρ₂ * τ)) = Real.exp (ρ₂ * τ) * E₁ := by
      dsimp [E₁]
      rw [sub_mul, ← Real.exp_add (ρ₁ * τ) (ρ₂ * τ), ← Real.exp_add, ← Real.exp_add,
        show ρ₁ * (2 * Real.pi - τ) + (ρ₁ * τ + ρ₂ * τ) = ρ₂ * τ + ρ₁ * (2 * Real.pi) by ring,
        show -ρ₁ * τ + (ρ₁ * τ + ρ₂ * τ) = ρ₂ * τ by ring, Real.exp_add]
      ring
    linarith
  have hψ_0_pos : ∀ t ∈ Icc t₀ (t₀ + 2 * Real.pi), 0 < ψ_s 0 t := by
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∃ t ∈ Icc t₀ (t₀ + 2 * Real.pi), ψ_s s t ≤ 0}
    by_contra h_neg
    push Not at h_neg
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, h_neg⟩
    have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro u s_lim hu_mem hu_tend
      choose t_seq ht_mem ht_le using fun n ↦ (hu_mem n).2
      have hK_seq : IsCompact (Icc t₀ (t₀ + 2 * Real.pi)) := isCompact_Icc
      obtain ⟨t_lim, ht_lim_mem, φ, hφ_mono, ht_tend⟩ := hK_seq.tendsto_subseq ht_mem
      have hs_mem : s_lim ∈ Icc (0 : ℝ) 1 :=
        isClosed_Icc.mem_of_tendsto hu_tend (Eventually.of_forall fun n ↦ (hu_mem n).1)
      refine ⟨hs_mem, t_lim, ht_lim_mem, ?_⟩
      have hp_tend : Tendsto (fun n ↦ (u (φ n), t_seq (φ n))) atTop (𝓝 (s_lim, t_lim)) :=
        (hu_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds ht_tend
      have hp_mem : ∀ n, (u (φ n), t_seq (φ n)) ∈ Icc (0 : ℝ) 1 ×ˢ univ := fun n ↦
        ⟨(hu_mem (φ n)).1, trivial⟩
      have hψ_tend := (hψ_s_cont (s_lim, t_lim) ⟨hs_mem, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
          (Eventually.of_forall hp_mem))
      exact le_of_tendsto hψ_tend (Eventually.of_forall fun n ↦ ht_le (φ n))
    set sStar : ℝ := sSup S
    have hsStar_mem : sStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hsStar_lt1 : sStar < 1 := by
      refine lt_of_le_of_ne hsStar_mem.1.2 fun h1 ↦ ?_
      obtain ⟨t_bad, ht_bad_mem, hψ_bad⟩ := hsStar_mem.2
      rw [h1] at hψ_bad
      linarith [hψ_1_pos t_bad ht_bad_mem]
    obtain ⟨tStar, htStar_mem, hψ_tStar_le⟩ := hsStar_mem.2
    have hψ_nonneg : ∀ t ∈ Icc t₀ (t₀ + 2 * Real.pi), 0 ≤ ψ_s sStar t := fun t ht ↦ by
      have hseq : ∀ n : ℕ, ∃ s_n ∈ Ioc sStar 1, s_n < sStar + (1 / (n + 1 : ℝ)) := fun n ↦ by
        let ε := min ((1 - sStar) / 2) (1 / (n + 2 : ℝ))
        have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
        exact ⟨sStar + ε,
          ⟨by linarith, by linarith [min_le_left ((1 - sStar) / 2) (1 / (n + 2 : ℝ))]⟩,
          by linarith [min_le_right ((1 - sStar) / 2) (1 / (n + 2 : ℝ)),
            show (1 / (n + 2 : ℝ)) < 1 / (n + 1 : ℝ) by gcongr; norm_num]⟩
      choose s_n hs_n_mem hs_n_lt using hseq
      have hs_tend : Tendsto s_n atTop (𝓝 sStar) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hs_n_mem n).1)]
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        linarith [hs_n_lt n]
      have hpos_n : ∀ n, 0 < ψ_s (s_n n) t := fun n ↦ by
        by_contra hle
        have hn_in : s_n n ∈ S := ⟨⟨(hsStar_mem.1.1.trans (hs_n_mem n).1.le), (hs_n_mem n).2⟩,
          t, ht, not_lt.1 hle⟩
        have hle_sup := le_csSup hS_bdd hn_in
        linarith [(hs_n_mem n).1]
      have hp_tend : Tendsto (fun n ↦ (s_n n, t)) atTop (𝓝 (sStar, t)) :=
        hs_tend.prodMk_nhds tendsto_const_nhds
      have hψ_tend := (hψ_s_cont (sStar, t) ⟨hsStar_mem.1, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
          (Eventually.of_forall fun n ↦ ⟨⟨hsStar_mem.1.1.trans (hs_n_mem n).1.le,
            (hs_n_mem n).2⟩, trivial⟩))
      exact ge_of_tendsto hψ_tend (Eventually.of_forall fun n ↦ (hpos_n n).le)
    have hψ_tStar_eq0 : ψ_s sStar tStar = 0 :=
      le_antisymm hψ_tStar_le (hψ_nonneg tStar htStar_mem)
    let q_s : ℝ → ℝ := fun τ ↦ (1 - sStar) * m τ + sStar * α
    have hqs_cont : Continuous q_s := (continuous_const.mul hm_cont).add continuous_const
    have hqs_le : ∀ τ, q_s τ ≤ m τ := fun τ ↦ by
      dsimp [q_s]
      have h1 := mul_le_mul_of_nonneg_left (hα_le_m τ) hsStar_mem.1.1
      linarith
    have h_ode := fun t ↦ hasDerivAt_dampedHill_mulVec hqs_cont (-c) (v₀ sStar) t
    have h_sol_end : M_adj sStar *ᵥ v₀ sStar = ![0, -1] := hv₀_sol sStar hsStar_mem.1
    have h_bc1 : ψ_s sStar (t₀ + 2 * Real.pi) = ψ_s sStar t₀ := by
      have h1 := congrFun h_sol_end 0
      simp only [M_adj, Φ, B, Matrix.sub_mulVec, Pi.sub_apply, Matrix.cons_val_zero] at h1
      exact sub_eq_zero.1 h1
    have h_bc2 : ψ'_s sStar t₀ - ψ'_s sStar (t₀ + 2 * Real.pi) = 1 := by
      have h1 := congrFun h_sol_end 1
      simp only [M_adj, Φ, B, Matrix.sub_mulVec, Pi.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h1
      dsimp [ψ'_s, Φ, B]
      linarith
    have h_ident_zero : ∀ t, ψ_s sStar t = 0 := by
      rcases eq_or_lt_of_le htStar_mem.1 with rfl | ht_gt
      · have h_end0 : ψ_s sStar (t₀ + 2 * Real.pi) = 0 := by rw [h_bc1, hψ_tStar_eq0]
        exact eq_zero_of_adjoint_damped_hill_two_zeros hc hm_cont hm_per hm_pos hm_mem
          hqs_cont hqs_le (fun t ↦ (h_ode t).1)
          (fun t ↦ by simpa [neg_mul] using (h_ode t).2)
          (by linarith) (by ring_nf; rfl) hψ_tStar_eq0 h_end0
      · rcases eq_or_lt_of_le htStar_mem.2 with rfl | ht_lt
        · have h_beg0 : ψ_s sStar t₀ = 0 := by rw [← h_bc1, hψ_tStar_eq0]
          exact eq_zero_of_adjoint_damped_hill_two_zeros hc hm_cont hm_per hm_pos hm_mem
            hqs_cont hqs_le (fun t ↦ (h_ode t).1)
            (fun t ↦ by simpa [neg_mul] using (h_ode t).2)
            (by linarith) (by ring_nf; rfl) h_beg0 hψ_tStar_eq0
        · have h_min : IsLocalMin (ψ_s sStar) tStar := by
            refine Filter.Eventually.mono (Ioo_mem_nhds ht_gt ht_lt) fun t ht ↦ ?_
            rw [hψ_tStar_eq0]
            exact hψ_nonneg t (Ioo_subset_Icc_self ht)
          have h_deriv0 : ψ'_s sStar tStar = 0 := by
            have hd_eq : deriv (ψ_s sStar) tStar = ψ'_s sStar tStar := (h_ode tStar).1.deriv
            rw [← hd_eq]
            exact h_min.deriv_eq_zero
          have h_eq_sys := dampedHill_eq_of_two_mulVec hqs_cont (-c)
            (fun t ↦ (h_ode t).1) (fun t ↦ by simpa [neg_mul] using (h_ode t).2)
          have hv0_eq0 : v₀ sStar = 0 := by
            have h0 := h_eq_sys tStar
            have h1 : ![ψ_s sStar 0, ψ'_s sStar 0] = v₀ sStar := by
              simp only [ψ_s, ψ'_s, Φ, TauCeti.dysonSeriesLeft_zero, Matrix.one_mulVec]
              ext i; fin_cases i <;> rfl
            have h2 : ![ψ_s sStar tStar, ψ'_s sStar tStar] = 0 := by
              ext i; fin_cases i <;> simp [hψ_tStar_eq0, h_deriv0]
            change ![ψ_s sStar tStar, ψ'_s sStar tStar] =
              TauCeti.dysonSeriesLeft (fun s ↦ dampedHillCompanion q_s (-c) s) tStar *ᵥ
                ![ψ_s sStar 0, ψ'_s sStar 0] at h0
            rw [h1, h2] at h0
            have hunit := TauCeti.isUnit_dysonSeriesLeft
              (continuous_dampedHillCompanion hqs_cont (-c)) tStar
            obtain ⟨M_inv, hinv⟩ := hunit.exists_left_inv
            have hmul := congrArg (fun z ↦ M_inv *ᵥ z) h0
            rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
            exact hmul.symm
          intro t
          simp [ψ_s, hv0_eq0]
    have h_deriv_zero : ∀ t, ψ'_s sStar t = 0 := fun t ↦ by
      have hd1 := (h_ode t).1
      have hd0 : HasDerivAt (ψ_s sStar) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h_ident_zero)
      exact hd1.unique hd0
    linarith [h_deriv_zero t₀, h_deriv_zero (t₀ + 2 * Real.pi), h_bc2]
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h_ode0 := fun t ↦ hasDerivAt_dampedHill_mulVec hm_cont (-c) (v₀ 0) t
  have hB0 : B 0 = fun t ↦ dampedHillCompanion m (-c) t := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨ψ_s 0, ψ'_s 0,
    fun t ↦ by simpa [ψ_s, ψ'_s, Φ, hB0] using (h_ode0 t).1,
    fun t ↦ by simpa [ψ_s, ψ'_s, Φ, hB0, neg_mul] using (h_ode0 t).2, ?_, ?_, hψ_0_pos⟩
  · have h1 := congrFun (hv₀_sol 0 h0_mem) 0
    simp only [M_adj, Matrix.sub_mulVec, Pi.sub_apply, Matrix.cons_val_zero] at h1
    exact sub_eq_zero.1 h1
  · have h1 := congrFun (hv₀_sol 0 h0_mem) 1
    simp only [M_adj, Matrix.sub_mulVec, Pi.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    dsimp [ψ'_s]
    linarith

/-- **Periodic anti-maximum principle for damped Hill equations.** Let `0 < c`, `1 ≤ k`,
`m : ℝ → ℝ` be continuous and `2π`-periodic with `∀ t, 0 < m t` and `ODE.MemDampedTorresSet k c m`,
and let `h : ℝ → ℝ` be continuous and `2π`-periodic. Then there exists a unique `2π`-periodic `C²`
solution `u` of `u'' t + c * u' t + m t * u t = h t` on `ℝ`. Moreover, if `∀ t, 0 ≤ h t` and
`∃ t, 0 < h t`, then `∀ t, 0 < u t`. -/
theorem existsUnique_periodic_sol_and_pos_of_dampedTorres {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    {m h : ℝ → ℝ} (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h (2 * Real.pi)) :
    (∃! u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧
      ∀ t, deriv (deriv u) t + c * deriv u t + m t * u t = h t) ∧
    ((∀ t, 0 ≤ h t) → (∃ t, 0 < h t) →
      ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
        (∀ t, deriv (deriv u) t + c * deriv u t + m t * u t = h t) → ∀ t, 0 < u t) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let A_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ dampedHillCompanion m c t
  have hA_cont : Continuous A_mat := continuous_dampedHillCompanion hm_cont c
  have hA_per : Function.Periodic A_mat (2 * Real.pi) := periodic_dampedHillCompanion hm_per c
  have hSC := schurCohn_monodromy_of_le_dampedTorres hc hm_cont hm_per hm_pos hm_mem
    hm_cont hm_per (fun _ ↦ le_rfl)
  set M_mon := TauCeti.monodromyOp (fun t ↦ Matrix.of ![![(0 : ℝ), 1], ![-m t, -c]]) (2 * Real.pi) 0
  have hminus : 0 < 1 - M_mon.trace + M_mon.det :=
    hSC.2.2 (fun t ↦ (hm_pos t).le) (IsPosPeriodicAE.of_pos_on_Ioo h2pi (fun t _ ↦ hm_pos t))
  have hM_mon_eq : M_mon = TauCeti.dysonSeriesLeft A_mat (2 * Real.pi) := by
    simp [M_mon, A_mat, TauCeti.monodromyOp_zero_right, dampedHillCompanion_def]
  have hdet_one_sub : (1 - TauCeti.dysonSeriesLeft A_mat (2 * Real.pi)).det ≠ 0 := by
    rw [← hM_mon_eq, Matrix.det_one_sub_fin_two]
    linarith
  let L_op : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.mulVecBilin ℝ ℝ :
        Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).toContinuousLinearMap
  let M_clm : ℝ → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := fun t ↦ L_op (A_mat t)
  have hM_clm_cont : Continuous M_clm := L_op.continuous.comp hA_cont
  have hM_clm_per : Function.Periodic M_clm (2 * Real.pi) := fun t ↦ by
    dsimp [M_clm]; rw [hA_per t]
  have h_dyson_eq : ∀ t (x : Fin 2 → ℝ),
      TauCeti.dysonSeriesLeft M_clm t x = TauCeti.dysonSeriesLeft A_mat t *ᵥ x := fun t x ↦ by
    have h1 := TauCeti.eq_dysonSeriesLeft_apply (X := Fin 2 → ℝ) (M := M_clm) hM_clm_cont
      (w := fun s ↦ TauCeti.dysonSeriesLeft A_mat s *ᵥ x)
      (fun s ↦ by
        have hd := TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA_cont x s
        simpa [M_clm, L_op] using hd) t
    have h0 : TauCeti.dysonSeriesLeft A_mat 0 *ᵥ x = x := by
      simp [TauCeti.dysonSeriesLeft_zero]
    rw [h0] at h1
    exact h1.symm
  have h_mat_eq : (↑((1 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) -
      (↑(TauCeti.dysonSeriesLeft M_clm (2 * Real.pi)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.mulVecLin (1 - TauCeti.dysonSeriesLeft A_mat (2 * Real.pi)) := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, one_smul,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [h_dyson_eq (2 * Real.pi) x]
  have h_ker_eq : LinearMap.ker (TauCeti.twistedLinearOperator hM_clm_cont hM_clm_per 1) = ⊥ := by
    change LinearMap.ker
      (TauCeti.monodromyLinearOperator hM_clm_cont
        (TauCeti.apply_add_smul_one_apply hM_clm_per 1)) = ⊥
    rw [TauCeti.ker_monodromyLinearOperator_eq_bot_iff_det_ne_zero, h_mat_eq, Matrix.det_mulVecLin]
    exact hdet_one_sub
  have h_surj :
      LinearMap.range (TauCeti.twistedLinearOperator hM_clm_cont hM_clm_per 1) = ⊤ := by
    change LinearMap.range
      (TauCeti.monodromyLinearOperator hM_clm_cont
        (TauCeti.apply_add_smul_one_apply hM_clm_per 1)) = ⊤
    rw [TauCeti.range_monodromyLinearOperator_eq_top_iff_det_ne_zero hM_clm_cont
      (TauCeti.apply_add_smul_one_apply hM_clm_per 1) h2pi
      (isUnit_iff_ne_zero.2 (one_ne_zero : (1 : ℝ) ≠ 0)).smul_bijective,
      h_mat_eq, Matrix.det_mulVecLin]
    exact hdet_one_sub
  let f_tw : TauCeti.twistedContinuous (Fin 2 → ℝ) (2 * Real.pi) 1 :=
    ⟨fun t ↦ ![0, h t], (TauCeti.mem_twistedContinuous).2
      ⟨continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact hh_cont],
        fun t ↦ by simp [hh_per t]⟩⟩
  have hf_mem :
      f_tw ∈ LinearMap.range (TauCeti.twistedLinearOperator hM_clm_cont hM_clm_per 1) := by
    rw [h_surj]; trivial
  obtain ⟨w_tw, hw_eq⟩ := hf_mem
  have hw_ode := (TauCeti.twistedLinearOperator_eq_iff hM_clm_cont hM_clm_per w_tw f_tw).1 hw_eq
  let u₀ : ℝ → ℝ := fun t ↦ (w_tw : ℝ → Fin 2 → ℝ) t 0
  let v₀ : ℝ → ℝ := fun t ↦ (w_tw : ℝ → Fin 2 → ℝ) t 1
  have hu₀_deriv : ∀ t, HasDerivAt u₀ (v₀ t) t := fun t ↦ by
    have hd := (hasDerivAt_pi.1 (hw_ode t)) 0
    refine hd.congr_deriv ?_
    simp [M_clm, L_op, f_tw, dotProduct, Fin.sum_univ_two, v₀, A_mat, dampedHillCompanion_def]
  have hv₀_deriv : ∀ t, HasDerivAt v₀ (-c * v₀ t - m t * u₀ t + h t) t := fun t ↦ by
    have hd := (hasDerivAt_pi.1 (hw_ode t)) 1
    refine hd.congr_deriv ?_
    simp [M_clm, L_op, f_tw, dotProduct, Fin.sum_univ_two, u₀, v₀, A_mat, dampedHillCompanion_def]
    ring
  have hu₀_per : Function.Periodic u₀ (2 * Real.pi) := fun t ↦ by
    have h1 := ((TauCeti.mem_twistedContDiff).1 w_tw.property).2 t
    rw [one_smul] at h1
    exact congrFun h1 0
  have hu₀_c2 : ContDiff ℝ 2 u₀ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hu₀_deriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv u₀ = v₀ from funext fun t ↦ (hu₀_deriv t).deriv, contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hv₀_deriv t).differentiableAt, ?_⟩
    rw [show deriv v₀ = fun t ↦ -c * v₀ t - m t * u₀ t + h t from
      funext fun t ↦ (hv₀_deriv t).deriv]
    have hv₀_cont : Continuous v₀ :=
      continuous_iff_continuousAt.2 fun t ↦ (hv₀_deriv t).continuousAt
    have hu₀_cont : Continuous u₀ :=
      continuous_iff_continuousAt.2 fun t ↦ (hu₀_deriv t).continuousAt
    exact ((continuous_const.mul hv₀_cont).sub (hm_cont.mul hu₀_cont)).add hh_cont
  have hu₀_eq : ∀ t, deriv (deriv u₀) t + c * deriv u₀ t + m t * u₀ t = h t := fun t ↦ by
    rw [show deriv u₀ = v₀ from funext fun t ↦ (hu₀_deriv t).deriv, (hv₀_deriv t).deriv]
    ring
  have h_uniq : ∃! u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧
      ∀ t, deriv (deriv u) t + c * deriv u t + m t * u t = h t := by
    refine ⟨u₀, ⟨hu₀_c2, hu₀_per, hu₀_eq⟩, ?_⟩
    rintro u₁ ⟨hu₁_c2, hu₁_per, hu₁_eq⟩
    let d : ℝ → ℝ := u₁ - u₀
    have hd_c2 : ContDiff ℝ 2 d := hu₁_c2.sub hu₀_c2
    have hd_per : Function.Periodic d (2 * Real.pi) := hu₁_per.sub hu₀_per
    have hd_per' : Function.Periodic (deriv d) (2 * Real.pi) := fun t ↦ by
      have hcomp := congrArg (fun f : ℝ → ℝ ↦ deriv f t)
        (funext fun s ↦ hd_per s : (fun s ↦ d (s + 2 * Real.pi)) = d)
      simpa only [deriv_comp_add_const] using hcomp
    have hd_deriv1 : ∀ t, HasDerivAt d (deriv d t) t := fun t ↦
      (hd_c2.differentiable (by norm_num) t).hasDerivAt
    have hd_deriv2 : ∀ t, HasDerivAt (deriv d) (-c * deriv d t - m t * d t) t := fun t ↦ by
      have hd1_c1 : ContDiff ℝ 1 (deriv d) := (contDiff_succ_iff_deriv.1 hd_c2).2.2
      have hdd := (hd1_c1.differentiable one_ne_zero t).hasDerivAt
      refine hdd.congr_deriv ?_
      have hu1_d2 : DifferentiableAt ℝ (deriv u₁) t :=
        (contDiff_succ_iff_deriv.1 hu₁_c2).2.2.differentiable one_ne_zero t
      have hu0_d2 : DifferentiableAt ℝ (deriv u₀) t :=
        (contDiff_succ_iff_deriv.1 hu₀_c2).2.2.differentiable one_ne_zero t
      have h_d_eq : deriv d = deriv u₁ - deriv u₀ := funext fun s ↦
        deriv_sub (hu₁_c2.differentiable (by norm_num) s) (hu₀_c2.differentiable (by norm_num) s)
      rw [h_d_eq, deriv_sub hu1_d2 hu0_d2]
      simp only [d, Pi.sub_apply]
      linarith [hu₁_eq t, hu₀_eq t]
    let d_tw : TauCeti.twistedContDiff (Fin 2 → ℝ) (2 * Real.pi) 1 :=
      ⟨fun t ↦ ![d t, deriv d t], (TauCeti.mem_twistedContDiff).2
        ⟨contDiff_pi.2 fun i ↦ by
          fin_cases i
          · exact hd_c2.of_le (by norm_num)
          · exact (contDiff_succ_iff_deriv.1 hd_c2).2.2,
          fun t ↦ by
            rw [one_smul]; ext i; fin_cases i
            · exact hd_per t
            · exact hd_per' t⟩⟩
    have hd_ker :
        d_tw ∈ LinearMap.ker (TauCeti.twistedLinearOperator hM_clm_cont hM_clm_per 1) := by
      rw [LinearMap.mem_ker, TauCeti.twistedLinearOperator_eq_iff]
      intro t
      have hx : HasDerivAt (fun s ↦ ![d s, deriv d s])
          ![deriv d t, -c * deriv d t - m t * d t] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hd_deriv1 t
        · exact hd_deriv2 t
      refine hx.congr_deriv ?_
      ext i; fin_cases i
      · simp [d_tw, M_clm, L_op, A_mat, dampedHillCompanion_def]
      · simp [d_tw, M_clm, L_op, A_mat, dampedHillCompanion_def]; ring
    have hd_zero : d_tw = 0 := by
      rw [← Submodule.mem_bot ℝ, ← h_ker_eq]
      exact hd_ker
    ext t
    have h0 := congrFun (congrArg (fun z : TauCeti.twistedContDiff (Fin 2 → ℝ) (2 * Real.pi) 1 ↦
      (z : ℝ → Fin 2 → ℝ) t) hd_zero) 0
    simp only [d_tw, Submodule.coe_zero, Pi.zero_apply, d, Pi.sub_apply, sub_eq_zero,
      Matrix.cons_val_zero] at h0
    exact h0
  refine ⟨h_uniq, fun hh_nonneg ⟨t_hpos, hh_pos⟩ u hu_c2 hu_per hu_eq t₀ ↦ ?_⟩
  obtain ⟨ψ, ψ', hψ_d, hψ'_d, hψ_end, hψ'_end, hψ_pos⟩ :=
    exists_pos_adjoint_green_sol hc hm_cont hm_per hm_pos hm_mem t₀
  have hu_d1 : ∀ t, HasDerivAt u (deriv u t) t := fun t ↦
    (hu_c2.differentiable (by norm_num) t).hasDerivAt
  have hu_d2 : ∀ t, HasDerivAt (deriv u) (h t - c * deriv u t - m t * u t) t := fun t ↦ by
    have hdd := ((contDiff_succ_iff_deriv.1 hu_c2).2.2.differentiable one_ne_zero t).hasDerivAt
    refine hdd.congr_deriv ?_
    linarith [hu_eq t]
  have h_ibp_deriv : ∀ t, HasDerivAt (fun s ↦ ψ s * deriv u s - ψ' s * u s + c * (ψ s * u s))
      (ψ t * h t) t := fun t ↦ by
    have h1 := (hψ_d t).mul (hu_d2 t)
    have h2 := (hψ'_d t).mul (hu_d1 t)
    have h3 := ((hψ_d t).mul (hu_d1 t)).const_mul c
    refine ((h1.sub h2).add h3).congr_deriv ?_
    ring
  have h_ψh_cont : Continuous (fun t ↦ ψ t * h t) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hψ_d t).continuousAt).mul hh_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := t₀) (b := t₀ + 2 * Real.pi) (fun t _ ↦ h_ibp_deriv t)
    (h_ψh_cont.intervalIntegrable t₀ (t₀ + 2 * Real.pi))
  have hu_per' : deriv u (t₀ + 2 * Real.pi) = deriv u t₀ := by
    have hcomp := congrArg (fun f : ℝ → ℝ ↦ deriv f t₀)
      (funext fun s ↦ hu_per s : (fun s ↦ u (s + 2 * Real.pi)) = u)
    simpa only [deriv_comp_add_const] using hcomp
  have h_rep : ∫ t in t₀..(t₀ + 2 * Real.pi), ψ t * h t = u t₀ := by
    rw [hftc, hu_per t₀, hu_per', hψ_end]
    have h_bdry : (ψ t₀ * deriv u t₀ - ψ' (t₀ + 2 * Real.pi) * u t₀ + c * (ψ t₀ * u t₀)) -
        (ψ t₀ * deriv u t₀ - ψ' t₀ * u t₀ + c * (ψ t₀ * u t₀)) =
        (ψ' t₀ - ψ' (t₀ + 2 * Real.pi)) * u t₀ := by ring
    rw [h_bdry, hψ'_end, one_mul]
  rw [← h_rep]
  set n : ℤ := ⌊(t_hpos - t₀) / (2 * Real.pi)⌋
  set t_in : ℝ := t_hpos - (n : ℝ) * (2 * Real.pi)
  have hfl := Int.floor_le ((t_hpos - t₀) / (2 * Real.pi))
  have hlt := Int.lt_floor_add_one ((t_hpos - t₀) / (2 * Real.pi))
  rw [le_div_iff₀ h2pi] at hfl
  rw [div_lt_iff₀ h2pi] at hlt
  have ht_in_mem : t_in ∈ Icc t₀ (t₀ + 2 * Real.pi) := ⟨by linarith, by linarith⟩
  have hh_in_pos : 0 < h t_in := by
    have hp := hh_per.int_mul n t_in
    rw [show t_in + (n : ℝ) * (2 * Real.pi) = t_hpos by dsimp [t_in]; ring] at hp
    rwa [← hp]
  exact intervalIntegral.integral_pos (by linarith [h2pi]) h_ψh_cont.continuousOn
    (fun t ht ↦ mul_nonneg (hψ_pos t (Ioc_subset_Icc_self ht)).le (hh_nonneg t))
    ⟨t_in, ht_in_mem, mul_pos (hψ_pos t_in ht_in_mem) hh_in_pos⟩

/-- **Boundary-sharpness witness (`c = 0`, `m ≡ 1 / 4`).** The undamped harmonic equation
`u''(t) + (1 / 4) u(t) = 0` admits the nontrivial solution `u(t) = sin (t / 2)` having two zeros
`u(0) = 0` and `u(2π) = 0` at separation `2π`, showing that the strict inequality `< (1 + c²) / 4`
in `ODE.MemDampedTorresSet ⊤ c` is sharp. -/
theorem witness_undamped_quarter_sin_two_zeros :
    let u : ℝ → ℝ := fun t ↦ Real.sin (t / 2)
    ContDiff ℝ 2 u ∧
      (∀ t, deriv (deriv u) t + (1 / 4 : ℝ) * u t = 0) ∧
      u 0 = 0 ∧ u (2 * Real.pi) = 0 ∧ ∃ t ∈ Ioo 0 (2 * Real.pi), u t ≠ 0 := by
  intro u
  have hu_c2 : ContDiff ℝ 2 u := Real.contDiff_sin.comp (contDiff_id.div_const 2)
  have hu_d1 : ∀ t, deriv u t = (1 / 2 : ℝ) * Real.cos (t / 2) := fun t ↦ by
    have hd : HasDerivAt u ((1 / 2 : ℝ) * Real.cos (t / 2)) t := by
      have h1 := (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)
      simpa [u, Function.comp_def, mul_comm] using h1
    exact hd.deriv
  have hu_eq : ∀ t, deriv (deriv u) t + (1 / 4 : ℝ) * u t = 0 := fun t ↦ by
    rw [show deriv u = fun s ↦ (1 / 2 : ℝ) * Real.cos (s / 2) from funext hu_d1]
    have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.cos (s / 2))
        (-(1 / 4 : ℝ) * Real.sin (t / 2)) t := by
      have hc := (Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)
      have hc' : HasDerivAt (fun s ↦ Real.cos (s / 2)) (-(1 / 2 : ℝ) * Real.sin (t / 2)) t := by
        simpa [Function.comp_def, mul_comm] using hc
      refine (hc'.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    rw [hd2.deriv]; dsimp [u]; ring
  refine ⟨hu_c2, hu_eq, by simp [u], by simp [u], Real.pi,
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
  simp [u]

/-- **Concrete `[Nontrivial]` active-regime witness (`c = 1`, `m ≡ 1 / 8`, `h(t) = 1 + cos t`).**
Shows that:
1) `ODE.MemDampedTorresSet ⊤ 1 (fun _ ↦ 1 / 8)` holds (`1 / 8 < (1 + 1²) / 4 = 1 / 2`);
2) the monodromy matrix `M` of `u'' + u' + (1 / 8) u = 0` satisfies `M.det ∈ (0, 1)`,
   `0 < 1 + M.trace + M.det`, and `0 < 1 - M.trace + M.det`;
3) the unique `2π`-periodic `C²` solution of `u'' + u' + (1 / 8) u = 1 + cos t` is strictly
   positive everywhere on `ℝ`. -/
theorem witness_damped_eighth_schurCohn_and_pos :
    let m : ℝ → ℝ := fun _ ↦ 1 / 8
    let h : ℝ → ℝ := fun t ↦ 1 + Real.cos t
    let M := TauCeti.monodromyOp (fun _ ↦ Matrix.of ![![(0 : ℝ), 1], ![-(1 / 8 : ℝ), -1]])
      (2 * Real.pi) 0
    MemDampedTorresSet ⊤ 1 m ∧
      (M.det ∈ Ioo 0 1 ∧ 0 < 1 + M.trace + M.det ∧ 0 < 1 - M.trace + M.det) ∧
      ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧
        (∀ t, deriv (deriv u) t + deriv u t + m t * u t = h t) ∧ ∀ t, 0 < u t := by
  intro m h M
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set μ : Measure ℝ := Measure.restrict volume (Ioo 0 (2 * Real.pi))
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have h1 : μ univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  have hm_mem_lp : MemLp m ⊤ μ := memLp_const (1 / 8 : ℝ)
  have hm_norm : (eLpNorm m ⊤ μ).toReal = 1 / 8 := by
    rw [eLpNorm_exponent_top hm_mem_lp.aestronglyMeasurable, eLpNormEssSup_const _ hμ_ne]
    simp
  have hm_torres : MemDampedTorresSet ⊤ 1 m := by
    refine ⟨le_top, IsPosPeriodicAE.of_pos_on_Ioo h2pi (fun _ _ ↦ by norm_num), hm_mem_lp, ?_⟩
    rw [hm_norm, dampedTorresBound_top]
    norm_num
  have hSC := schurCohn_monodromy_of_le_dampedTorres (by norm_num : (0 : ℝ) < 1)
    continuous_const (fun _ ↦ rfl) (fun _ ↦ by norm_num) hm_torres
    continuous_const (fun _ ↦ rfl) (fun _ ↦ le_rfl)
  have hSC_full : M.det ∈ Ioo 0 1 ∧ 0 < 1 + M.trace + M.det ∧ 0 < 1 - M.trace + M.det :=
    ⟨hSC.1, hSC.2.1, hSC.2.2 (fun _ ↦ by norm_num)
      (IsPosPeriodicAE.of_pos_on_Ioo h2pi (fun _ _ ↦ by norm_num))⟩
  have hh_cont : Continuous h := continuous_const.add Real.continuous_cos
  have hh_per : Function.Periodic h (2 * Real.pi) := fun t ↦ by
    dsimp [h]; rw [Real.cos_add_two_pi]
  have h_antimax := existsUnique_periodic_sol_and_pos_of_dampedTorres (by norm_num : (0 : ℝ) < 1)
    continuous_const (fun _ ↦ rfl) (fun _ ↦ by norm_num) hm_torres hh_cont hh_per
  obtain ⟨u, ⟨hu_c2, hu_per, hu_eq⟩, _⟩ := h_antimax.1
  have hu_pos := h_antimax.2 (fun t ↦ by dsimp [h]; linarith [Real.neg_one_le_cos t])
    ⟨0, by dsimp [h]; norm_num⟩ u hu_c2 hu_per hu_eq
  refine ⟨hm_torres, hSC_full, u, hu_c2, hu_per, ?_, hu_pos⟩
  intro t
  simpa only [one_mul] using hu_eq t

end AntiMaximumAndWitnesses

end ODE
