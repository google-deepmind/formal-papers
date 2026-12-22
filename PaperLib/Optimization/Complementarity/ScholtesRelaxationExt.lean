module

public import PaperLib.Optimization.Complementarity.MPEC
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences

/-!
# Scholtes Global Relaxation Convergence under MPEC-MFCQ

Convergence of Scholtes global relaxation iterates (`P.scholtesRelaxation (τ k)`) to Clarke
stationarity under `HasMPECMFCQ`:

1. **General `ε_k`-inexact Scholtes KKT convergence**: any accumulation point of `ε_k`-inexact
   KKT points of `P.scholtesRelaxation (τ k)` with `τ k → 0+` and `ε = O(τ^2)` at which
   `HasMPECMFCQ` holds and the objective and constraint derivatives are continuous is MPEC-feasible
   and Clarke stationary (`isCStationary_of_scholtes_inexact_of_continuousAt_of_hasMPECMFCQ`),
   together with $C^1$ (`isCStationary_of_scholtes_inexact_of_hasMPECMFCQ`), explicit
   quadratic-bound (`isCStationary_of_scholtes_inexact_of_le_sq_of_hasMPECMFCQ`), and exact-KKT
   (`isCStationary_of_scholtes_kkt_of_hasMPECMFCQ`) specializations.
2. **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: a smooth MPEC satisfying
   `HasRelaxedMPECMFCQ` (but not `HasMPECMFCQ`) whose exact Scholtes KKT sequence converges to a
   feasible point that is not even weakly stationary.

## References

* Yaru Qian, Qingna Li, Alain Zemkoho, *Global relaxation-based LP-Newton method for multiple
  hyperparameter selection in support vector classification with feature selection*,
  arXiv:2312.10848 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology BigOperators

namespace Optimization

namespace MPEC

section ScholtesConvergence

private lemma mpec_sum_split_set {α M : Type*} [Fintype α] [AddCommMonoid M] (S : Set α)
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ Sᶜ)] (f : α → M) :
    ∑ x : α, f x = (∑ x : S, f x.val) + ∑ x : ↥(Sᶜ), f x.val := by
  rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S)
    (Sum.elim (fun x : S ↦ f x.val) (fun x : ↥(Sᶜ) ↦ f x.val)) f
    (fun z ↦ by rcases z with x | x <;> rfl), Fintype.sum_sum_type]
  congr 1

private lemma mpec_scholtes_feasible_of_tendsto {E ιIneq ιComp : Type*}
    {P : MPEC E ιIneq ιComp} [TopologicalSpace E] {v : ℕ → E} {τ ε : ℕ → ℝ}
    {u : ℕ → ιComp → ℝ} {vStar : E}
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hv_lim : Tendsto v atTop (𝓝 vStar))
    (hg_cont : ∀ j, ContinuousAt (P.ineqCon j) vStar)
    (hG_cont : ∀ i, ContinuousAt (P.compG i) vStar)
    (hH_cont : ∀ i, ContinuousAt (P.compH i) vStar)
    (hg_nn : ∀ k j, 0 ≤ P.ineqCon j (v k))
    (hG_nn : ∀ k i, 0 ≤ P.compG i (v k)) (hH_nn : ∀ k i, 0 ≤ P.compH i (v k))
    (hu_nn : ∀ k i, 0 ≤ u k i)
    (hu_eq : ∀ k i, |u k i - (τ k - P.compG i (v k) * P.compH i (v k))| ≤ ε k) :
    P.IsFeasible vStar := by
  have hgStar : ∀ j, 0 ≤ P.ineqCon j vStar := fun j ↦
    ge_of_tendsto' ((hg_cont j).tendsto.comp hv_lim) fun k ↦ hg_nn k j
  have hGStar : ∀ i, 0 ≤ P.compG i vStar := fun i ↦
    ge_of_tendsto' ((hG_cont i).tendsto.comp hv_lim) fun k ↦ hG_nn k i
  have hHStar : ∀ i, 0 ≤ P.compH i vStar := fun i ↦
    ge_of_tendsto' ((hH_cont i).tendsto.comp hv_lim) fun k ↦ hH_nn k i
  refine ⟨hgStar, hGStar, hHStar, fun i ↦ ?_⟩
  have hprod_lim : Tendsto (fun k ↦ P.compG i (v k) * P.compH i (v k)) atTop
      (𝓝 (P.compG i vStar * P.compH i vStar)) :=
    ((hG_cont i).tendsto.comp hv_lim).mul ((hH_cont i).tendsto.comp hv_lim)
  have hprod_le : ∀ k, P.compG i (v k) * P.compH i (v k) ≤ τ k + ε k := fun k ↦ by
    have h2 := (abs_le.1 (hu_eq k i)).2
    linarith [hu_nn k i]
  exact le_antisymm
    (le_of_tendsto_of_tendsto' hprod_lim (by simpa using hτ_lim.add hε_lim) hprod_le)
    (mul_nonneg (hGStar i) (hHStar i))

private lemma mpec_scholtes_inactive_ineq_le {a b ε : ℕ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha_lim : Tendsto a atTop (𝓝 a₀)) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ k, min (b k) (a k) ≤ ε k) : ∀ᶠ k in atTop, b k ≤ ε k := by
  filter_upwards [ha_lim.eventually (Ioi_mem_nhds (half_lt_self ha₀)),
    hε_lim.eventually (Iio_mem_nhds (half_pos ha₀))] with k ha hε
  exact (min_le_iff.1 (hmin k)).resolve_right (not_le.2 (hε.trans ha))

private lemma mpec_scholtes_wrong_side_bound {lam1 lam2 lamGH u g h τ ε : ℕ → ℝ}
    {g₀ C₀ : ℝ} (hg₀ : 0 < g₀) (hg_lim : Tendsto g atTop (𝓝 g₀))
    (hh_lim : Tendsto h atTop (𝓝 0)) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hε_sq : ∀ᶠ k in atTop, ε k ≤ C₀ * (τ k) ^ 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (hε_nn : ∀ k, 0 ≤ ε k)
    (hlam1 : ∀ k, 0 ≤ lam1 k) (hlamGH : ∀ k, 0 ≤ lamGH k) (hh_nn : ∀ k, 0 ≤ h k)
    (hmin1 : ∀ k, min (lam1 k) (g k) ≤ ε k) (hmin2 : ∀ k, min (lam2 k) (h k) ≤ ε k)
    (hminGH : ∀ k, min (lamGH k) (u k) ≤ ε k)
    (hu_eq : ∀ k, |u k - (τ k - g k * h k)| ≤ ε k) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧ (∀ k, 0 ≤ b k) ∧
      ∀ᶠ k in atTop, |lam1 k - lamGH k * h k| ≤ a k + b k * |lam2 k - lamGH k * g k| := by
  let b : ℕ → ℝ := fun k ↦ h k / (g₀ / 2)
  let a : ℕ → ℝ := fun k ↦ ε k + h k * ε k + b k * ε k
  have hb_lim : Tendsto b atTop (𝓝 0) := by simpa [b] using hh_lim.div_const (g₀ / 2)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (hε_lim.add (hh_lim.mul hε_lim)).add (hb_lim.mul hε_lim)
  refine ⟨a, b, ha_lim, hb_lim, fun k ↦ div_nonneg (hh_nn k) (half_pos hg₀).le, ?_⟩
  have hC1 : ∀ᶠ k in atTop, C₀ * τ k < 1 / 4 := (hτ_lim.const_mul C₀).eventually
    (Iio_mem_nhds (by simpa only [mul_zero] using (by norm_num : (0 : ℝ) < 1 / 4)))
  have hC2 : ∀ᶠ k in atTop, C₀ * τ k < 1 / (4 * (g₀ + 1)) := (hτ_lim.const_mul C₀).eventually
    (Iio_mem_nhds (by simpa only [mul_zero] using div_pos one_pos (by linarith : 0 < 4 * (g₀ + 1))))
  filter_upwards [mpec_scholtes_inactive_ineq_le hg₀ hg_lim hε_lim hmin1,
    hg_lim.eventually (Ioi_mem_nhds (half_lt_self hg₀)),
    hg_lim.eventually (Iio_mem_nhds (lt_add_one g₀)), hε_sq, hC1, hC2] with
    k hlam1_le hg_lo hg_hi hε_b hC1 hC2
  have hb_nn : 0 ≤ b k := div_nonneg (hh_nn k) (half_pos hg₀).le
  by_cases hGH : lamGH k ≤ ε k
  · have hprod : lamGH k * h k ≤ h k * ε k := by
      rw [mul_comm (h k)]; exact mul_le_mul_of_nonneg_right hGH (hh_nn k)
    have hnn : 0 ≤ b k * ε k + b k * |lam2 k - lamGH k * g k| :=
      add_nonneg (mul_nonneg hb_nn (hε_nn k)) (mul_nonneg hb_nn (abs_nonneg _))
    have h_abs : |lam1 k - lamGH k * h k| ≤ ε k + h k * ε k := abs_le.2
      ⟨by linarith [hlam1 k, hε_nn k],
       by linarith [mul_nonneg (hlamGH k) (hh_nn k), mul_nonneg (hh_nn k) (hε_nn k)]⟩
    linarith [show a k = ε k + h k * ε k + b k * ε k from rfl]
  · have hu_le : u k ≤ ε k := (min_le_iff.1 (hminGH k)).resolve_left (not_le.2 (not_le.1 hGH))
    have h2ε : 2 * ε k ≤ τ k / 2 := by
      have h1 : ε k ≤ (1 / 4) * τ k := hε_b.trans (by nlinarith [hτ_pos k])
      linarith
    have hε_lt : ε k < τ k / (2 * (g₀ + 1)) := by
      have h1 : ε k ≤ (C₀ * τ k) * τ k := by nlinarith
      have h2 : (C₀ * τ k) * τ k < (1 / (4 * (g₀ + 1))) * τ k :=
        mul_lt_mul_of_pos_right hC2 (hτ_pos k)
      have h3 : (1 / (4 * (g₀ + 1))) * τ k ≤ τ k / (2 * (g₀ + 1)) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (hτ_pos k).le (by linarith) (by linarith)
      exact h1.trans_lt (h2.trans_le h3)
    have hgh_ge : τ k / 2 ≤ g k * h k := by linarith [(abs_le.1 (hu_eq k)).1]
    have hh_gt : ε k < h k := by
      have hg_pos : 0 < g k := (half_pos hg₀).trans hg_lo
      have hdiv : (τ k / 2) / g k ≤ h k := (div_le_iff₀ hg_pos).2 (by linarith)
      have hdiv2 : τ k / (2 * (g₀ + 1)) < (τ k / 2) / g k := by
        rw [div_lt_div_iff₀ (by linarith) hg_pos]; nlinarith [hτ_pos k]
      exact hε_lt.trans (hdiv2.trans_le hdiv)
    have hlam2_le : lam2 k ≤ ε k := (min_le_iff.1 (hmin2 k)).resolve_right (not_le.2 hh_gt)
    have hGHg_le : lamGH k * g k ≤ ε k + |lam2 k - lamGH k * g k| := by
      have hsub : lamGH k * g k = lam2 k - (lam2 k - lamGH k * g k) := by ring
      linarith [neg_abs_le (lam2 k - lamGH k * g k)]
    have hGH_le : lamGH k ≤ (ε k + |lam2 k - lamGH k * g k|) / (g₀ / 2) :=
      (le_div_iff₀ (half_pos hg₀)).2
        ((mul_le_mul_of_nonneg_left hg_lo.le (hlamGH k)).trans hGHg_le)
    have hGHh_le : lamGH k * h k ≤ b k * (ε k + |lam2 k - lamGH k * g k|) := by
      calc lamGH k * h k ≤ ((ε k + |lam2 k - lamGH k * g k|) / (g₀ / 2)) * h k :=
            mul_le_mul_of_nonneg_right hGH_le (hh_nn k)
        _ = b k * (ε k + |lam2 k - lamGH k * g k|) := by dsimp only [b]; ring
    have ha_eq : a k = ε k + h k * ε k + b k * ε k := rfl
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [hlam1 k, hε_nn k, mul_nonneg (hh_nn k) (hε_nn k),
        mul_nonneg hb_nn (hε_nn k), mul_nonneg hb_nn (abs_nonneg (lam2 k - lamGH k * g k))]
    · linarith [mul_nonneg (hlamGH k) (hh_nn k), mul_nonneg (hh_nn k) (hε_nn k),
        mul_nonneg hb_nn (hε_nn k), mul_nonneg hb_nn (abs_nonneg (lam2 k - lamGH k * g k))]

private lemma mpec_scholtes_impossible_opp_sign {lam1 lam2 lamGH u g h τ ε : ℕ → ℝ}
    {γ₀ ν₀ C₀ : ℝ} (hγ₀ : 0 < γ₀) (hν₀ : ν₀ < 0) (_hC₀ : 0 < C₀)
    (hh_lim : Tendsto h atTop (𝓝 0)) (hτ_pos : ∀ k, 0 < τ k)
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hε_sq : ∀ᶠ k in atTop, ε k ≤ C₀ * (τ k) ^ 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (hε_nn : ∀ k, 0 ≤ ε k)
    (hlam2 : ∀ k, 0 ≤ lam2 k) (hlamGH : ∀ k, 0 ≤ lamGH k)
    (_hg_nn : ∀ k, 0 ≤ g k) (hh_nn : ∀ k, 0 ≤ h k)
    (hmin1 : ∀ k, min (lam1 k) (g k) ≤ ε k) (hminGH : ∀ k, min (lamGH k) (u k) ≤ ε k)
    (hu_eq : ∀ k, |u k - (τ k - g k * h k)| ≤ ε k)
    (hγ_lim : Tendsto (fun k ↦ lam1 k - lamGH k * h k) atTop (𝓝 γ₀))
    (hν_lim : Tendsto (fun k ↦ lam2 k - lamGH k * g k) atTop (𝓝 ν₀)) : False := by
  have hsq : Tendsto (fun k ↦ (ε k) ^ 2) atTop (𝓝 0) := by simpa using hε_lim.pow 2
  have hτC : ∀ᶠ k in atTop, 3 * C₀ * τ k < 1 := (hτ_lim.const_mul (3 * C₀)).eventually
    (Iio_mem_nhds (by simpa only [mul_zero] using zero_lt_one : (3 * C₀) * 0 < 1))
  have hγ_ev : ∀ᶠ k in atTop, γ₀ / 2 < lam1 k - lamGH k * h k :=
    hγ_lim.eventually (Ioi_mem_nhds (half_lt_self hγ₀))
  have hν_ev : ∀ᶠ k in atTop, lam2 k - lamGH k * g k < ν₀ / 2 :=
    hν_lim.eventually (Iio_mem_nhds (by linarith : ν₀ < ν₀ / 2))
  have hε1_ev : ∀ᶠ k in atTop, ε k < γ₀ / 2 :=
    hε_lim.eventually (Iio_mem_nhds (half_pos hγ₀))
  have hε2_ev : ∀ᶠ k in atTop, (ε k) ^ 2 < (-ν₀) / 2 :=
    hsq.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (-ν₀) / 2))
  have hh1_ev : ∀ᶠ k in atTop, h k ≤ 1 :=
    (hh_lim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).mono fun _ hx ↦ hx.le
  have hcontra : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [hγ_ev, hν_ev, hε1_ev, hε2_ev, hh1_ev, hε_sq, hτC] with
      k hγ hν hε1 hε2 hh1 hεb hτs
    have hlam1_gt : ε k < lam1 k := by linarith [mul_nonneg (hlamGH k) (hh_nn k)]
    have hg_le : g k ≤ ε k := (min_le_iff.1 (hmin1 k)).resolve_left (not_le.2 hlam1_gt)
    have hGHε_gt : (-ν₀) / 2 < lamGH k * ε k :=
      (by linarith [hlam2 k] : (-ν₀) / 2 < lamGH k * g k).trans_le
        (mul_le_mul_of_nonneg_left hg_le (hlamGH k))
    have hGH_gt : ε k < lamGH k := by
      by_contra hle
      have h1 : lamGH k * ε k ≤ (ε k) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_right (not_lt.1 hle) (hε_nn k)
      linarith
    have hu_le : u k ≤ ε k := (min_le_iff.1 (hminGH k)).resolve_left (not_le.2 hGH_gt)
    have hgh_lo : τ k - 2 * ε k ≤ g k * h k := by linarith [(abs_le.1 (hu_eq k)).1]
    have hgh_hi : g k * h k ≤ ε k * h k := mul_le_mul_of_nonneg_right hg_le (hh_nn k)
    have hτ_le : τ k ≤ 3 * C₀ * (τ k) ^ 2 := by
      have hε3 : ε k * (2 + h k) ≤ ε k * 3 :=
        mul_le_mul_of_nonneg_left (by linarith : 2 + h k ≤ 3) (hε_nn k)
      nlinarith
    have hτ_lt : 3 * C₀ * (τ k) ^ 2 < τ k := by nlinarith [hτ_pos k, hτs]
    linarith
  exact hcontra.exists.elim fun _ h ↦ h

private lemma mpec_norm_sum_smul_sub_le {κ F : Type*} [Fintype κ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : κ → ℝ} {d₁ d₂ : κ → F} {δ : ℝ} (hδ : ∀ i, ‖d₁ i - d₂ i‖ ≤ δ) :
    ‖∑ i, w i • (d₁ i - d₂ i)‖ ≤ δ * ∑ i, |w i| := by
  calc ‖∑ i, w i • (d₁ i - d₂ i)‖ ≤ ∑ i, ‖w i • (d₁ i - d₂ i)‖ := norm_sum_le _ _
    _ = ∑ i, |w i| * ‖d₁ i - d₂ i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, |w i| * δ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)
    _ = δ * ∑ i, |w i| := by rw [← Finset.sum_mul, mul_comm]

private lemma mpec_wrong_side_sum_norm_le {ιComp F : Type*} [Fintype ιComp]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S₁ S₂ T : Set ιComp}
    [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    (e : S₁ ≃ S₂) (he : ∀ x, (e x).val = x.val) (hsub : S₂ ⊆ T)
    {w₁ w₂ : ιComp → ℝ} {D : ιComp → F} {a b : S₂ → ℝ} {S c : ℝ}
    (hb_nn : ∀ i, 0 ≤ b i) (hS_le : ∀ i : T, |w₂ i.val| ≤ S)
    (hw_le : ∀ i : S₂, |w₁ i.val| ≤ a i + b i * |w₂ i.val|)
    (ha_sum : ∑ i : S₂, a i * ‖D i.val‖ ≤ 1)
    (hb_sum : ∑ i : S₂, b i * ‖D i.val‖ ≤ c / 8) (hS_nn : 0 ≤ S) :
    ‖∑ i : S₁, w₁ i.val • D i.val‖ ≤ 1 + (c / 8) * S := by
  calc ‖∑ i : S₁, w₁ i.val • D i.val‖ ≤ ∑ i : S₁, ‖w₁ i.val • D i.val‖ := norm_sum_le _ _
    _ = ∑ i : S₂, |w₁ i.val| * ‖D i.val‖ := by
        rw [← Fintype.sum_equiv e (fun x ↦ ‖w₁ x.val • D x.val‖)
          (fun y ↦ |w₁ y.val| * ‖D y.val‖) (fun x ↦ by rw [he x, norm_smul, Real.norm_eq_abs])]
    _ ≤ ∑ i : S₂, (a i + b i * |w₂ i.val|) * ‖D i.val‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_le i) (norm_nonneg _)
    _ ≤ ∑ i : S₂, (a i * ‖D i.val‖ + (b i * ‖D i.val‖) * S) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hm := mul_le_mul_of_nonneg_left (hS_le ⟨i.val, hsub i.property⟩)
            (mul_nonneg (hb_nn i) (norm_nonneg (D i.val)))
          linarith [show (a i + b i * |w₂ i.val|) * ‖D i.val‖ =
            a i * ‖D i.val‖ + (b i * ‖D i.val‖) * |w₂ i.val| from by ring]
    _ = (∑ i : S₂, a i * ‖D i.val‖) + (∑ i : S₂, b i * ‖D i.val‖) * S := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ 1 + (c / 8) * S := add_le_add ha_sum (mul_le_mul_of_nonneg_right hb_sum hS_nn)

private lemma mpec_deriv_diff_eventually {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite κ] {F : κ → E → ℝ} {v : ℕ → E} {vStar : E} {δ : ℝ} (hδ : 0 < δ)
    (hv_lim : Tendsto v atTop (𝓝 vStar)) (hF : ∀ i, ContinuousAt (fderiv ℝ (F i)) vStar) :
    ∀ᶠ k in atTop, ∀ i : κ, ‖fderiv ℝ (F i) vStar - fderiv ℝ (F i) (v k)‖ ≤ δ :=
  Filter.eventually_all.2 fun i ↦ by
    have ht : Tendsto (fun k ↦ ‖fderiv ℝ (F i) vStar - fderiv ℝ (F i) (v k)‖) atTop (𝓝 0) := by
      simpa [sub_self, norm_zero] using
        ((tendsto_const_nhds (x := fderiv ℝ (F i) vStar)).sub ((hF i).tendsto.comp hv_lim)).norm
    exact ht.eventually (Iic_mem_nhds hδ)

private lemma mpec_sum_mul_norm_eventually {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] {a : κ → ℕ → ℝ} {F : κ → E → ℝ} {v : ℕ → E} {vStar : E} {bound : ℝ}
    (hb : 0 < bound) (hv_lim : Tendsto v atTop (𝓝 vStar))
    (ha_lim : ∀ i, Tendsto (a i) atTop (𝓝 0))
    (hF : ∀ i, ContinuousAt (fderiv ℝ (F i)) vStar) :
    ∀ᶠ k in atTop, ∑ i : κ, a i k * ‖fderiv ℝ (F i) (v k)‖ ≤ bound := by
  have ht : Tendsto (fun k ↦ ∑ i : κ, a i k * ‖fderiv ℝ (F i) (v k)‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      (ha_lim i).mul ((hF i).tendsto.comp hv_lim).norm
  exact ht.eventually (Iic_mem_nhds hb)

private lemma mpec_scholtes_S_bound {E ιIneq ιComp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιIneq] [Fintype ιComp] (P : MPEC E ιIneq ιComp) {vStar : E}
    (hvStar : P.IsFeasible vStar) (hMFCQ : P.HasMPECMFCQ vStar)
    (hf_deriv : ContinuousAt (fderiv ℝ P.obj) vStar)
    (hg_deriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) vStar)
    (hG_deriv : ∀ i, ContinuousAt (fderiv ℝ (P.compG i)) vStar)
    (hH_deriv : ∀ i, ContinuousAt (fderiv ℝ (P.compH i)) vStar)
    {v : ℕ → E} {ε : ℕ → ℝ} {lamG : ℕ → ιIneq → ℝ} {γ ν : ℕ → ιComp → ℝ}
    (hv_lim : Tendsto v atTop (𝓝 vStar)) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hlamG_nn : ∀ k j, 0 ≤ lamG k j)
    (hstat : ∀ k, ‖fderiv ℝ P.obj (v k) - (∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k)) -
      (∑ i, γ k i • fderiv ℝ (P.compG i) (v k)) -
      (∑ i, ν k i • fderiv ℝ (P.compH i) (v k))‖ ≤ ε k)
    (hlamG_out : ∀ j ∉ P.igSet vStar, ∀ᶠ k in atTop, lamG k j ≤ ε k)
    {aH bH : P.iHSet vStar → ℕ → ℝ} {aG bG : P.iGSet vStar → ℕ → ℝ}
    (haH_lim : ∀ i, Tendsto (aH i) atTop (𝓝 0)) (hbH_lim : ∀ i, Tendsto (bH i) atTop (𝓝 0))
    (hbH_nn : ∀ i k, 0 ≤ bH i k)
    (hγ_le : ∀ i, ∀ᶠ k in atTop, |γ k i.val| ≤ aH i k + bH i k * |ν k i.val|)
    (haG_lim : ∀ i, Tendsto (aG i) atTop (𝓝 0)) (hbG_lim : ∀ i, Tendsto (bG i) atTop (𝓝 0))
    (hbG_nn : ∀ i k, 0 ≤ bG i k)
    (hν_le : ∀ i, ∀ᶠ k in atTop, |ν k i.val| ≤ aG i k + bG i k * |γ k i.val|) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop, (∀ j ∈ P.igSet vStar, lamG k j ≤ M) ∧
      (∀ i ∈ P.iGSet vStar ∪ P.iGHSet vStar, |γ k i| ≤ M) ∧
      (∀ i ∈ P.iHSet vStar ∪ P.iGHSet vStar, |ν k i| ≤ M) := by
  classical
  let S_g : Set ιIneq := P.igSet vStar
  let S_G : Set ιComp := P.iGSet vStar ∪ P.iGHSet vStar
  let S_H : Set ιComp := P.iHSet vStar ∪ P.iGHSet vStar
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_le_norm_of_positiveLinearIndependent hMFCQ
  let S : ℕ → ℝ :=
      fun k ↦ (∑ j : S_g, lamG k j.val) + (∑ i : S_G, |γ k i.val|) + ∑ i : S_H, |ν k i.val|
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ add_nonneg
    (add_nonneg (Finset.sum_nonneg fun j _ ↦ hlamG_nn k j.val)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hmemH : ∀ i : ιComp, i ∈ S_Gᶜ ↔ i ∈ P.iHSet vStar := fun i ↦
    ⟨fun hi ↦ (hvStar.mem_iGSet_or_iHSet_or_iGHSet i).elim (fun hG ↦ absurd (Or.inl hG) hi)
      (fun h ↦ h.elim id fun hGH ↦ absurd (Or.inr hGH) hi),
      fun hH hU ↦ by
        rcases hU with hG | hGH
        · linarith [hH.1, hG.1]
        · linarith [hH.1, hGH.1]⟩
  have hmemG : ∀ i : ιComp, i ∈ S_Hᶜ ↔ i ∈ P.iGSet vStar := fun i ↦
    ⟨fun hi ↦ (hvStar.mem_iGSet_or_iHSet_or_iGHSet i).elim id
      (fun h ↦ h.elim (fun hH ↦ absurd (Or.inl hH) hi) fun hGH ↦ absurd (Or.inr hGH) hi),
      fun hG hU ↦ by
        rcases hU with hH | hGH
        · linarith [hG.2, hH.2]
        · linarith [hG.2, hGH.2]⟩
  have hout_g : ∀ᶠ k in atTop,
      ∑ j : ↥(S_gᶜ), lamG k j.val * ‖fderiv ℝ (P.ineqCon j.val) (v k)‖ ≤ 1 := by
    have hterm : ∀ j : ↥(S_gᶜ),
        Tendsto (fun k ↦ lamG k j.val * ‖fderiv ℝ (P.ineqCon j.val) (v k)‖) atTop (𝓝 0) :=
      fun j ↦ by
      have hlim : Tendsto (fun k ↦ ε k * ‖fderiv ℝ (P.ineqCon j.val) (v k)‖) atTop (𝓝 0) := by
        simpa using hε_lim.mul (((hg_deriv j.val).tendsto.comp hv_lim).norm)
      exact squeeze_zero' (Eventually.of_forall fun k ↦ mul_nonneg (hlamG_nn k j.val)
          (norm_nonneg _))
        ((hlamG_out j.val j.property).mono fun k hk ↦ mul_le_mul_of_nonneg_right hk
            (norm_nonneg _)) hlim
    have ht : Tendsto (fun k ↦ ∑ j : ↥(S_gᶜ),
        lamG k j.val * ‖fderiv ℝ (P.ineqCon j.val) (v k)‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  let M : ℝ := (‖fderiv ℝ P.obj vStar‖ + 5) / (c / 2)
  refine ⟨M, div_nonneg (by positivity) (half_pos hc_pos).le, ?_⟩
  filter_upwards [mpec_deriv_diff_eventually (by positivity : 0 < c / 4) hv_lim
      (fun j : S_g ↦ hg_deriv j.val),
    mpec_deriv_diff_eventually (by positivity : 0 < c / 4) hv_lim (fun i : S_G ↦ hG_deriv i.val),
    mpec_deriv_diff_eventually (by positivity : 0 < c / 4) hv_lim (fun i : S_H ↦ hH_deriv i.val),
    hout_g,
    mpec_sum_mul_norm_eventually zero_lt_one hv_lim haH_lim
        (fun i : P.iHSet vStar ↦ hG_deriv i.val),
    mpec_sum_mul_norm_eventually (by positivity : 0 < c / 8) hv_lim hbH_lim
      (fun i : P.iHSet vStar ↦ hG_deriv i.val),
    mpec_sum_mul_norm_eventually zero_lt_one hv_lim haG_lim
        (fun i : P.iGSet vStar ↦ hH_deriv i.val),
    mpec_sum_mul_norm_eventually (by positivity : 0 < c / 8) hv_lim hbG_lim
      (fun i : P.iGSet vStar ↦ hH_deriv i.val),
    (hf_deriv.tendsto.comp hv_lim).norm.eventually (Iic_mem_nhds (lt_add_one _)),
    hε_lim.eventually (Iic_mem_nhds zero_lt_one),
    Filter.eventually_all.2 hγ_le, Filter.eventually_all.2 hν_le] with
    k hDg hDG hDH hg_out haH hbH haG hbG hf_b hε_b hγb hνb
  let sumStar := (∑ j : S_g, lamG k j.val • fderiv ℝ (P.ineqCon j.val) vStar) +
    (∑ i : S_G, γ k i.val • fderiv ℝ (P.compG i.val) vStar) +
    (∑ i : S_H, ν k i.val • fderiv ℝ (P.compH i.val) vStar)
  let sumV := (∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k)) +
    (∑ i, γ k i • fderiv ℝ (P.compG i) (v k)) + (∑ i, ν k i • fderiv ℝ (P.compH i) (v k))
  have hcS : c * S k ≤ ‖sumStar‖ := by
    simpa [S, sumStar, Fintype.sum_sum_type, add_assoc] using hc_bound
      (fun j : S_g ↦ lamG k j.val)
      (Sum.elim (fun i : S_G ↦ γ k i.val) (fun i : S_H ↦ ν k i.val))
      (fun j ↦ hlamG_nn k j.val)
  have hdiff_eq : sumStar - sumV =
      ((∑ j : S_g, lamG k j.val • (fderiv ℝ (P.ineqCon j.val) vStar -
          fderiv ℝ (P.ineqCon j.val) (v k))) +
        (∑ i : S_G, γ k i.val • (fderiv ℝ (P.compG i.val) vStar - fderiv ℝ (P.compG i.val) (v k))) +
        (∑ i : S_H, ν k i.val • (fderiv ℝ (P.compH i.val) vStar -
            fderiv ℝ (P.compH i.val) (v k)))) -
      ((∑ j : ↥(S_gᶜ), lamG k j.val • fderiv ℝ (P.ineqCon j.val) (v k)) +
        (∑ i : ↥(S_Gᶜ), γ k i.val • fderiv ℝ (P.compG i.val) (v k)) +
        (∑ i : ↥(S_Hᶜ), ν k i.val • fderiv ℝ (P.compH i.val) (v k))) := by
    have hg_sp : ∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k) =
        (∑ j : S_g, lamG k j.val • fderiv ℝ (P.ineqCon j.val) (v k)) +
          ∑ j : ↥(S_gᶜ), lamG k j.val • fderiv ℝ (P.ineqCon j.val) (v k) := by
      convert mpec_sum_split_set S_g (fun j ↦ lamG k j • fderiv ℝ (P.ineqCon j) (v k))
    have hG_sp : ∑ i, γ k i • fderiv ℝ (P.compG i) (v k) =
        (∑ i : S_G, γ k i.val • fderiv ℝ (P.compG i.val) (v k)) +
          ∑ i : ↥(S_Gᶜ), γ k i.val • fderiv ℝ (P.compG i.val) (v k) := by
      convert mpec_sum_split_set S_G (fun i ↦ γ k i • fderiv ℝ (P.compG i) (v k))
    have hH_sp : ∑ i, ν k i • fderiv ℝ (P.compH i) (v k) =
        (∑ i : S_H, ν k i.val • fderiv ℝ (P.compH i.val) (v k)) +
          ∑ i : ↥(S_Hᶜ), ν k i.val • fderiv ℝ (P.compH i.val) (v k) := by
      convert mpec_sum_split_set S_H (fun i ↦ ν k i • fderiv ℝ (P.compH i) (v k))
    have hg_sub : (∑ j : S_g, lamG k j.val • fderiv ℝ (P.ineqCon j.val) vStar) -
        (∑ j : S_g, lamG k j.val • fderiv ℝ (P.ineqCon j.val) (v k)) =
        ∑ j : S_g,
          lamG k j.val • (fderiv ℝ (P.ineqCon j.val) vStar - fderiv ℝ (P.ineqCon j.val) (v k)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hG_sub : (∑ i : S_G, γ k i.val • fderiv ℝ (P.compG i.val) vStar) -
        (∑ i : S_G, γ k i.val • fderiv ℝ (P.compG i.val) (v k)) =
        ∑ i : S_G, γ k i.val • (fderiv ℝ (P.compG i.val) vStar -
            fderiv ℝ (P.compG i.val) (v k)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hH_sub : (∑ i : S_H, ν k i.val • fderiv ℝ (P.compH i.val) vStar) -
        (∑ i : S_H, ν k i.val • fderiv ℝ (P.compH i.val) (v k)) =
        ∑ i : S_H, ν k i.val • (fderiv ℝ (P.compH i.val) vStar -
            fderiv ℝ (P.compH i.val) (v k)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    dsimp only [sumStar, sumV]
    rw [hg_sp, hG_sp, hH_sp, ← hg_sub, ← hG_sub, ← hH_sub]; abel
  have hdiff1 : ‖(∑ j : S_g,
        lamG k j.val • (fderiv ℝ (P.ineqCon j.val) vStar - fderiv ℝ (P.ineqCon j.val) (v k))) +
      (∑ i : S_G, γ k i.val • (fderiv ℝ (P.compG i.val) vStar - fderiv ℝ (P.compG i.val) (v k))) +
      (∑ i : S_H, ν k i.val • (fderiv ℝ (P.compH i.val) vStar - fderiv ℝ (P.compH i.val) (v k)))‖ ≤
      (c / 4) * S k := by
    have n1 := mpec_norm_sum_smul_sub_le (w := fun j : S_g ↦ lamG k j.val) hDg
    have n2 := mpec_norm_sum_smul_sub_le (w := fun i : S_G ↦ γ k i.val) hDG
    have n3 := mpec_norm_sum_smul_sub_le (w := fun i : S_H ↦ ν k i.val) hDH
    have habs : ∑ j : S_g, |lamG k j.val| = ∑ j : S_g, lamG k j.val :=
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hlamG_nn k j.val)
    rw [habs] at n1
    have hadd :
        ‖(∑ j : S_g,
              lamG k j.val • (fderiv ℝ (P.ineqCon j.val) vStar -
                  fderiv ℝ (P.ineqCon j.val) (v k))) +
            (∑ i : S_G,
              γ k i.val • (fderiv ℝ (P.compG i.val) vStar - fderiv ℝ (P.compG i.val) (v k))) +
            (∑ i : S_H,
              ν k i.val • (fderiv ℝ (P.compH i.val) vStar - fderiv ℝ (P.compH i.val) (v k)))‖ ≤
          ‖∑ j : S_g,
              lamG k j.val • (fderiv ℝ (P.ineqCon j.val) vStar -
                  fderiv ℝ (P.ineqCon j.val) (v k))‖ +
            ‖∑ i : S_G,
              γ k i.val • (fderiv ℝ (P.compG i.val) vStar - fderiv ℝ (P.compG i.val) (v k))‖ +
            ‖∑ i : S_H,
              ν k i.val • (fderiv ℝ (P.compH i.val) vStar - fderiv ℝ (P.compH i.val) (v k))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hS_eq : (c / 4) * S k = (c / 4) * (∑ j : S_g, lamG k j.val) +
        (c / 4) * (∑ i : S_G, |γ k i.val|) + (c / 4) * (∑ i : S_H, |ν k i.val|) := by
      dsimp only [S]; ring
    linarith
  have hdiff2_g : ‖∑ j : ↥(S_gᶜ), lamG k j.val • fderiv ℝ (P.ineqCon j.val) (v k)‖ ≤ 1 :=
    (norm_sum_le _ _).trans (by simpa [norm_smul, Real.norm_of_nonneg (hlamG_nn k _)] using hg_out)
  have hlam_S : ∀ j : S_g, lamG k j.val ≤ S k := fun j ↦
    (Finset.single_le_sum (f := fun x : S_g ↦ lamG k x.val)
      (fun x _ ↦ hlamG_nn k x.val) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  have hγ_S : ∀ i : S_G, |γ k i.val| ≤ S k := fun i ↦
    (Finset.single_le_sum (f := fun x : S_G ↦ |γ k x.val|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hlamG_nn k j.val)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  have hν_S : ∀ i : S_H, |ν k i.val| ≤ S k := fun i ↦
    (Finset.single_le_sum (f := fun x : S_H ↦ |ν k x.val|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (add_nonneg (Finset.sum_nonneg fun j _ ↦ hlamG_nn k j.val)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
  have hdiff2_H := mpec_wrong_side_sum_norm_le
    (D := fun i ↦ fderiv ℝ (P.compG i) (v k)) (w₁ := γ k) (w₂ := ν k)
    (Equiv.subtypeEquivRight hmemH) (fun _ ↦ rfl)
    Set.subset_union_left (fun i ↦ hbH_nn i k) hν_S hγb haH hbH (hS_nn k)
  have hdiff2_G := mpec_wrong_side_sum_norm_le
    (D := fun i ↦ fderiv ℝ (P.compH i) (v k)) (w₁ := ν k) (w₂ := γ k)
    (Equiv.subtypeEquivRight hmemG) (fun _ ↦ rfl)
    Set.subset_union_left (fun i ↦ hbG_nn i k) hγ_S hνb haG hbG (hS_nn k)
  have hsumV_le : ‖sumV - fderiv ℝ P.obj (v k)‖ ≤ ε k := by
    have hneg : sumV - fderiv ℝ P.obj (v k) = -(fderiv ℝ P.obj (v k) -
        (∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k)) -
        (∑ i, γ k i • fderiv ℝ (P.compG i) (v k)) -
        (∑ i, ν k i • fderiv ℝ (P.compH i) (v k))) := by dsimp only [sumV]; abel
    rw [hneg, norm_neg]; exact hstat k
  have hdiff_norm : ‖sumStar - sumV‖ ≤ (c / 2) * S k + 3 := by
    rw [hdiff_eq]
    have htri1 :
        ‖(∑ j : S_g,
              lamG k j.val • (fderiv ℝ (P.ineqCon j.val) vStar -
                  fderiv ℝ (P.ineqCon j.val) (v k))) +
            (∑ i : S_G,
              γ k i.val • (fderiv ℝ (P.compG i.val) vStar - fderiv ℝ (P.compG i.val) (v k))) +
            (∑ i : S_H,
              ν k i.val • (fderiv ℝ (P.compH i.val) vStar - fderiv ℝ (P.compH i.val) (v k)))‖ ≤
          (c / 4) * S k := hdiff1
    have htri2 :
        ‖(∑ j : ↥(S_gᶜ), lamG k j.val • fderiv ℝ (P.ineqCon j.val) (v k)) +
            (∑ i : ↥(S_Gᶜ), γ k i.val • fderiv ℝ (P.compG i.val) (v k)) +
            (∑ i : ↥(S_Hᶜ), ν k i.val • fderiv ℝ (P.compH i.val) (v k))‖ ≤
          1 + (1 + (c / 8) * S k) + (1 + (c / 8) * S k) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hdiff2_g hdiff2_H)) hdiff2_G)
    have htri := (norm_sub_le _ _).trans (add_le_add htri1 htri2)
    linarith
  have hstar_norm : ‖sumStar‖ ≤
      ‖sumStar - sumV‖ + ‖sumV - fderiv ℝ P.obj (v k)‖ + ‖fderiv ℝ P.obj (v k)‖ := by
    calc ‖sumStar‖ = ‖(sumStar - sumV) + (sumV - fderiv ℝ P.obj (v k)) +
          fderiv ℝ P.obj (v k)‖ := by congr 1; abel
      _ ≤ ‖(sumStar - sumV) + (sumV - fderiv ℝ P.obj (v k))‖ + ‖fderiv ℝ P.obj (v k)‖ :=
          norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le (sumStar - sumV) (sumV - fderiv ℝ P.obj (v k))) le_rfl
  change ‖fderiv ℝ P.obj (v k)‖ ≤ ‖fderiv ℝ P.obj vStar‖ + 1 at hf_b
  have hS_le_M : S k ≤ M := (le_div_iff₀ (half_pos hc_pos)).2 (by linarith)
  exact ⟨fun j hj ↦ (hlam_S ⟨j, hj⟩).trans hS_le_M, fun i hi ↦ (hγ_S ⟨i, hi⟩).trans hS_le_M,
    fun i hi ↦ (hν_S ⟨i, hi⟩).trans hS_le_M⟩

/-- Any accumulation point of `ε_k`-inexact Scholtes KKT iterates with `ε = O(τ^2)` at which
`HasMPECMFCQ` holds and the objective/constraint derivatives are continuous is feasible and
Clarke stationary (`ContinuousAt` regularity form). -/
theorem isCStationary_of_scholtes_inexact_of_continuousAt_of_hasMPECMFCQ
    {E ιIneq ιComp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    [Fintype ιComp] (P : MPEC E ιIneq ιComp) {vStar : E}
    (hf_deriv : ContinuousAt (fderiv ℝ P.obj) vStar)
    (hg_cont : ∀ j, ContinuousAt (P.ineqCon j) vStar)
    (hg_deriv : ∀ j, ContinuousAt (fderiv ℝ (P.ineqCon j)) vStar)
    (hG_cont : ∀ i, ContinuousAt (P.compG i) vStar)
    (hG_deriv : ∀ i, ContinuousAt (fderiv ℝ (P.compG i)) vStar)
    (hH_cont : ∀ i, ContinuousAt (P.compH i) vStar)
    (hH_deriv : ∀ i, ContinuousAt (fderiv ℝ (P.compH i)) vStar)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε : ε =O[atTop] fun k ↦ (τ k) ^ 2)
    {v : ℕ → E} {lamG : ℕ → ιIneq → ℝ} {lamGcomp lamHcomp lamGH u : ℕ → ιComp → ℝ}
    (hstat : ∀ k, ‖fderiv ℝ P.obj (v k) -
      (∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k)) -
      (∑ i, lamGcomp k i • fderiv ℝ (P.compG i) (v k)) -
      (∑ i, lamHcomp k i • fderiv ℝ (P.compH i) (v k)) +
      ∑ i, lamGH k i • (P.compH i (v k) • fderiv ℝ (P.compG i) (v k) +
        P.compG i (v k) • fderiv ℝ (P.compH i) (v k))‖ ≤ ε k)
    (hg_kkt : ∀ k j, 0 ≤ lamG k j ∧ 0 ≤ P.ineqCon j (v k) ∧
      min (lamG k j) (P.ineqCon j (v k)) ≤ ε k)
    (hG_kkt : ∀ k i, 0 ≤ lamGcomp k i ∧ 0 ≤ P.compG i (v k) ∧
      min (lamGcomp k i) (P.compG i (v k)) ≤ ε k)
    (hH_kkt : ∀ k i, 0 ≤ lamHcomp k i ∧ 0 ≤ P.compH i (v k) ∧
      min (lamHcomp k i) (P.compH i (v k)) ≤ ε k)
    (hGH_kkt : ∀ k i, 0 ≤ lamGH k i ∧ 0 ≤ u k i ∧ min (lamGH k i) (u k i) ≤ ε k)
    (hu_eq : ∀ k i, |u k i - (τ k - P.compG i (v k) * P.compH i (v k))| ≤ ε k)
    (hv_cluster : MapClusterPt vStar atTop v) (hMFCQ : P.HasMPECMFCQ vStar) :
    P.IsFeasible vStar ∧
      ∃ (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ), P.IsCStationary vStar lam γ ν := by
  classical
  obtain ⟨ξ, hξ_mono, hv_sub⟩ := hv_cluster.tendsto_subseq
  have hξ_top : Tendsto ξ atTop atTop := hξ_mono.tendsto_atTop
  let τ' : ℕ → ℝ := fun k ↦ τ (ξ k)
  let ε' : ℕ → ℝ := fun k ↦ ε (ξ k)
  let v' : ℕ → E := fun k ↦ v (ξ k)
  let lG : ℕ → ιIneq → ℝ := fun k ↦ lamG (ξ k)
  let lGc : ℕ → ιComp → ℝ := fun k ↦ lamGcomp (ξ k)
  let lHc : ℕ → ιComp → ℝ := fun k ↦ lamHcomp (ξ k)
  let lGH : ℕ → ιComp → ℝ := fun k ↦ lamGH (ξ k)
  have hτ'_lim : Tendsto τ' atTop (𝓝 0) := hτ_lim.comp hξ_top
  have hε'_nn : ∀ k, 0 ≤ ε' k := fun k ↦ (norm_nonneg _).trans (hstat (ξ k))
  obtain ⟨C, hC⟩ := (hε.comp_tendsto hξ_top).bound
  let C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε'_sq : ∀ᶠ k in atTop, ε' k ≤ C₀ * (τ' k) ^ 2 := hC.mono fun k hk ↦ by
    have hnorm : |ε' k| ≤ C * (τ' k) ^ 2 := by
      simpa [ε', τ', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (τ' k))] using hk
    exact (le_abs_self (ε' k)).trans
      (hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg (τ' k))))
  have hε'_lim : Tendsto ε' atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall hε'_nn) hε'_sq
      (by simpa using (hτ'_lim.pow 2).const_mul C₀)
  have hvStar : P.IsFeasible vStar :=
    mpec_scholtes_feasible_of_tendsto hτ'_lim hε'_lim hv_sub hg_cont hG_cont hH_cont
      (fun k j ↦ (hg_kkt (ξ k) j).2.1) (fun k i ↦ (hG_kkt (ξ k) i).2.1)
      (fun k i ↦ (hH_kkt (ξ k) i).2.1) (fun k i ↦ (hGH_kkt (ξ k) i).2.1) (fun k i ↦ hu_eq (ξ k) i)
  let γ : ℕ → ιComp → ℝ := fun k i ↦ lGc k i - lGH k i * P.compH i (v' k)
  let ν : ℕ → ιComp → ℝ := fun k i ↦ lHc k i - lGH k i * P.compG i (v' k)
  have hstat' : ∀ k, ‖fderiv ℝ P.obj (v' k) - (∑ j, lG k j • fderiv ℝ (P.ineqCon j) (v' k)) -
      (∑ i, γ k i • fderiv ℝ (P.compG i) (v' k)) -
      (∑ i, ν k i • fderiv ℝ (P.compH i) (v' k))‖ ≤ ε' k := fun k ↦ by
    have heq : fderiv ℝ P.obj (v' k) - (∑ j, lG k j • fderiv ℝ (P.ineqCon j) (v' k)) -
        (∑ i, γ k i • fderiv ℝ (P.compG i) (v' k)) -
        (∑ i, ν k i • fderiv ℝ (P.compH i) (v' k)) =
        fderiv ℝ P.obj (v' k) - (∑ j, lG k j • fderiv ℝ (P.ineqCon j) (v' k)) -
        (∑ i, lGc k i • fderiv ℝ (P.compG i) (v' k)) -
        (∑ i, lHc k i • fderiv ℝ (P.compH i) (v' k)) +
        ∑ i, lGH k i • (P.compH i (v' k) • fderiv ℝ (P.compG i) (v' k) +
          P.compG i (v' k) • fderiv ℝ (P.compH i) (v' k)) := by
      simp only [γ, ν, sub_smul, Finset.sum_sub_distrib, smul_add, Finset.sum_add_distrib,
        smul_smul]
      abel
    rw [heq]; exact hstat (ξ k)
  have hlamG_out : ∀ j ∉ P.igSet vStar, ∀ᶠ k in atTop, lG k j ≤ ε' k := fun j hj ↦
    mpec_scholtes_inactive_ineq_le (hvStar.ineqCon_pos_of_not_mem_igSet hj)
      ((hg_cont j).tendsto.comp hv_sub) hε'_lim (fun k ↦ (hg_kkt (ξ k) j).2.2)
  have hγ_out : ∀ i : P.iHSet vStar, ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      Tendsto b atTop (𝓝 0) ∧ (∀ k, 0 ≤ b k) ∧
      ∀ᶠ k in atTop, |γ k i.val| ≤ a k + b k * |ν k i.val| := fun i ↦
    mpec_scholtes_wrong_side_bound i.property.1 ((hG_cont i.val).tendsto.comp hv_sub)
      (i.property.2 ▸ (hH_cont i.val).tendsto.comp hv_sub)
      (fun k ↦ hτ_pos (ξ k)) hτ'_lim hε'_sq hε'_lim hε'_nn
      (fun k ↦ (hG_kkt (ξ k) i.val).1) (fun k ↦ (hGH_kkt (ξ k) i.val).1)
      (fun k ↦ (hH_kkt (ξ k) i.val).2.1) (fun k ↦ (hG_kkt (ξ k) i.val).2.2)
      (fun k ↦ (hH_kkt (ξ k) i.val).2.2) (fun k ↦ (hGH_kkt (ξ k) i.val).2.2)
      (fun k ↦ hu_eq (ξ k) i.val)
  have hν_out : ∀ i : P.iGSet vStar, ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      Tendsto b atTop (𝓝 0) ∧ (∀ k, 0 ≤ b k) ∧
      ∀ᶠ k in atTop, |ν k i.val| ≤ a k + b k * |γ k i.val| := fun i ↦
    mpec_scholtes_wrong_side_bound i.property.2 ((hH_cont i.val).tendsto.comp hv_sub)
      (i.property.1 ▸ (hG_cont i.val).tendsto.comp hv_sub)
      (fun k ↦ hτ_pos (ξ k)) hτ'_lim hε'_sq hε'_lim hε'_nn
      (fun k ↦ (hH_kkt (ξ k) i.val).1) (fun k ↦ (hGH_kkt (ξ k) i.val).1)
      (fun k ↦ (hG_kkt (ξ k) i.val).2.1) (fun k ↦ (hH_kkt (ξ k) i.val).2.2)
      (fun k ↦ (hG_kkt (ξ k) i.val).2.2) (fun k ↦ (hGH_kkt (ξ k) i.val).2.2)
      (fun k ↦ by simpa [mul_comm] using hu_eq (ξ k) i.val)
  choose aH bH haH_lim hbH_lim hbH_nn hγ_le using hγ_out
  choose aG bG haG_lim hbG_lim hbG_nn hν_le using hν_out
  obtain ⟨M, hM_nn, hS_ev⟩ := mpec_scholtes_S_bound P hvStar hMFCQ hf_deriv hg_deriv hG_deriv
    hH_deriv hv_sub hε'_lim (fun k j ↦ (hg_kkt (ξ k) j).1) hstat' hlamG_out haH_lim hbH_lim hbH_nn
    hγ_le haG_lim hbG_lim hbG_nn hν_le
  let M₁ : ℝ := max M 1
  have hM₁_nn : 0 ≤ M₁ := le_trans zero_le_one (le_max_right _ _)
  have hε'_le1 : ∀ᶠ k in atTop, ε' k ≤ 1 := hε'_lim.eventually (Iic_mem_nhds zero_lt_one)
  have hlam_ev : ∀ᶠ k in atTop, ∀ j : ιIneq, |lG k j| ≤ M₁ := Filter.eventually_all.2 fun j ↦ by
    by_cases hj : j ∈ P.igSet vStar
    · exact hS_ev.mono fun k hk ↦ by
        rw [abs_of_nonneg (hg_kkt (ξ k) j).1]; exact (hk.1 j hj).trans (le_max_left M 1)
    · filter_upwards [hlamG_out j hj, hε'_le1] with k hk h1
      rw [abs_of_nonneg (hg_kkt (ξ k) j).1]; exact (hk.trans h1).trans (le_max_right M 1)
  have hγ_ev : ∀ᶠ k in atTop, ∀ i : ιComp, |γ k i| ≤ M₁ := Filter.eventually_all.2 fun i ↦ by
    rcases hvStar.mem_iGSet_or_iHSet_or_iGHSet i with hi | hi | hi
    · exact hS_ev.mono fun k hk ↦ (hk.2.1 i (Or.inl hi)).trans (le_max_left M 1)
    · have htail : Tendsto (fun k ↦ aH ⟨i, hi⟩ k + bH ⟨i, hi⟩ k * M) atTop (𝓝 0) := by
        simpa using (haH_lim ⟨i, hi⟩).add ((hbH_lim ⟨i, hi⟩).mul_const M)
      filter_upwards [hS_ev, hγ_le ⟨i, hi⟩, htail.eventually (Iic_mem_nhds zero_lt_one)] with
        k hk hγb htb
      have hbm := mul_le_mul_of_nonneg_left (hk.2.2 i (Or.inl hi)) (hbH_nn ⟨i, hi⟩ k)
      linarith [le_max_right M 1]
    · exact hS_ev.mono fun k hk ↦ (hk.2.1 i (Or.inr hi)).trans (le_max_left M 1)
  have hν_ev : ∀ᶠ k in atTop, ∀ i : ιComp, |ν k i| ≤ M₁ := Filter.eventually_all.2 fun i ↦ by
    rcases hvStar.mem_iGSet_or_iHSet_or_iGHSet i with hi | hi | hi
    · have htail : Tendsto (fun k ↦ aG ⟨i, hi⟩ k + bG ⟨i, hi⟩ k * M) atTop (𝓝 0) := by
        simpa using (haG_lim ⟨i, hi⟩).add ((hbG_lim ⟨i, hi⟩).mul_const M)
      filter_upwards [hS_ev, hν_le ⟨i, hi⟩, htail.eventually (Iic_mem_nhds zero_lt_one)] with
        k hk hνb htb
      have hbm := mul_le_mul_of_nonneg_left (hk.2.1 i (Or.inl hi)) (hbG_nn ⟨i, hi⟩ k)
      linarith [le_max_right M 1]
    · exact hS_ev.mono fun k hk ↦ (hk.2.2 i (Or.inl hi)).trans (le_max_left M 1)
    · exact hS_ev.mono fun k hk ↦ (hk.2.2 i (Or.inr hi)).trans (le_max_left M 1)
  have hball_ev : ∀ᶠ k in atTop, (lG k, γ k, ν k) ∈
      Metric.closedBall (0 : (ιIneq → ℝ) × (ιComp → ℝ) × (ιComp → ℝ)) M₁ := by
    filter_upwards [hlam_ev, hγ_ev, hν_ev] with k h1 h2 h3
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    refine max_le
      ((pi_norm_le_iff_of_nonneg hM₁_nn).2 fun j ↦ by simpa [Real.norm_eq_abs] using h1 j)
      (max_le ((pi_norm_le_iff_of_nonneg hM₁_nn).2 fun i ↦ by simpa [Real.norm_eq_abs] using h2 i)
        ((pi_norm_le_iff_of_nonneg hM₁_nn).2 fun i ↦ by simpa [Real.norm_eq_abs] using h3 i))
  rw [eventually_atTop] at hball_ev
  obtain ⟨N, hN⟩ := hball_ev
  obtain ⟨⟨lamStar, γStar, νStar⟩, -, φ, hφ_mono, hp_lim⟩ :=
    (isCompact_closedBall (0 : (ιIneq → ℝ) × (ιComp → ℝ) × (ιComp → ℝ)) M₁).tendsto_subseq
      (fun k ↦ hN (k + N) (Nat.le_add_left N k))
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ_mono : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_right (hφ_mono h) N
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hlamStar_lim : ∀ j, Tendsto (fun k ↦ lG (ψ k) j) atTop (𝓝 (lamStar j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hp_lim)
  have hγStar_lim : ∀ i, Tendsto (fun k ↦ γ (ψ k) i) atTop (𝓝 (γStar i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hp_lim))
  have hνStar_lim : ∀ i, Tendsto (fun k ↦ ν (ψ k) i) atTop (𝓝 (νStar i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hp_lim))
  refine ⟨hvStar, lamStar, γStar, νStar, ⟨hvStar, fun j ↦
      ge_of_tendsto' (hlamStar_lim j) fun k ↦ (hg_kkt (ξ (ψ k)) j).1,
      fun j ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩, fun i hi ↦ ?_⟩
  · by_cases hj : j ∈ P.igSet vStar
    · rw [show P.ineqCon j vStar = 0 from hj, mul_zero]
    · have h0 : lamStar j = 0 := le_antisymm
        (le_of_tendsto_of_tendsto (hlamStar_lim j) (hε'_lim.comp hψ_top)
          (show ∀ᶠ k in atTop, lG (ψ k) j ≤ (ε' ∘ ψ) k from hψ_top.eventually (hlamG_out j hj)))
        (ge_of_tendsto' (hlamStar_lim j) fun k ↦ (hg_kkt (ξ (ψ k)) j).1)
      rw [h0, zero_mul]
  · have hbound : ∀ᶠ k in atTop, |γ (ψ k) i| ≤ aH ⟨i, hi⟩ (ψ k) + bH ⟨i, hi⟩ (ψ k) * M₁ :=
      ((hψ_top.eventually (hγ_le ⟨i, hi⟩)).and (hψ_top.eventually hν_ev)).mono fun k ⟨h1, h2⟩ ↦ by
        dsimp only at h1
        exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2 i) (hbH_nn ⟨i, hi⟩ (ψ k))))
    have hlim0 : Tendsto (fun k ↦ aH ⟨i, hi⟩ (ψ k) + bH ⟨i, hi⟩ (ψ k) * M₁) atTop (𝓝 0) := by
      simpa using ((haH_lim ⟨i, hi⟩).comp hψ_top).add (((hbH_lim ⟨i, hi⟩).comp hψ_top).mul_const M₁)
    exact abs_eq_zero.1
      (le_antisymm (le_of_tendsto_of_tendsto (hγStar_lim i).abs hlim0 hbound) (abs_nonneg _))
  · have hbound : ∀ᶠ k in atTop, |ν (ψ k) i| ≤ aG ⟨i, hi⟩ (ψ k) + bG ⟨i, hi⟩ (ψ k) * M₁ :=
      ((hψ_top.eventually (hν_le ⟨i, hi⟩)).and (hψ_top.eventually hγ_ev)).mono fun k ⟨h1, h2⟩ ↦ by
        dsimp only at h1
        exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2 i) (hbG_nn ⟨i, hi⟩ (ψ k))))
    have hlim0 : Tendsto (fun k ↦ aG ⟨i, hi⟩ (ψ k) + bG ⟨i, hi⟩ (ψ k) * M₁) atTop (𝓝 0) := by
      simpa using ((haG_lim ⟨i, hi⟩).comp hψ_top).add (((hbG_lim ⟨i, hi⟩).comp hψ_top).mul_const M₁)
    exact abs_eq_zero.1
      (le_antisymm (le_of_tendsto_of_tendsto (hνStar_lim i).abs hlim0 hbound) (abs_nonneg _))
  · have hvψ_lim : Tendsto (fun k ↦ v' (ψ k)) atTop (𝓝 vStar) := hv_sub.comp hψ_top
    have hres_lim : Tendsto (fun k ↦ fderiv ℝ P.obj (v' (ψ k)) -
        (∑ j, lG (ψ k) j • fderiv ℝ (P.ineqCon j) (v' (ψ k))) -
        (∑ i, γ (ψ k) i • fderiv ℝ (P.compG i) (v' (ψ k))) -
        (∑ i, ν (ψ k) i • fderiv ℝ (P.compH i) (v' (ψ k)))) atTop
        (𝓝 (fderiv ℝ P.obj vStar - (∑ j, lamStar j • fderiv ℝ (P.ineqCon j) vStar) -
          (∑ i, γStar i • fderiv ℝ (P.compG i) vStar) -
          (∑ i, νStar i • fderiv ℝ (P.compH i) vStar))) :=
      (((hf_deriv.tendsto.comp hvψ_lim).sub
        (tendsto_finsetSum Finset.univ fun j _ ↦
          (hlamStar_lim j).smul ((hg_deriv j).tendsto.comp hvψ_lim))).sub
        (tendsto_finsetSum Finset.univ fun i _ ↦
          (hγStar_lim i).smul ((hG_deriv i).tendsto.comp hvψ_lim))).sub
        (tendsto_finsetSum Finset.univ fun i _ ↦
          (hνStar_lim i).smul ((hH_deriv i).tendsto.comp hvψ_lim))
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' hres_lim.norm (hε'_lim.comp hψ_top)
      (fun k ↦ hstat' (ψ k)))
  · by_contra hneg
    rcases mul_neg_iff.1 (not_le.1 hneg) with ⟨hγp, hνn⟩ | ⟨hγn, hνp⟩
    · exact mpec_scholtes_impossible_opp_sign hγp hνn hC₀_pos
        (hi.2 ▸ (hH_cont i).tendsto.comp (hv_sub.comp hψ_top))
        (fun k ↦ hτ_pos (ξ (ψ k))) (hτ'_lim.comp hψ_top) (hψ_top.eventually hε'_sq)
        (hε'_lim.comp hψ_top) (fun k ↦ hε'_nn (ψ k)) (fun k ↦ (hH_kkt (ξ (ψ k)) i).1)
        (fun k ↦ (hGH_kkt (ξ (ψ k)) i).1) (fun k ↦ (hG_kkt (ξ (ψ k)) i).2.1)
        (fun k ↦ (hH_kkt (ξ (ψ k)) i).2.1)
        (fun k ↦ (hG_kkt (ξ (ψ k)) i).2.2) (fun k ↦ (hGH_kkt (ξ (ψ k)) i).2.2)
        (fun k ↦ hu_eq (ξ (ψ k)) i) (hγStar_lim i) (hνStar_lim i)
    · exact mpec_scholtes_impossible_opp_sign hνp hγn hC₀_pos
        (hi.1 ▸ (hG_cont i).tendsto.comp (hv_sub.comp hψ_top))
        (fun k ↦ hτ_pos (ξ (ψ k))) (hτ'_lim.comp hψ_top) (hψ_top.eventually hε'_sq)
        (hε'_lim.comp hψ_top) (fun k ↦ hε'_nn (ψ k)) (fun k ↦ (hG_kkt (ξ (ψ k)) i).1)
        (fun k ↦ (hGH_kkt (ξ (ψ k)) i).1) (fun k ↦ (hH_kkt (ξ (ψ k)) i).2.1)
        (fun k ↦ (hG_kkt (ξ (ψ k)) i).2.1)
        (fun k ↦ (hH_kkt (ξ (ψ k)) i).2.2) (fun k ↦ (hGH_kkt (ξ (ψ k)) i).2.2)
        (fun k ↦ by simpa [mul_comm] using hu_eq (ξ (ψ k)) i) (hνStar_lim i) (hγStar_lim i)

/-- Any accumulation point of `ε_k`-inexact Scholtes KKT iterates with `ε = O(τ^2)` for a
`C^1` MPEC satisfying `HasMPECMFCQ` at the limit is feasible and Clarke stationary. -/
theorem isCStationary_of_scholtes_inexact_of_hasMPECMFCQ
    {E ιIneq ιComp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    [Fintype ιComp] (P : MPEC E ιIneq ιComp) {vStar : E}
    (hf : ContDiffAt ℝ 1 P.obj vStar) (hg : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) vStar)
    (hG : ∀ i, ContDiffAt ℝ 1 (P.compG i) vStar) (hH : ∀ i, ContDiffAt ℝ 1 (P.compH i) vStar)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε : ε =O[atTop] fun k ↦ (τ k) ^ 2)
    {v : ℕ → E} {lamG : ℕ → ιIneq → ℝ} {lamGcomp lamHcomp lamGH u : ℕ → ιComp → ℝ}
    (hstat : ∀ k, ‖fderiv ℝ P.obj (v k) -
      (∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k)) -
      (∑ i, lamGcomp k i • fderiv ℝ (P.compG i) (v k)) -
      (∑ i, lamHcomp k i • fderiv ℝ (P.compH i) (v k)) +
      ∑ i, lamGH k i • (P.compH i (v k) • fderiv ℝ (P.compG i) (v k) +
        P.compG i (v k) • fderiv ℝ (P.compH i) (v k))‖ ≤ ε k)
    (hg_kkt : ∀ k j, 0 ≤ lamG k j ∧ 0 ≤ P.ineqCon j (v k) ∧
      min (lamG k j) (P.ineqCon j (v k)) ≤ ε k)
    (hG_kkt : ∀ k i, 0 ≤ lamGcomp k i ∧ 0 ≤ P.compG i (v k) ∧
      min (lamGcomp k i) (P.compG i (v k)) ≤ ε k)
    (hH_kkt : ∀ k i, 0 ≤ lamHcomp k i ∧ 0 ≤ P.compH i (v k) ∧
      min (lamHcomp k i) (P.compH i (v k)) ≤ ε k)
    (hGH_kkt : ∀ k i, 0 ≤ lamGH k i ∧ 0 ≤ u k i ∧ min (lamGH k i) (u k i) ≤ ε k)
    (hu_eq : ∀ k i, |u k i - (τ k - P.compG i (v k) * P.compH i (v k))| ≤ ε k)
    (hv_cluster : MapClusterPt vStar atTop v) (hMFCQ : P.HasMPECMFCQ vStar) :
    P.IsFeasible vStar ∧
      ∃ (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ), P.IsCStationary vStar lam γ ν :=
  isCStationary_of_scholtes_inexact_of_continuousAt_of_hasMPECMFCQ P
    (hf.continuousAt_fderiv one_ne_zero) (fun j ↦ (hg j).continuousAt)
    (fun j ↦ (hg j).continuousAt_fderiv one_ne_zero) (fun i ↦ (hG i).continuousAt)
    (fun i ↦ (hG i).continuousAt_fderiv one_ne_zero) (fun i ↦ (hH i).continuousAt)
    (fun i ↦ (hH i).continuousAt_fderiv one_ne_zero) hτ_pos hτ_lim hε hstat hg_kkt hG_kkt hH_kkt
    hGH_kkt hu_eq hv_cluster hMFCQ

/-- Explicit quadratic-tolerance form of `isCStationary_of_scholtes_inexact_of_hasMPECMFCQ`. -/
theorem isCStationary_of_scholtes_inexact_of_le_sq_of_hasMPECMFCQ
    {E ιIneq ιComp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    [Fintype ιComp] (P : MPEC E ιIneq ιComp) {vStar : E}
    (hf : ContDiffAt ℝ 1 P.obj vStar) (hg : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) vStar)
    (hG : ∀ i, ContDiffAt ℝ 1 (P.compG i) vStar) (hH : ∀ i, ContDiffAt ℝ 1 (P.compH i) vStar)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε_sq : ∃ C : ℝ, ∀ k, ε k ≤ C * (τ k) ^ 2)
    {v : ℕ → E} {lamG : ℕ → ιIneq → ℝ} {lamGcomp lamHcomp lamGH u : ℕ → ιComp → ℝ}
    (hstat : ∀ k, ‖fderiv ℝ P.obj (v k) -
      (∑ j, lamG k j • fderiv ℝ (P.ineqCon j) (v k)) -
      (∑ i, lamGcomp k i • fderiv ℝ (P.compG i) (v k)) -
      (∑ i, lamHcomp k i • fderiv ℝ (P.compH i) (v k)) +
      ∑ i, lamGH k i • (P.compH i (v k) • fderiv ℝ (P.compG i) (v k) +
        P.compG i (v k) • fderiv ℝ (P.compH i) (v k))‖ ≤ ε k)
    (hg_kkt : ∀ k j, 0 ≤ lamG k j ∧ 0 ≤ P.ineqCon j (v k) ∧
      min (lamG k j) (P.ineqCon j (v k)) ≤ ε k)
    (hG_kkt : ∀ k i, 0 ≤ lamGcomp k i ∧ 0 ≤ P.compG i (v k) ∧
      min (lamGcomp k i) (P.compG i (v k)) ≤ ε k)
    (hH_kkt : ∀ k i, 0 ≤ lamHcomp k i ∧ 0 ≤ P.compH i (v k) ∧
      min (lamHcomp k i) (P.compH i (v k)) ≤ ε k)
    (hGH_kkt : ∀ k i, 0 ≤ lamGH k i ∧ 0 ≤ u k i ∧ min (lamGH k i) (u k i) ≤ ε k)
    (hu_eq : ∀ k i, |u k i - (τ k - P.compG i (v k) * P.compH i (v k))| ≤ ε k)
    (hv_cluster : MapClusterPt vStar atTop v) (hMFCQ : P.HasMPECMFCQ vStar) :
    P.IsFeasible vStar ∧
      ∃ (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ), P.IsCStationary vStar lam γ ν := by
  obtain ⟨C, hC⟩ := hε_sq
  have hεO : ε =O[atTop] fun k ↦ (τ k) ^ 2 := IsBigO.of_bound C (Eventually.of_forall fun k ↦ by
    have hnn : 0 ≤ ε k := (norm_nonneg _).trans (hstat k)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg (τ k))] using hC k)
  exact isCStationary_of_scholtes_inexact_of_hasMPECMFCQ P hf hg hG hH hτ_pos hτ_lim hεO
    hstat hg_kkt hG_kkt hH_kkt hGH_kkt hu_eq hv_cluster hMFCQ

/-- Any accumulation point of exact KKT points of the Scholtes relaxations
`P.scholtesRelaxation (τ k)` (`τ k → 0+`) at which `HasMPECMFCQ` holds is feasible and Clarke
stationary. -/
theorem isCStationary_of_scholtes_kkt_of_hasMPECMFCQ
    {E ιIneq ιComp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    [Fintype ιComp] (P : MPEC E ιIneq ιComp) {vStar : E}
    (hf : ContDiffAt ℝ 1 P.obj vStar) (hg : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) vStar)
    (hG : ∀ i, ContDiffAt ℝ 1 (P.compG i) vStar) (hH : ∀ i, ContDiffAt ℝ 1 (P.compH i) vStar)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → E} {lam : ℕ → ιIneq ⊕ ιComp ⊕ ιComp ⊕ ιComp → ℝ}
    (hkkt : ∀ k, (P.scholtesRelaxation (τ k)).IsKKTPoint (v k) Empty.elim (lam k))
    (hv_cluster : MapClusterPt vStar atTop v) (hMFCQ : P.HasMPECMFCQ vStar) :
    P.IsFeasible vStar ∧
      ∃ (lamStar : ιIneq → ℝ) (γStar νStar : ιComp → ℝ),
        P.IsCStationary vStar lamStar γStar νStar := by
  obtain ⟨ψ, hψ, hv_lim⟩ := hv_cluster.tendsto_subseq
  have hdiffG : ∀ᶠ k in atTop, ∀ i, DifferentiableAt ℝ (P.compG i) (v (ψ k)) :=
    Filter.eventually_all.2 fun i ↦
      (hv_lim.eventually ((hG i).eventually (by simp))).mono fun _ hy ↦ hy.differentiableAt_one
  have hdiffH : ∀ᶠ k in atTop, ∀ i, DifferentiableAt ℝ (P.compH i) (v (ψ k)) :=
    Filter.eventually_all.2 fun i ↦
      (hv_lim.eventually ((hH i).eventually (by simp))).mono fun _ hy ↦ hy.differentiableAt_one
  rw [eventually_atTop] at hdiffG hdiffH
  obtain ⟨N₁, hN₁⟩ := hdiffG; obtain ⟨N₂, hN₂⟩ := hdiffH
  let N := max N₁ N₂
  let φ : ℕ → ℕ := fun k ↦ ψ (k + N)
  have hφ_mono : StrictMono φ := fun _ _ h ↦ hψ (Nat.add_lt_add_right h N)
  have hdiffG' : ∀ k i, DifferentiableAt ℝ (P.compG i) (v (φ k)) :=
    fun k i ↦ hN₁ (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) i
  have hdiffH' : ∀ k i, DifferentiableAt ℝ (P.compH i) (v (φ k)) :=
    fun k i ↦ hN₂ (k + N) (le_trans (le_max_right _ _) (Nat.le_add_left _ _)) i
  have hmin0 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b = 0 → min a b ≤ (0 : ℝ) := fun a b ha hb hm ↦ by
    rcases mul_eq_zero.1 hm with rfl | rfl <;> simp [ha, hb]
  refine isCStationary_of_scholtes_inexact_of_hasMPECMFCQ P hf hg hG hH
    (fun k ↦ hτ_pos (φ k)) (hτ_lim.comp hφ_mono.tendsto_atTop) (Asymptotics.isBigO_zero _ _)
    (v := fun k ↦ v (φ k)) (lamG := fun k j ↦ lam (φ k) (.inl j))
    (lamGcomp := fun k i ↦ lam (φ k) (.inr (.inl i)))
    (lamHcomp := fun k i ↦ lam (φ k) (.inr (.inr (.inl i))))
    (lamGH := fun k i ↦ lam (φ k) (.inr (.inr (.inr i))))
    (u := fun k i ↦ τ (φ k) - P.compG i (v (φ k)) * P.compH i (v (φ k)))
    (fun k ↦ ?_)
    (fun k j ↦ ⟨(hkkt (φ k)).2.1 (.inl j), (hkkt (φ k)).1.2 (.inl j),
      hmin0 _ _ ((hkkt (φ k)).2.1 (.inl j)) ((hkkt (φ k)).1.2 (.inl j))
        ((hkkt (φ k)).compl_slackness (.inl j))⟩)
    (fun k i ↦ ⟨(hkkt (φ k)).2.1 (.inr (.inl i)), (hkkt (φ k)).1.2 (.inr (.inl i)),
      hmin0 _ _ ((hkkt (φ k)).2.1 (.inr (.inl i))) ((hkkt (φ k)).1.2 (.inr (.inl i)))
        ((hkkt (φ k)).compl_slackness (.inr (.inl i)))⟩)
    (fun k i ↦ ⟨(hkkt (φ k)).2.1 (.inr (.inr (.inl i))), (hkkt (φ k)).1.2 (.inr (.inr (.inl i))),
      hmin0 _ _ ((hkkt (φ k)).2.1 (.inr (.inr (.inl i))))
        ((hkkt (φ k)).1.2 (.inr (.inr (.inl i))))
        ((hkkt (φ k)).compl_slackness (.inr (.inr (.inl i))))⟩)
    (fun k i ↦ ⟨(hkkt (φ k)).2.1 (.inr (.inr (.inr i))), (hkkt (φ k)).1.2 (.inr (.inr (.inr i))),
      hmin0 _ _ ((hkkt (φ k)).2.1 (.inr (.inr (.inr i))))
        ((hkkt (φ k)).1.2 (.inr (.inr (.inr i))))
        ((hkkt (φ k)).compl_slackness (.inr (.inr (.inr i))))⟩)
    (fun k i ↦ by simp) (hv_lim.comp (tendsto_add_atTop_nat N)).mapClusterPt hMFCQ
  have hst := (hkkt (φ k)).stationarity
  have hinl : ∀ j, (P.scholtesRelaxation (τ (φ k))).ineqCon (.inl j) = P.ineqCon j := fun _ ↦ rfl
  have hinrl : ∀ i, (P.scholtesRelaxation (τ (φ k))).ineqCon (.inr (.inl i)) = P.compG i :=
    fun _ ↦ rfl
  have hinrrl : ∀ i, (P.scholtesRelaxation (τ (φ k))).ineqCon (.inr (.inr (.inl i))) =
      P.compH i := fun _ ↦ rfl
  simp only [scholtesRelaxation_obj, scholtesRelaxation_eqCon, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero, Fintype.sum_sum_type] at hst
  simp_rw [hinl, hinrl, hinrrl, fderiv_scholtesRelaxation_prod P _ _ (hdiffG' k _) (hdiffH' k _),
    smul_neg, Finset.sum_neg_distrib] at hst
  have h0 : fderiv ℝ P.obj (v (φ k)) -
      (∑ j, lam (φ k) (.inl j) • fderiv ℝ (P.ineqCon j) (v (φ k))) -
      (∑ i, lam (φ k) (.inr (.inl i)) • fderiv ℝ (P.compG i) (v (φ k))) -
      (∑ i, lam (φ k) (.inr (.inr (.inl i))) • fderiv ℝ (P.compH i) (v (φ k))) +
      ∑ i, lam (φ k) (.inr (.inr (.inr i))) • (P.compH i (v (φ k)) •
        fderiv ℝ (P.compG i) (v (φ k)) + P.compG i (v (φ k)) •
        fderiv ℝ (P.compH i) (v (φ k))) = 0 := by
    rw [← hst]; abel
  rw [h0, norm_zero]

end ScholtesConvergence

end MPEC

/-! ### Sharpness Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: a smooth MPEC satisfying
`HasRelaxedMPECMFCQ` (but not `HasMPECMFCQ`) whose exact Scholtes KKT sequence converges to a
feasible point that is not even W-stationary. -/
theorem exists_hasRelaxedMPECMFCQ_scholtes_kkt_tendsto_not_isWStationary_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1)) (v : ℕ → EuclideanSpace ℝ (Fin 2))
      (vStar : EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
      (lam : ℕ → Fin 1 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 → ℝ),
      P.IsFeasible vStar ∧ P.HasRelaxedMPECMFCQ vStar ∧
        (∀ k, 0 < τ k) ∧ Tendsto τ atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 vStar) ∧
        (∀ k, (P.scholtesRelaxation (τ k)).IsKKTPoint (v k) Empty.elim (lam k)) ∧
        ¬ ∃ (lamStar : Fin 1 → ℝ) (γStar νStar : Fin 1 → ℝ),
          P.IsWStationary vStar lamStar γStar νStar := by
  classical
  let P : MPEC R2 (Fin 1) (Fin 1) :=
    ⟨fun x ↦ -x 1, fun _ x ↦ x 0, fun _ x ↦ x 0 + x 1 * x 1, fun _ x ↦ x 0 + x 1 * x 1⟩
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let v : ℕ → R2 := fun k ↦ WithLp.toLp 2 ![0, t k]
  let τ : ℕ → ℝ := fun k ↦ (t k) ^ 4
  let lam : ℕ → Fin 1 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 → ℝ := fun k s ↦ match s with
    | .inl _ => (k + 1 : ℝ) / 2
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => ((k + 1 : ℝ) ^ 3) / 4
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfeas : P.IsFeasible 0 := ⟨fun _ ↦ rfl.le, fun _ ↦ by simp [P], fun _ ↦ by simp [P],
    fun _ ↦ by simp [P]⟩
  have hdg : ∀ x, fderiv ℝ (P.ineqCon 0) x = proj2 0 := fun x ↦ (proj2 0).hasFDerivAt.fderiv
  have hdGH_has : ∀ x : R2, HasFDerivAt (P.compG 0) (proj2 0 + (2 * x 1) • proj2 1) x :=
    fun x ↦ by
    have hmul : HasFDerivAt (fun y : R2 ↦ y 1 * y 1) ((2 * x 1) • proj2 1) x := by
      have h1 : HasFDerivAt (fun y : R2 ↦ y 1) (proj2 1) x := (proj2 1).hasFDerivAt
      convert h1.fun_mul h1 using 1
      ext y; simp only [smul_apply, add_apply, proj2_apply, smul_eq_mul]; ring
    exact (proj2 0).hasFDerivAt.fun_add hmul
  have hdGH : ∀ x : R2, fderiv ℝ (P.compG 0) x = proj2 0 + (2 * x 1) • proj2 1 :=
    fun x ↦ (hdGH_has x).fderiv
  have hrmfcq : P.HasRelaxedMPECMFCQ 0 := by
    rw [MPEC.hasRelaxedMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
    intro a b ha hsum
    have hb0 : b = 0 := funext fun k ↦ by
      rcases k with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h0 : P.compH i 0 = 0 := by simp [P]
        linarith [hi.2, h0]
      · have h0 : P.compG i 0 = 0 := by simp [P]
        linarith [hi.1, h0]
    have hev := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![1, 0])) hsum
    simp only [hb0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_apply] at hev
    have hdH0 : fderiv ℝ (P.compH 0) 0 = proj2 0 := by simpa using hdGH 0
    have hall : ∀ x, 0 ≤ a x ∧ a x = 0 := fun x ↦ ⟨ha x, by
      have hterm : ∀ y, (a y • Sum.elim (fun j : P.igSet 0 ↦ fderiv ℝ (P.ineqCon j.val) 0)
          (Sum.elim (fun i : P.iGHSet 0 ↦ fderiv ℝ (P.compG i.val) 0)
            (fun i : P.iGHSet 0 ↦ fderiv ℝ (P.compH i.val) 0)) y)
          (WithLp.toLp 2 ![1, 0]) = a y := fun y ↦ by
        rcases y with j | (i | i)
        · have hj : j.val = 0 := Fin.eq_zero j.val
          simp [hj, hdg]
        · have hi' : i.val = 0 := Fin.eq_zero i.val
          simp [hi', hdGH 0]
        · have hi' : i.val = 0 := Fin.eq_zero i.val
          simp [hi', hdH0]
      simp only [sum_apply, hterm] at hev
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ ha y)).1 hev x (Finset.mem_univ x)⟩
    exact ⟨funext fun x ↦ (hall x).2, hb0⟩
  have hnotw : ¬ ∃ (lamStar : Fin 1 → ℝ) (γStar νStar : Fin 1 → ℝ),
      P.IsWStationary 0 lamStar γStar νStar := by
    rintro ⟨lamS, γS, νS, hw⟩
    have hst := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hw.2.2.2.2.2
    have hdobj : fderiv ℝ P.obj 0 = -proj2 1 := (proj2 1).hasFDerivAt.neg.fderiv
    have hdG0 : fderiv ℝ (P.compG 0) 0 = proj2 0 := by simpa using hdGH 0
    have hdH0 : fderiv ℝ (P.compH 0) 0 = proj2 0 := hdG0
    simp [hdobj, hdg, hdG0, hdH0] at hst
  refine ⟨P, v, 0, τ, lam, hfeas, hrmfcq, fun k ↦ pow_pos (ht_pos k) 4,
    by simpa [τ] using ht_lim.pow 4, ?_, fun k ↦ ?_, hnotw⟩
  · have h_pi : Tendsto (fun k ↦ ![0, t k]) atTop (𝓝 (0 : Fin 2 → ℝ)) :=
      tendsto_pi_nhds.2 fun i ↦ by
        fin_cases i
        · simp
        · exact ht_lim
    change Tendsto (WithLp.toLp 2 ∘ fun k ↦ ![0, t k]) atTop (𝓝 (WithLp.toLp 2 (0 : Fin 2 → ℝ)))
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto (0 : Fin 2 → ℝ)).comp h_pi
  · have hvk0 : v k 0 = 0 := rfl
    have hvk1 : v k 1 = t k := rfl
    have hfeas_k : (P.scholtesRelaxation (τ k)).IsFeasible (v k) :=
      (P.isFeasible_scholtesRelaxation_iff (τ k) (v k)).2
        ⟨fun _ ↦ by dsimp only [P]; rw [hvk0],
          fun _ ↦ by
            dsimp only [P]; rw [hvk0, hvk1, zero_add]
            exact mul_nonneg (ht_pos k).le (ht_pos k).le,
          fun _ ↦ by
            dsimp only [P]; rw [hvk0, hvk1, zero_add]
            exact mul_nonneg (ht_pos k).le (ht_pos k).le,
          fun _ ↦ by dsimp only [P, τ]; rw [hvk0, hvk1]; ring_nf; exact le_rfl⟩
    refine ⟨hfeas_k, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
    · rcases s with _ | (_ | (_ | _))
      · dsimp only [lam]; positivity
      · exact le_refl (0 : ℝ)
      · exact le_refl (0 : ℝ)
      · dsimp only [lam]; positivity
    · rcases s with _ | (_ | (_ | _))
      · simp [lam, P, hvk0]
      · simp [lam]
      · simp [lam]
      · exact mul_eq_zero_of_right _ (by
          simp only [MPEC.scholtesRelaxation_ineqCon_inr_inr_inr, P, τ, hvk0, hvk1, zero_add]
          ring)
    · have hdobj : fderiv ℝ P.obj (v k) = -proj2 1 := (proj2 1).hasFDerivAt.neg.fderiv
      have hdprod :
          fderiv ℝ ((P.scholtesRelaxation (τ k)).ineqCon (.inr (.inr (.inr 0)))) (v k) =
            -(2 * (t k) ^ 2) • proj2 0 - (4 * (t k) ^ 3) • proj2 1 := by
        rw [P.fderiv_scholtesRelaxation_prod (τ k) 0 (hdGH_has (v k)).differentiableAt
          (hdGH_has (v k)).differentiableAt]
        have hGHv : P.compG 0 (v k) = (t k) ^ 2 ∧ P.compH 0 (v k) = (t k) ^ 2 := by
          simp only [P, hvk0, hvk1, zero_add, sq, and_self]
        rw [hGHv.1, hGHv.2, hdGH (v k), hvk1]
        ext x
        simp only [sub_apply, neg_apply, smul_apply, add_apply, proj2_apply, smul_eq_mul]
        ring
      have hinl : (P.scholtesRelaxation (τ k)).ineqCon (.inl 0) = P.ineqCon 0 := rfl
      simp only [MPEC.scholtesRelaxation_obj, MPEC.scholtesRelaxation_eqCon, Finset.univ_eq_empty,
        Finset.sum_empty, sub_zero, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hinl, hdobj, hdg, hdprod]
      ext x
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [lam, sub_apply, neg_apply, add_apply, smul_apply, zero_apply, zero_smul,
        smul_eq_mul, proj2_apply, t]
      field_simp [hne]; ring

end Witness

end Optimization
