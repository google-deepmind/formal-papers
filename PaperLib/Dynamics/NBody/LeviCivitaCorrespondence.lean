module

public import PaperLib.Dynamics.NBody.RestrictedThreeBody
public import PaperLib.Dynamics.NBody.LeviCivitaMap
public import PaperLib.Dynamics.NBody.LeviCivitaRegularization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Bidirectional Levi-Civita Trajectory Correspondence for RTBP and Hill Systems

Bidirectional correspondence between Levi-Civita regularized collision-to-collision trajectories and
synodic collision-to-collision trajectories in both the planar circular restricted three-body
problem (around $P_1(\mu)$) and Hill's lunar problem (around the origin), via Sundman integral time
reparametrization $dt / ds = 4 \|w(s)\|^2$:

- **Forward pushforward**: maps a regularized collision-to-collision trajectory $w$ on
  $[0, S_{\max}]$ to a continuous synodic collision-to-collision trajectory $q$ on $[0, T_{\max}]$
  ($T_{\max} > 0$) solving the synodic equations on $(0, T_{\max})$ at the prescribed Jacobi level,
  preserving the exact `Nat.card` of interior radial local maxima and transporting regularized
  reflection/swap time-reversal and sign-flip deck symmetries to synodic symmetries.
- **Reverse lift**: uses the Lagrange–Jacobi virial inequality near both collision endpoints,
  two-sided Sundman $r^{-1/2}$ integrability, smooth unwrapped half-angle square-root lifting, and
  closed-interval $C^2$ endpoint extension to lift any synodic collision-to-collision trajectory on
  $[0, T_{\max}]$ to a regularized collision-to-collision solution $(w, w')$ on $[0, S_{\max}]$ with
  unique initial launch angle $\theta_0 \in [0, \pi)$ whose pushforward recovers $q$.

## Main declarations

- `Dynamics.leviCivitaPushTime`, `Dynamics.rtbpLeviCivitaPushOrbit`,
  `Dynamics.hillLeviCivitaPushOrbit`: Sundman forward time-change integral and synodic pushforward
  orbits for the planar RTBP and Hill systems.
- `Dynamics.rtbpLeviCivitaPushOrbit_deck_eqOn`, `Dynamics.hillLeviCivitaPushOrbit_deck_eqOn`,
  `Dynamics.rtbpLeviCivitaPushOrbit_refl_time_rev`,
  `Dynamics.hillLeviCivitaPushOrbit_refl_time_rev`,
  `Dynamics.hillLeviCivitaPushOrbit_swap_time_rev`: deck invariance and reflection/swap symmetry
  pushforward laws.
- `Dynamics.IsRTBPLeviCivitaSolutionOn.pushOrbit_collision`,
  `Dynamics.IsHillLeviCivitaSolutionOn.pushOrbit_collision`: forward regularized-to-synodic
  collision-to-collision trajectory correspondence and local-maxima `Nat.card` preservation.
- `Dynamics.exists_isRTBPLeviCivitaSolutionOn_of_collision`,
  `Dynamics.exists_isHillLeviCivitaSolutionOn_of_collision`: reverse synodic-to-regularized
  collision-to-collision trajectory lift with launch angle $\theta_0 \in [0, \pi)$.

## References

* Tere M-Seara, Mercè Ollé, Óscar Rodríguez, Jaume Soler, *Generalised analytical results on
  $n$-ejection-collision orbits in the RTBP. Analysis of bifurcations*, arXiv:2203.02950 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Sundman Pushforward Time Change, Orbits, and Private Kinematic Core -/

/-- Sundman physical time $t(s) = \int_0^s 4 \|w(u)\|^2\, du$ along a Levi-Civita curve $w$. -/
noncomputable def leviCivitaPushTime (w : ℝ → E₂) (s : ℝ) : ℝ :=
  sundmanTime (fun u ↦ 4 * ‖w u‖ ^ 2) s

lemma leviCivitaPushTime_def (w : ℝ → E₂) (s : ℝ) :
    leviCivitaPushTime w s = sundmanTime (fun u ↦ 4 * ‖w u‖ ^ 2) s := by rfl

@[simp, grind =] lemma leviCivitaPushTime_zero (w : ℝ → E₂) :
    leviCivitaPushTime w 0 = 0 := sundmanTime_zero _

/-- Synodic RTBP pushforward trajectory $q(t) = P_1(\mu) + \mathcal{L}(w(\sigma(t)))$. -/
noncomputable def rtbpLeviCivitaPushOrbit (μ S_max : ℝ) (w : ℝ → E₂) (t : ℝ) : E₂ :=
  rtbpPrimary1 μ + leviCivitaSq (w (sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t))

lemma rtbpLeviCivitaPushOrbit_def (μ S_max : ℝ) (w : ℝ → E₂) (t : ℝ) :
    rtbpLeviCivitaPushOrbit μ S_max w t =
      rtbpPrimary1 μ + leviCivitaSq (w (sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t)) := by rfl

/-- Synodic Hill pushforward trajectory $q(t) = \mathcal{L}(w(\sigma(t)))$. -/
noncomputable def hillLeviCivitaPushOrbit (S_max : ℝ) (w : ℝ → E₂) (t : ℝ) : E₂ :=
  leviCivitaSq (w (sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t))

lemma hillLeviCivitaPushOrbit_def (S_max : ℝ) (w : ℝ → E₂) (t : ℝ) :
    hillLeviCivitaPushOrbit S_max w t =
      leviCivitaSq (w (sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t)) := by rfl

/-- Translation identity relating `rtbpLeviCivitaPushOrbit` and `hillLeviCivitaPushOrbit`. -/
lemma rtbpLeviCivitaPushOrbit_eq_add_hill (μ S_max : ℝ) (w : ℝ → E₂) (t : ℝ) :
    rtbpLeviCivitaPushOrbit μ S_max w t = rtbpPrimary1 μ + hillLeviCivitaPushOrbit S_max w t := by
  rfl

/-- Continuity of any `IsRTBPLeviCivitaSolutionOn` trajectory on its domain. -/
theorem IsRTBPLeviCivitaSolutionOn.continuousOn {μ C : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C S w) : ContinuousOn w S := by
  rw [isRTBPLeviCivitaSolutionOn_def] at hsol
  rcases hsol with ⟨_, _, hdw, _, _⟩; exact fun s hs ↦ (hdw s hs).continuousWithinAt

/-- Continuity of any `IsHillLeviCivitaSolutionOn` trajectory on its domain. -/
theorem IsHillLeviCivitaSolutionOn.continuousOn {K : ℝ} {S : Set ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K S w) : ContinuousOn w S := by
  rw [isHillLeviCivitaSolutionOn_def] at hsol
  rcases hsol with ⟨_, hdw, _, _⟩; exact fun s hs ↦ (hdw s hs).continuousWithinAt

/-- Positivity of `leviCivitaPushTime w S_max` for any continuous curve nonvanishing on
`(0, S_max)`. -/
theorem leviCivitaPushTime_pos {S_max : ℝ} {w : ℝ → E₂} (hS : 0 < S_max)
    (hw : ContinuousOn w (Icc 0 S_max)) (hne : ∀ s ∈ Ioo 0 S_max, w s ≠ 0) :
    0 < leviCivitaPushTime w S_max :=
  sundmanTime_pos hS (continuousOn_const.mul (hw.norm.pow 2))
    fun s hs ↦ by positivity [norm_pos_iff.mpr (hne s hs)]

section PrivateCore

private lemma inner_coords (q v : E₂) : ⟪q, v⟫ = q 0 * v 0 + q 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma continuous_coord (i : Fin 2) : Continuous (fun w : E₂ ↦ w i) :=
  (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous

private lemma continuous_of_coords {f : E₂ → E₂}
    (h0 : Continuous (fun w ↦ f w 0)) (h1 : Continuous (fun w ↦ f w 1)) : Continuous f := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.comp_continuous_iff]
  exact continuous_pi fun i ↦ by fin_cases i; exacts [h0, h1]

private lemma continuousOn_of_coords {α : Type*} [TopologicalSpace α] {f : α → E₂} {s : Set α}
    (h0 : ContinuousOn (fun x ↦ f x 0) s) (h1 : ContinuousOn (fun x ↦ f x 1) s) :
    ContinuousOn f s := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.comp_continuousOn_iff,
    continuousOn_pi]
  exact fun i ↦ by fin_cases i; exacts [h0, h1]

private lemma continuous_planarJ : Continuous planarJ := by
  have h0 := continuous_coord 0; have h1 := continuous_coord 1
  exact continuous_of_coords (by simpa using h1.neg) (by simpa using h0)

private lemma continuous_leviCivitaSq : Continuous leviCivitaSq := by
  have h0 := continuous_coord 0; have h1 := continuous_coord 1
  exact continuous_of_coords (by simp only [leviCivitaSq_zero_apply]; fun_prop)
    (by simp only [leviCivitaSq_one_apply]; fun_prop)

private lemma hasDerivAt_norm_sq_comp {w : ℝ → E₂} {dw : E₂} {s : ℝ} (hd : HasDerivAt w dw s) :
    HasDerivAt (fun u ↦ ‖w u‖ ^ 2) (2 * ⟪w s, dw⟫) s := by
  simpa [Function.comp_def, nsmul_eq_mul] using
    (hasStrictFDerivAt_norm_sq (w s)).hasFDerivAt.comp_hasDerivAt s hd

private lemma leviCivita_second_deriv_rel {w dw G F : E₂} (hw : w ≠ 0)
    (hF : F = (‖dw‖ ^ 2 / ‖w‖ ^ 2) • w + (4 * ‖w‖ ^ 2) • leviCivitaAdj w G) :
    leviCivitaDeriv w (F - (8 * ‖w‖ ^ 2) • planarJ dw) + (2 : ℝ) • leviCivitaSq dw =
      (8 * ⟪w, dw⟫) • ((4 * ‖w‖ ^ 2)⁻¹ • leviCivitaDeriv w dw) +
        (4 * ‖w‖ ^ 2) ^ 2 • (G - (2 : ℝ) •
          planarJ ((4 * ‖w‖ ^ 2)⁻¹ • leviCivitaDeriv w dw)) := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  subst hF
  refine planarVec_ext ?_ ?_ <;>
    { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        leviCivitaDeriv_zero_apply, leviCivitaDeriv_one_apply, leviCivitaAdj_zero_apply,
        leviCivitaAdj_one_apply, leviCivitaSq_zero_apply, leviCivitaSq_one_apply,
        planarJ_zero_apply, planarJ_one_apply, inner_coords]
      rw [norm_sq_eq_coords w, norm_sq_eq_coords dw]
      have hn' : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by rwa [norm_sq_eq_coords] at hn
      field_simp [hn']; ring }

private lemma leviCivitaDeriv_injective {w u v : E₂} (hw : w ≠ 0)
    (h : leviCivitaDeriv w u = leviCivitaDeriv w v) : u = v := by
  have hn : 4 * ‖w‖ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  have hadj := congr_arg (leviCivitaAdj w) h
  rw [leviCivitaAdj_leviCivitaDeriv, leviCivitaAdj_leviCivitaDeriv] at hadj
  exact smul_right_injective E₂ hn hadj

/-- Time-reversal identity for `leviCivitaPushTime` and `sundmanInv` under norm reversal. -/
private lemma pushTime_and_sundmanInv_time_rev {S_max : ℝ} {w₁ w₂ : ℝ → E₂} (hS : 0 < S_max)
    (hw₁ : ContinuousOn w₁ (Icc 0 S_max)) (hne₁ : ∀ s ∈ Ioo 0 S_max, w₁ s ≠ 0)
    (hnorm : ∀ s ∈ Icc 0 S_max, ‖w₂ (S_max - s)‖ = ‖w₁ s‖) :
    leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max ∧
      ∀ t ∈ Icc 0 (leviCivitaPushTime w₁ S_max),
        sundmanInv (fun u ↦ 4 * ‖w₂ u‖ ^ 2) S_max (leviCivitaPushTime w₁ S_max - t) =
          S_max - sundmanInv (fun u ↦ 4 * ‖w₁ u‖ ^ 2) S_max t := by
  let g₁ : ℝ → ℝ := fun u ↦ 4 * ‖w₁ u‖ ^ 2
  let g₂ : ℝ → ℝ := fun u ↦ 4 * ‖w₂ u‖ ^ 2
  have hg_sym : ∀ u ∈ Icc 0 S_max, g₂ u = g₁ (S_max - u) := fun u hu ↦ by
    have hsub : S_max - u ∈ Icc 0 S_max := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    dsimp [g₁, g₂]; rw [← hnorm (S_max - u) hsub, sub_sub_cancel]
  have hg₁_cont : ContinuousOn g₁ (Icc 0 S_max) := continuousOn_const.mul (hw₁.norm.pow 2)
  have hg₁_pos : ∀ s ∈ Ioo 0 S_max, 0 < g₁ s :=
    fun s hs ↦ by dsimp [g₁]; positivity [norm_pos_iff.mpr (hne₁ s hs)]
  have hg₂_cont : ContinuousOn g₂ (Icc 0 S_max) :=
    (hg₁_cont.comp (continuousOn_const.sub continuousOn_id)
      fun u hu ↦ by dsimp; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr hg_sym
  have hg₂_pos : ∀ s ∈ Ioo 0 S_max, 0 < g₂ s := fun s hs ↦ by
    rw [hg_sym s (Ioo_subset_Icc_self hs)]; exact hg₁_pos _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hτ_rev : ∀ s ∈ Icc 0 S_max,
      sundmanTime g₂ (S_max - s) = sundmanTime g₁ S_max - sundmanTime g₁ s := fun s hs ↦ by
    rw [sundmanTime_def, sundmanTime_def, sundmanTime_def]
    have hcongr : ∫ u in (0 : ℝ)..(S_max - s), g₂ u =
        ∫ u in (0 : ℝ)..(S_max - s), g₁ (S_max - u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by linarith [hs.2])] at hu
        exact hg_sym u ⟨hu.1, by linarith [hu.2, hs.1]⟩
    rw [hcongr, intervalIntegral.integral_comp_sub_left g₁ S_max, sub_zero, sub_sub_cancel]
    have hi1 : IntervalIntegrable g₁ volume 0 s :=
      (hg₁_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
    have hi2 : IntervalIntegrable g₁ volume s S_max :=
      (hg₁_cont.mono (by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hT_eq : leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max := by
    have h0 := hτ_rev 0 ⟨le_rfl, hS.le⟩
    simpa [leviCivitaPushTime_def, sundmanTime_zero, g₁, g₂] using h0
  refine ⟨hT_eq, fun t ht ↦ ?_⟩
  obtain ⟨hs, hts⟩ := sundmanTime_sundmanInv hS hg₁_cont hg₁_pos ht
  have hsub_mem : S_max - sundmanInv g₁ S_max t ∈ Icc 0 S_max :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have heq_t : leviCivitaPushTime w₁ S_max - t =
      sundmanTime g₂ (S_max - sundmanInv g₁ S_max t) := by
    rw [hτ_rev _ hs, hts]; rfl
  rw [heq_t]
  exact sundmanInv_sundmanTime hS hg₂_cont hg₂_pos hsub_mem

/-- Shared forward pushforward core for both RTBP and Hill regularized trajectories. -/
private lemma leviCivita_pushforward_core {S_max C₀ : ℝ} {P₀ : E₂} {V W : E₂ → ℝ}
    {gradV F : E₂ → E₂} {w w' : ℝ → E₂} (hS : 0 < S_max) (hw0 : w 0 = 0) (hwS : w S_max = 0)
    (hne : ∀ s ∈ Ioo 0 S_max, w s ≠ 0)
    (hdw : ∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s)
    (hdw' : ∀ s ∈ Icc 0 S_max,
      HasDerivWithinAt w' (F (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) (Icc 0 S_max) s)
    (hen : ∀ s ∈ Icc 0 S_max, ‖w' s‖ ^ 2 = 8 * W (w s))
    (hW_pot : ∀ s ∈ Ioo 0 S_max, W (w s) = ‖w s‖ ^ 2 * (V (P₀ + leviCivitaSq (w s)) - C₀ / 2))
    (hF_grad : ∀ s ∈ Ioo 0 S_max, F (w s) =
      (8 * (V (P₀ + leviCivitaSq (w s)) - C₀ / 2)) • w s +
        (4 * ‖w s‖ ^ 2) • leviCivitaAdj (w s) (gradV (P₀ + leviCivitaSq (w s)))) :
    let T_max := leviCivitaPushTime w S_max
    let q := fun t ↦ P₀ + leviCivitaSq (w (sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t))
    0 < T_max ∧ ContinuousOn q (Icc 0 T_max) ∧ q 0 = P₀ ∧ q T_max = P₀ ∧
      (∀ t ∈ Ioo 0 T_max, q t ≠ P₀) ∧
      (∃ q' : ℝ → E₂, (∀ t ∈ Ioo 0 T_max, HasDerivAt q (q' t) t) ∧
        (∀ t ∈ Ioo 0 T_max, HasDerivAt q' (gradV (q t) - (2 : ℝ) • planarJ (q' t)) t) ∧
        (∀ t ∈ Ioo 0 T_max, 2 * V (q t) - ‖q' t‖ ^ 2 = C₀)) ∧
      (∀ s ∈ Icc 0 S_max, q (leviCivitaPushTime w s) = P₀ + leviCivitaSq (w s) ∧
        ‖q (leviCivitaPushTime w s) - P₀‖ = ‖w s‖ ^ 2) ∧
      Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ - P₀‖) t} =
        Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} := by
  let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
  have hw_cont : ContinuousOn w (Icc 0 S_max) := fun s hs ↦ (hdw s hs).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 S_max) := continuousOn_const.mul (hw_cont.norm.pow 2)
  have hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s :=
    fun s hs ↦ by dsimp [g]; positivity [norm_pos_iff.mpr (hne s hs)]
  let T_max := sundmanTime g S_max
  let σ : ℝ → ℝ := sundmanInv g S_max
  let q : ℝ → E₂ := fun t ↦ P₀ + leviCivitaSq (w (σ t))
  have hT_pos : 0 < T_max := sundmanTime_pos hS hg_cont hg_pos
  have hσ_cont : ContinuousOn σ (Icc 0 T_max) := continuousOn_sundmanInv hS hg_cont hg_pos
  have hσ_maps : MapsTo σ (Icc 0 T_max) (Icc 0 S_max) :=
    fun _ ht ↦ (sundmanTime_sundmanInv hS hg_cont hg_pos ht).1
  have hσ_oo : ∀ t ∈ Ioo 0 T_max, σ t ∈ Ioo 0 S_max := fun t ht ↦ by
    have hm := strictMonoOn_sundmanInv hS hg_cont hg_pos
    have ht_cc := Ioo_subset_Icc_self ht
    exact ⟨by simpa [σ, sundmanInv_zero hS hg_cont hg_pos] using hm ⟨le_rfl, hT_pos.le⟩ ht_cc ht.1,
      by simpa [σ, T_max, sundmanInv_sundmanTime hS hg_cont hg_pos ⟨hS.le, le_rfl⟩] using
        hm ht_cc ⟨hT_pos.le, le_rfl⟩ ht.2⟩
  have hq_cont : ContinuousOn q (Icc 0 T_max) :=
    continuousOn_const.add
      (continuous_leviCivitaSq.comp_continuousOn (hw_cont.comp hσ_cont hσ_maps))
  have hq0 : q 0 = P₀ := by simp [q, σ, sundmanInv_zero hS hg_cont hg_pos, hw0]
  have hqT : q T_max = P₀ := by
    simp [q, σ, T_max, sundmanInv_sundmanTime hS hg_cont hg_pos ⟨hS.le, le_rfl⟩, hwS]
  have hq_ne : ∀ t ∈ Ioo 0 T_max, q t ≠ P₀ := fun t ht h ↦
    hne (σ t) (hσ_oo t ht) ((leviCivitaSq_eq_zero_iff _).mp (add_eq_left.mp h))
  have hparam : ∀ s ∈ Icc 0 S_max, q (sundmanTime g s) = P₀ + leviCivitaSq (w s) ∧
      ‖q (sundmanTime g s) - P₀‖ = ‖w s‖ ^ 2 := fun s hs ↦ by
    have h1 : q (sundmanTime g s) = P₀ + leviCivitaSq (w s) := by
      simp [q, σ, sundmanInv_sundmanTime hS hg_cont hg_pos hs]
    exact ⟨h1, by rw [h1, add_sub_cancel_left, norm_leviCivitaSq]⟩
  have hcard : Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ - P₀‖) t} =
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} := by
    rw [← natCard_isLocalMax_comp_timeChange hS hg_cont hg_pos (fun τ ↦ ‖q τ - P₀‖)]
    have hset : {s : ℝ | s ∈ Ioo 0 S_max ∧
        IsLocalMax ((fun τ ↦ ‖q τ - P₀‖) ∘ sundmanTime g) s} =
        {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} := by
      ext s; simp only [mem_ofPred, and_congr_right_iff]; intro hs
      refine Filter.EventuallyEq.isLocalMax_iff ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact (hparam u (Ioo_subset_Icc_self hu)).2
    rw [hset]
  have hdw_oo : ∀ s ∈ Ioo 0 S_max, HasDerivAt w (w' s) s :=
    fun s hs ↦ (hdw s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdw'_oo : ∀ s ∈ Ioo 0 S_max,
      HasDerivAt w' (F (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) s :=
    fun s hs ↦ (hdw' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  let v_reg : ℝ → E₂ := fun s ↦ (g s)⁻¹ • leviCivitaDeriv (w s) (w' s)
  let q' : ℝ → E₂ := fun t ↦ v_reg (σ t)
  have hdq : ∀ t ∈ Ioo 0 T_max, HasDerivAt q (q' t) t := fun t ht ↦
    (((hasDerivAt_const (σ t) P₀).add (hasDerivAt_leviCivitaSq_comp (hdw_oo (σ t) (hσ_oo t ht))))
      |>.congr_deriv (zero_add _)).scomp t (hasDerivAt_sundmanInv hS hg_cont hg_pos ht)
  have hjac : ∀ t ∈ Ioo 0 T_max, 2 * V (q t) - ‖q' t‖ ^ 2 = C₀ := fun t ht ↦ by
    have hs := hσ_oo t ht
    have hn0 : ‖w (σ t)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne (σ t) hs)
    have hnsq : ‖q' t‖ ^ 2 = ‖w' (σ t)‖ ^ 2 / (4 * ‖w (σ t)‖ ^ 2) := by
      dsimp [q', v_reg, g]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_leviCivitaDeriv_sq]; field_simp [hn0]
    have hen_s := hen (σ t) (Ioo_subset_Icc_self hs)
    rw [hW_pot (σ t) hs] at hen_s; rw [hnsq, hen_s]; dsimp [q]; field_simp [hn0]; ring
  have hdq' : ∀ t ∈ Ioo 0 T_max, HasDerivAt q' (gradV (q t) - (2 : ℝ) • planarJ (q' t)) t := by
    intro t ht; set s := σ t; have hs := hσ_oo t ht
    have hws : w s ≠ 0 := hne s hs
    have hgp : g s ≠ 0 := (hg_pos s hs).ne'
    have hn0 : ‖w s‖ ≠ 0 := norm_ne_zero_iff.mpr hws
    have hg_d : HasDerivAt g (8 * ⟪w s, w' s⟫) s :=
      ((hasDerivAt_norm_sq_comp (hdw_oo s hs)).const_mul 4).congr_deriv (by ring)
    have hN_d := hasDerivAt_leviCivitaDeriv_comp (hdw_oo s hs) (hdw'_oo s hs)
    have hF_s : F (w s) = (‖w' s‖ ^ 2 / ‖w s‖ ^ 2) • w s +
        (4 * ‖w s‖ ^ 2) • leviCivitaAdj (w s) (gradV (q t)) := by
      have hen_s := hen s (Ioo_subset_Icc_self hs); rw [hW_pot s hs] at hen_s
      have hdiv : ‖w' s‖ ^ 2 / ‖w s‖ ^ 2 = 8 * (V (P₀ + leviCivitaSq (w s)) - C₀ / 2) := by
        rw [hen_s]; field_simp [hn0]
      rw [hdiv, hF_grad s hs]
    have hrel := leviCivita_second_deriv_rel hws hF_s
    have hv_d : HasDerivAt v_reg (g s • (gradV (q t) - (2 : ℝ) • planarJ (q' t))) s := by
      refine ((hg_d.inv hgp).smul hN_d).congr_deriv ?_
      change (g s)⁻¹ • _ + _ = g s • (gradV (q t) - (2 : ℝ) • planarJ (v_reg s))
      dsimp only [v_reg, g] at hrel ⊢; rw [hrel]
      refine planarVec_ext ?_ ?_ <;>
        { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hn0]; ring }
    exact (hv_d.scomp t (hasDerivAt_sundmanInv hS hg_cont hg_pos ht)).congr_deriv
      (by rw [smul_smul, inv_mul_cancel₀ hgp, one_smul])
  exact ⟨hT_pos, hq_cont, hq0, hqT, hq_ne, ⟨q', hdq, hdq', hjac⟩, hparam, hcard⟩

/-- Polar angle selection in `[0, π)` after choosing the sign of a nonzero planar vector. -/
private lemma exists_sign_polar_angle_Ico_pi {v : E₂} {R : ℝ} (hR : 0 < R) (hv : ‖v‖ ^ 2 = R ^ 2) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ θ₀ ∈ Ico 0 Real.pi,
      ε • v = planarVec (R * Real.cos θ₀) (R * Real.sin θ₀) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; nlinarith
  have hchoose : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (0 < (ε • v) 1 ∨ ((ε • v) 1 = 0 ∧ 0 < (ε • v) 0)) := by
    rcases lt_trichotomy (v 1) 0 with hv1 | hv1 | hv1
    · exact ⟨-1, Or.inr rfl, Or.inl (by rw [PiLp.smul_apply, smul_eq_mul]; linarith)⟩
    · rcases lt_or_gt_of_ne (fun h0 : v 0 = 0 ↦ hv_ne (planarVec_ext h0 hv1)) with hv0 | hv0
      · exact ⟨-1, Or.inr rfl,
          Or.inr ⟨by simp [hv1], by rw [PiLp.smul_apply, smul_eq_mul]; linarith⟩⟩
      · exact ⟨1, Or.inl rfl, Or.inr ⟨by simp [hv1], by simpa using hv0⟩⟩
    · exact ⟨1, Or.inl rfl, Or.inl (by simp [hv1])⟩
  obtain ⟨ε, hε, hpos⟩ := hchoose
  let u := ε • v
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = R ^ 2 := by
    rw [← norm_sq_eq_coords, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hε2, one_mul, hv]
  have habs0 : |u 0| ≤ R := by
    have hsq : |u 0| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (u 1)]
    nlinarith [abs_nonneg (u 0)]
  have hdiv_le : u 0 / R ≤ 1 := (div_le_one hR).mpr (le_of_abs_le habs0)
  have hneg_lt : -1 < u 0 / R := by
    rw [lt_div_iff₀ hR]; by_contra! hle
    have hu0_eq : u 0 = -R := by linarith [neg_le_of_abs_le habs0]
    have hu1_zero : u 1 = 0 := by nlinarith [sq_nonneg (u 1)]
    rcases hpos with h1 | ⟨_, h0⟩ <;> linarith
  let θ₀ := Real.arccos (u 0 / R)
  have hθ_mem : θ₀ ∈ Ico 0 Real.pi := ⟨Real.arccos_nonneg _, by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hneg_lt.le, hdiv_le⟩ hneg_lt⟩
  have hcos : R * Real.cos θ₀ = u 0 := by
    rw [Real.cos_arccos hneg_lt.le hdiv_le]; field_simp [hR.ne']
  have hu1_nn : 0 ≤ u 1 := by rcases hpos with h1 | ⟨h1, _⟩ <;> linarith
  have hsin : R * Real.sin θ₀ = u 1 := by
    have h1 : 1 - (u 0 / R) ^ 2 = (u 1 / R) ^ 2 := by field_simp [hR.ne']; linarith
    rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg hu1_nn hR.le)]; field_simp [hR.ne']
  exact ⟨ε, hε, θ₀, hθ_mem, planarVec_ext (by simp [u, ← hcos]) (by simp [u, ← hsin])⟩

/-- Shared two-sided collision Sundman integrability from local virial lower bounds. -/
private lemma two_sided_virial_integrable {T_max c η : ℝ} {z z' z'' : ℝ → E₂}
    (hT : 0 < T_max) (hc : 0 < c) (hη : 0 < η) (hz_cont : ContinuousOn z (Icc 0 T_max))
    (hz0 : z 0 = 0) (hzT : z T_max = 0) (hz_ne : ∀ t ∈ Ioo 0 T_max, z t ≠ 0)
    (hz : ∀ t ∈ Ioo 0 T_max, HasDerivAt z (z' t) t)
    (hz' : ∀ t ∈ Ioo 0 T_max, HasDerivAt z' (z'' t) t)
    (hvirial : ∀ t ∈ Ioo 0 T_max, ‖z t‖ < η → c / ‖z t‖ ≤ 2 * ‖z' t‖ ^ 2 + 2 * ⟪z t, z'' t⟫) :
    IntervalIntegrable (fun t ↦ (4 * ‖z t‖)⁻¹) volume 0 T_max := by
  let r_sq : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2
  let d₁ : ℝ → ℝ := fun t ↦ 2 * ⟪z t, z' t⟫
  let d₂ : ℝ → ℝ := fun t ↦ 2 * ‖z' t‖ ^ 2 + 2 * ⟪z t, z'' t⟫
  have hd₁ : ∀ t ∈ Ioo 0 T_max, HasDerivAt r_sq (d₁ t) t :=
    fun t ht ↦ hasDerivAt_norm_sq_comp (hz t ht)
  have hd₂ : ∀ t ∈ Ioo 0 T_max, HasDerivAt d₁ (d₂ t) t := fun t ht ↦
    (((hz t ht).inner ℝ (hz' t ht)).const_mul 2).congr_deriv
      (by dsimp [d₂]; rw [real_inner_self_eq_norm_sq]; ring)
  have hr0_norm : Tendsto (fun t ↦ ‖z t‖) (𝓝[>] 0) (𝓝 0) := by
    have hc0 := (hz_cont.norm.continuousWithinAt ⟨le_rfl, hT.le⟩).tendsto
    rw [hz0, norm_zero] at hc0
    exact hc0.mono_left (by
      rw [show Icc 0 T_max = Ici 0 ∩ Iic T_max by ext; simp,
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iic_mem_nhds hT))]
      exact nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hrT_norm : Tendsto (fun t ↦ ‖z t‖) (𝓝[<] T_max) (𝓝 0) := by
    have hcT := (hz_cont.norm.continuousWithinAt ⟨hT.le, le_rfl⟩).tendsto
    rw [hzT, norm_zero] at hcT
    exact hcT.mono_left (by
      rw [show Icc 0 T_max = Iic T_max ∩ Ici 0 by ext; simp [and_comm],
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ici_mem_nhds hT))]
      exact nhdsWithin_mono _ Iio_subset_Iic_self)
  obtain ⟨u₁, hu₁_pos, hu₁_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hr0_norm.eventually (Iio_mem_nhds hη))
  obtain ⟨u₂, hu₂_lt, hu₂_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hrT_norm.eventually (Iio_mem_nhds hη))
  have hδ₁ : 0 < min u₁ T_max := lt_min hu₁_pos hT
  have hδ₂ : 0 < min (T_max - u₂) T_max := lt_min (sub_pos.mpr hu₂_lt) hT
  have hint_sq := intervalIntegrable_inv_sqrt_of_second_deriv_ge_two_sided
    hδ₁ (min_le_right _ _) hδ₂ (min_le_right _ _) hc hc
    (by simpa [r_sq] using hr0_norm.pow 2) (by simpa [r_sq] using hrT_norm.pow 2)
    (fun t ht ↦ sq_pos_of_pos (norm_pos_iff.mpr (hz_ne t ht))) hd₁ hd₂
    (fun t ht ↦ by
      rw [Real.sqrt_sq (norm_nonneg _)]
      exact hvirial t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        (hu₁_sub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩))
    (fun t ht ↦ by
      rw [Real.sqrt_sq (norm_nonneg _)]
      have h1 : 0 < t := lt_of_le_of_lt (by linarith [min_le_right (T_max - u₂) T_max]) ht.1
      have h2 : u₂ < t := lt_of_le_of_lt (by linarith [min_le_left (T_max - u₂) T_max]) ht.1
      exact hvirial t ⟨h1, ht.2⟩ (hu₂_sub ⟨h2, ht.2⟩))
  exact hint_sq.congr fun t _ ↦ by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Shared reverse collision-to-collision lift core for both RTBP and Hill systems. -/
private lemma leviCivita_lift_core {T_max C₀ R₀ : ℝ} {P₀ : E₂} {V W : E₂ → ℝ}
    {gradV F : E₂ → E₂} {z z' z'' : ℝ → E₂} (hT : 0 < T_max) (hR₀ : 0 < R₀)
    (hz_cont : ContinuousOn z (Icc 0 T_max)) (hz0 : z 0 = 0) (hzT : z T_max = 0)
    (hz_ne : ∀ t ∈ Ioo 0 T_max, z t ≠ 0)
    (hz : ∀ t ∈ Ioo 0 T_max, HasDerivAt z (z' t) t)
    (hz' : ∀ t ∈ Ioo 0 T_max, HasDerivAt z' (z'' t) t)
    (hz''_eq : ∀ t ∈ Ioo 0 T_max, z'' t = gradV (P₀ + z t) - (2 : ℝ) • planarJ (z' t))
    (hz''_cont : ContinuousOn z'' (Ioo 0 T_max))
    (hjac : ∀ t ∈ Ioo 0 T_max, 2 * V (P₀ + z t) - ‖z' t‖ ^ 2 = C₀)
    (hint : IntervalIntegrable (fun t ↦ (4 * ‖z t‖)⁻¹) volume 0 T_max)
    (hW0 : 8 * W 0 = R₀ ^ 2) (hW_neg : ∀ y, W (-y) = W y) (hF_neg : ∀ y, F (-y) = -F y)
    (hW_pot : ∀ y : E₂, y ≠ 0 → W y = ‖y‖ ^ 2 * (V (P₀ + leviCivitaSq y) - C₀ / 2))
    (hF_grad : ∀ y : E₂, y ≠ 0 → leviCivitaSq y ∈ z '' Ioo 0 T_max →
      F y = (8 * (V (P₀ + leviCivitaSq y) - C₀ / 2)) • y +
        (4 * ‖y‖ ^ 2) • leviCivitaAdj y (gradV (P₀ + leviCivitaSq y)))
    (hWF_diff : ∀ y : E₂, y = 0 ∨ leviCivitaSq y ∈ z '' Ioo 0 T_max →
      HasFDerivAt (fun x ↦ 4 * W x) (innerSL ℝ (F y)) y)
    (hWF_cont : ∀ {S : Set ℝ} {u : ℝ → E₂}, ContinuousOn u S →
      (∀ s ∈ S, u s = 0 ∨ leviCivitaSq (u s) ∈ z '' Ioo 0 T_max) →
      ContinuousOn (fun s ↦ F (u s)) S ∧ ContinuousOn (fun s ↦ W (u s)) S) :
    ∃ S_max > 0, ∃ θ₀ ∈ Ico 0 Real.pi, ∃ w w' : ℝ → E₂,
      (∀ s ∈ Icc 0 S_max, w s = 0 ∨ leviCivitaSq (w s) ∈ z '' Ioo 0 T_max) ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max,
        HasDerivWithinAt w' (F (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, ‖w' s‖ ^ 2 = 8 * W (w s)) ∧
      w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
      w' 0 = planarVec (R₀ * Real.cos θ₀) (R₀ * Real.sin θ₀) ∧
      leviCivitaPushTime w S_max = T_max ∧
      (∀ t ∈ Icc 0 T_max,
        P₀ + leviCivitaSq (w (sundmanInv (fun u ↦ 4 * ‖w u‖ ^ 2) S_max t)) = P₀ + z t) := by
  let h : ℝ → ℝ := fun t ↦ (4 * ‖z t‖)⁻¹
  let S_of : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, h x
  have hS0 : S_of 0 = 0 := intervalIntegral.integral_same
  have hh_pos : ∀ t ∈ Ioo 0 T_max, 0 < h t :=
    fun t ht ↦ by dsimp [h]; positivity [norm_pos_iff.mpr (hz_ne t ht)]
  have hh_cont : ContinuousOn h (Ioo 0 T_max) :=
    ContinuousOn.inv₀ (continuousOn_const.mul (hz_cont.mono Ioo_subset_Icc_self).norm)
      fun t ht ↦ by positivity [norm_pos_iff.mpr (hz_ne t ht)]
  have hS_cont : ContinuousOn S_of (Icc 0 T_max) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rwa [uIcc_of_le hT.le] at hp
  have hS_deriv : ∀ t ∈ Ioo 0 T_max, HasDerivAt S_of (h t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set
        (by rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2.le))
      (hh_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hh_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hS_mono : StrictMonoOn S_of (Icc 0 T_max) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T_max) hS_cont
      (by rw [interior_Icc]; exact fun t ht ↦ (hS_deriv t ht).hasDerivWithinAt)
      (by rw [interior_Icc]; exact hh_pos)
  let S_max := S_of T_max
  have hS_pos : 0 < S_max := by simpa [hS0] using hS_mono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  let τ : ℝ → ℝ := fun s ↦ sInf {t ∈ Icc 0 T_max | s ≤ S_of t}
  have hτ_left : ∀ t ∈ Icc 0 T_max, τ (S_of t) = t := fun t ht ↦ by
    have hset : {u ∈ Icc 0 T_max | S_of t ≤ S_of u} = Icc t T_max := by
      ext u; simp only [mem_ofPred, mem_Icc]
      exact ⟨fun ⟨hu, hle⟩ ↦ ⟨(hS_mono.le_iff_le ht hu).mp hle, hu.2⟩,
        fun ⟨htu, huT⟩ ↦ ⟨⟨ht.1.trans htu, huT⟩,
          (hS_mono.le_iff_le ht ⟨ht.1.trans htu, huT⟩).mpr htu⟩⟩
    dsimp only [τ]; rw [hset, csInf_Icc ht.2]
  have hτ_right : ∀ s ∈ Icc 0 S_max, τ s ∈ Icc 0 T_max ∧ S_of (τ s) = s := fun s hs ↦ by
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hT.le hS_cont (by simpa [hS0] using hs)
    rw [hτ_left t ht]; exact ⟨ht, rfl⟩
  have hτ0 : τ 0 = 0 := by simpa [hS0] using hτ_left 0 ⟨le_rfl, hT.le⟩
  have hτS : τ S_max = T_max := hτ_left T_max ⟨hT.le, le_rfl⟩
  have hτ_mono : StrictMonoOn τ (Icc 0 S_max) := fun s₁ hs₁ s₂ hs₂ hlt ↦
    (hS_mono.lt_iff_lt (hτ_right s₁ hs₁).1 (hτ_right s₂ hs₂).1).mp
      (by rwa [(hτ_right s₁ hs₁).2, (hτ_right s₂ hs₂).2])
  have hτ_oo : ∀ s ∈ Ioo 0 S_max, τ s ∈ Ioo 0 T_max := fun s hs ↦
    ⟨(by simpa [hτ0] using hτ_mono ⟨le_rfl, hS_pos.le⟩ (Ioo_subset_Icc_self hs) hs.1),
     (by simpa [hτS] using hτ_mono (Ioo_subset_Icc_self hs) ⟨hS_pos.le, le_rfl⟩ hs.2)⟩
  have hτ_cont : ContinuousOn τ (Icc 0 S_max) := by
    let e : Icc 0 T_max ≃ Icc 0 S_max :=
      { toFun := fun t ↦ ⟨S_of t.val,
          ⟨(by simpa [hS0] using hS_mono.monotoneOn ⟨le_rfl, hT.le⟩ t.property t.property.1),
           hS_mono.monotoneOn t.property ⟨hT.le, le_rfl⟩ t.property.2⟩⟩
        invFun := fun s ↦ ⟨τ s.val, (hτ_right s.val s.property).1⟩
        left_inv := fun t ↦ Subtype.ext (hτ_left t.val t.property)
        right_inv := fun s ↦ Subtype.ext (hτ_right s.val s.property).2 }
    have : CompactSpace (Icc 0 T_max) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0 : ℝ)) (b := T_max))
    have he_cont : Continuous e :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hS_cont) _
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp he_cont.homeoOfEquivCompactToT2.symm.continuous
  have hτ_deriv : ∀ s ∈ Ioo 0 S_max, HasDerivAt τ (4 * ‖z (τ s)‖) s := fun s hs ↦ by
    have ht := hτ_oo s hs
    refine (HasDerivAt.of_local_left_inverse (hτ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      (hS_deriv (τ s) ht) (hh_pos (τ s) ht).ne' ?_).congr_deriv (inv_inv _)
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu; exact (hτ_right u hu).2
  obtain ⟨wt, wt', wt'', hwt_sq, hwt_d, hwt'_d, _⟩ :=
    exists_hasDerivAt_leviCivitaSq_lift hT hz_ne hz hz' hz''_cont
  let w₀ : ℝ → E₂ := fun s ↦ if s ∈ Ioo 0 S_max then wt (τ s) else 0
  have hw₀_0 : w₀ 0 = 0 := by simp [w₀]
  have hw₀_S : w₀ S_max = 0 := by simp [w₀]
  have hw₀_oo : ∀ s ∈ Ioo 0 S_max, w₀ s = wt (τ s) := fun s hs ↦ ite_eq_left hs
  have hw₀_sq : ∀ s ∈ Ioo 0 S_max, leviCivitaSq (w₀ s) = z (τ s) :=
    fun s hs ↦ by rw [hw₀_oo s hs, hwt_sq (τ s) (hτ_oo s hs)]
  have hw₀_ne : ∀ s ∈ Ioo 0 S_max, w₀ s ≠ 0 := fun s hs h0 ↦
    hz_ne (τ s) (hτ_oo s hs) (by rw [← hw₀_sq s hs, h0, leviCivitaSq_zero])
  have hw₀_norm_sq : ∀ s ∈ Icc 0 S_max, ‖w₀ s‖ ^ 2 = ‖z (τ s)‖ := fun s hs ↦ by
    by_cases h0 : s = 0
    · subst h0; simp [hw₀_0, hτ0, hz0]
    · by_cases hS : s = S_max
      · subst hS; simp [hw₀_S, hτS, hzT]
      · rw [← norm_leviCivitaSq,
          hw₀_sq s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 hS⟩]
  have hτ_deriv' : ∀ s ∈ Ioo 0 S_max, HasDerivAt τ (4 * ‖w₀ s‖ ^ 2) s := fun s hs ↦ by
    rw [hw₀_norm_sq s (Ioo_subset_Icc_self hs)]; exact hτ_deriv s hs
  let w₀' : ℝ → E₂ := fun s ↦ (4 * ‖w₀ s‖ ^ 2) • wt' (τ s)
  have hw₀_d : ∀ s ∈ Ioo 0 S_max, HasDerivAt w₀ (w₀' s) s := fun s hs ↦
    ((hwt_d (τ s) (hτ_oo s hs)).scomp s (hτ_deriv' s hs)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu; exact hw₀_oo u hu)
  have hw₀_cont : ContinuousOn w₀ (Icc 0 S_max) := fun s hs ↦ by
    by_cases h0 : s = 0
    · subst h0; rw [ContinuousWithinAt, hw₀_0, tendsto_zero_iff_norm_tendsto_zero]
      have hzt := Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hz_cont.comp hτ_cont fun _ hu ↦ (hτ_right _ hu).1).norm.continuousWithinAt
          ⟨le_rfl, hS_pos.le⟩)
      simp only [Function.comp_def, hτ0, hz0, norm_zero, Real.sqrt_zero] at hzt
      refine hzt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [← hw₀_norm_sq u hu, norm_nonneg, Real.sqrt_sq]
    · rcases eq_or_ne s S_max with rfl | hS
      · rw [ContinuousWithinAt, hw₀_S, tendsto_zero_iff_norm_tendsto_zero]
        have hzt := Real.continuous_sqrt.continuousAt.tendsto.comp
          ((hz_cont.comp hτ_cont fun _ hu ↦ (hτ_right _ hu).1).norm.continuousWithinAt
            ⟨hS_pos.le, le_rfl⟩)
        simp only [Function.comp_def, hτS, hzT, norm_zero, Real.sqrt_zero] at hzt
        refine hzt.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp only [← hw₀_norm_sq u hu, norm_nonneg, Real.sqrt_sq]
      · exact (hw₀_d s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),
          lt_of_le_of_ne hs.2 hS⟩).continuousAt.continuousWithinAt
  have hw₀_img : ∀ s ∈ Icc 0 S_max, w₀ s = 0 ∨ leviCivitaSq (w₀ s) ∈ z '' Ioo 0 T_max :=
    fun s _ ↦ if hs_oo : s ∈ Ioo 0 S_max then Or.inr ⟨τ s, hτ_oo s hs_oo, (hw₀_sq s hs_oo).symm⟩
      else Or.inl (ite_eq_right hs_oo)
  let w₀'' : ℝ → E₂ := fun s ↦
    (8 * ⟪w₀ s, w₀' s⟫) • wt' (τ s) + (4 * ‖w₀ s‖ ^ 2) ^ 2 • wt'' (τ s)
  have hw₀'_d : ∀ s ∈ Ioo 0 S_max, HasDerivAt w₀' (w₀'' s) s := fun s hs ↦ by
    have hg_d : HasDerivAt (fun u ↦ 4 * ‖w₀ u‖ ^ 2) (8 * ⟪w₀ s, w₀' s⟫) s :=
      ((hasDerivAt_norm_sq_comp (hw₀_d s hs)).const_mul 4).congr_deriv (by ring)
    exact (hg_d.smul ((hwt'_d (τ s) (hτ_oo s hs)).scomp s (hτ_deriv' s hs))).congr_deriv
      (by dsimp [w₀'']; rw [smul_smul, ← sq, add_comm])
  have hvel_rel : ∀ s ∈ Ioo 0 S_max,
      leviCivitaDeriv (w₀ s) (w₀' s) = (4 * ‖w₀ s‖ ^ 2) • z' (τ s) := fun s hs ↦
    (((hz (τ s) (hτ_oo s hs)).scomp s (hτ_deriv' s hs)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu; exact hw₀_sq u hu)).unique
      (hasDerivAt_leviCivitaSq_comp (hw₀_d s hs)) |>.symm
  have hen_oo : ∀ s ∈ Ioo 0 S_max, ‖w₀' s‖ ^ 2 = 8 * W (w₀ s) := fun s hs ↦ by
    have hn : ‖w₀ s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw₀_ne s hs))
    have hv : 4 * ‖w₀ s‖ ^ 2 * ‖w₀' s‖ ^ 2 = (4 * ‖w₀ s‖ ^ 2) ^ 2 * ‖z' (τ s)‖ ^ 2 := by
      rw [← norm_leviCivitaDeriv_sq, hvel_rel s hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hj := hjac (τ s) (hτ_oo s hs); rw [← hw₀_sq s hs] at hj
    rw [hW_pot (w₀ s) (hw₀_ne s hs)]
    have h1 : ‖w₀' s‖ ^ 2 = 4 * ‖w₀ s‖ ^ 2 * ‖z' (τ s)‖ ^ 2 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hn) (by linear_combination hv)
    rw [h1]; linear_combination -4 * ‖w₀ s‖ ^ 2 * hj
  have hw₀''_ode : ∀ s ∈ Ioo 0 S_max,
      w₀'' s = F (w₀ s) - (8 * ‖w₀ s‖ ^ 2) • planarJ (w₀' s) := fun s hs ↦ by
    have hws := hw₀_ne s hs
    have hn0 : ‖w₀ s‖ ≠ 0 := norm_ne_zero_iff.mpr hws
    have hd_lhs := hasDerivAt_leviCivitaDeriv_comp (hw₀_d s hs) (hw₀'_d s hs)
    have hg_d : HasDerivAt (fun u ↦ 4 * ‖w₀ u‖ ^ 2) (8 * ⟪w₀ s, w₀' s⟫) s :=
      ((hasDerivAt_norm_sq_comp (hw₀_d s hs)).const_mul 4).congr_deriv (by ring)
    have hd_rhs := (hg_d.smul ((hz' (τ s) (hτ_oo s hs)).scomp s (hτ_deriv' s hs))).congr_deriv
      (by rw [smul_smul, ← sq, add_comm])
    have heq_d := ((hd_rhs.congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu; exact hvel_rel u hu)).unique
      hd_lhs).symm
    dsimp only [Function.comp_apply] at heq_d
    have hz'_s : z' (τ s) = (4 * ‖w₀ s‖ ^ 2)⁻¹ • leviCivitaDeriv (w₀ s) (w₀' s) := by
      rw [hvel_rel s hs, inv_smul_smul₀ (by positivity)]
    have hF_s : F (w₀ s) = (‖w₀' s‖ ^ 2 / ‖w₀ s‖ ^ 2) • w₀ s +
        (4 * ‖w₀ s‖ ^ 2) • leviCivitaAdj (w₀ s) (gradV (P₀ + leviCivitaSq (w₀ s))) := by
      have hen_s := hen_oo s hs; rw [hW_pot (w₀ s) hws] at hen_s
      have hdiv : ‖w₀' s‖ ^ 2 / ‖w₀ s‖ ^ 2 =
          8 * (V (P₀ + leviCivitaSq (w₀ s)) - C₀ / 2) := by rw [hen_s]; field_simp [hn0]
      rw [hdiv]; exact hF_grad (w₀ s) hws ⟨τ s, hτ_oo s hs, (hw₀_sq s hs).symm⟩
    have hrel := leviCivita_second_deriv_rel hws hF_s
    rw [hz''_eq (τ s) (hτ_oo s hs), ← hw₀_sq s hs, hz'_s] at heq_d
    exact leviCivitaDeriv_injective hws (add_right_cancel (heq_d.trans hrel.symm))
  obtain ⟨hF_w₀_cont, hW_w₀_cont⟩ := hWF_cont hw₀_cont hw₀_img
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_w₀_cont
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_w₀_cont
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₀_cont
  have hM_bound : ∀ s ∈ Ioo 0 S_max, ‖w₀'' s‖ ≤ |MF| + 8 * Mw ^ 2 * √(8 * |MW| + 1) := fun s hs ↦ by
    have hs_cc := Ioo_subset_Icc_self hs; rw [hw₀''_ode s hs]
    have hF_le : ‖F (w₀ s)‖ ≤ |MF| := (hMF s hs_cc).trans (le_abs_self _)
    have hw_sq : ‖w₀ s‖ ^ 2 ≤ Mw ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMw s hs_cc) 2
    have hw'_le : ‖w₀' s‖ ≤ √(8 * |MW| + 1) := by
      have hW_le : W (w₀ s) ≤ |MW| :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMW s hs_cc).trans (le_abs_self MW))
      rw [← Real.sqrt_sq (norm_nonneg (w₀' s))]
      exact Real.sqrt_le_sqrt (by linarith [hen_oo s hs])
    calc ‖F (w₀ s) - (8 * ‖w₀ s‖ ^ 2) • planarJ (w₀' s)‖
        ≤ ‖F (w₀ s)‖ + ‖(8 * ‖w₀ s‖ ^ 2) • planarJ (w₀' s)‖ := norm_sub_le _ _
      _ = ‖F (w₀ s)‖ + 8 * ‖w₀ s‖ ^ 2 * ‖w₀' s‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_planarJ]
      _ ≤ |MF| + 8 * Mw ^ 2 * √(8 * |MW| + 1) :=
          add_le_add hF_le (mul_le_mul (by linarith) hw'_le (norm_nonneg _) (by positivity))
  obtain ⟨_, w₀'_ext, hext_oo, hw₀'_cont, _, _, hdw₀_Icc, hdw₀'_Icc_gen⟩ :=
    exists_hasDerivWithinAt_Icc_of_bounded_second_deriv hS_pos hw₀_cont hw₀_d hw₀'_d hM_bound
  have hdw₀'_Icc : ∀ s ∈ Icc 0 S_max,
      HasDerivWithinAt w₀'_ext (F (w₀ s) - (8 * ‖w₀ s‖ ^ 2) • planarJ (w₀'_ext s))
        (Icc 0 S_max) s :=
    hdw₀'_Icc_gen (fun y v ↦ F y - (8 * ‖y‖ ^ 2) • planarJ v) hw₀''_ode
      (hF_w₀_cont.sub ((continuousOn_const.mul (hw₀_cont.norm.pow 2)).smul
        (continuous_planarJ.comp_continuousOn hw₀'_cont)))
  have hen_Icc : ∀ s ∈ Icc 0 S_max, ‖w₀'_ext s‖ ^ 2 = 8 * W (w₀ s) := by
    let s₀ := S_max / 2
    have hs₀_oo : s₀ ∈ Ioo 0 S_max := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hd0 : ∀ u ∈ Icc 0 S_max,
        HasDerivWithinAt (fun x ↦ 8 * W (w₀ x) - ‖w₀'_ext x‖ ^ 2) 0 (Icc 0 S_max) u :=
      fun u hu ↦ by
      have hp : HasDerivWithinAt (fun x ↦ 4 * W (w₀ x)) ⟪F (w₀ u), w₀'_ext u⟫ (Icc 0 S_max) u := by
        simpa [Function.comp_def] using
          (hWF_diff (w₀ u) (hw₀_img u hu)).comp_hasDerivWithinAt u (hdw₀_Icc u hu)
      have hp2 : HasDerivWithinAt (fun x ↦ 8 * W (w₀ x))
          (2 * ⟪F (w₀ u), w₀'_ext u⟫) (Icc 0 S_max) u :=
        (hp.const_mul 2).congr (fun _ _ ↦ by ring) (by ring)
      have hk : HasDerivWithinAt (fun x ↦ ‖w₀'_ext x‖ ^ 2)
          (2 * ⟪w₀'_ext u, F (w₀ u) - (8 * ‖w₀ u‖ ^ 2) • planarJ (w₀'_ext u)⟫)
          (Icc 0 S_max) u := by
        simpa [Function.comp_def, nsmul_eq_mul] using
          (hasStrictFDerivAt_norm_sq (w₀'_ext u)).hasFDerivAt.comp_hasDerivWithinAt u
            (hdw₀'_Icc u hu)
      refine (hp2.sub hk).congr_deriv ?_
      rw [inner_sub_right, real_inner_smul_right, inner_self_planarJ, mul_zero, sub_zero,
        real_inner_comm (w₀'_ext u), sub_self]
    intro s hs
    have hc := (convex_Icc 0 S_max).norm_image_sub_le_of_norm_hasDerivWithin_le hd0 (C := 0)
      (fun _ _ ↦ by simp) (Ioo_subset_Icc_self hs₀_oo) hs
    have heq : 8 * W (w₀ s) - ‖w₀'_ext s‖ ^ 2 = 8 * W (w₀ s₀) - ‖w₀'_ext s₀‖ ^ 2 :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hc))
    have hs₀_en : ‖w₀'_ext s₀‖ ^ 2 = 8 * W (w₀ s₀) := by
      rw [hext_oo s₀ hs₀_oo]; exact hen_oo s₀ hs₀_oo
    linarith
  have hv0_sq : ‖w₀'_ext 0‖ ^ 2 = R₀ ^ 2 := by rw [hen_Icc 0 ⟨le_rfl, hS_pos.le⟩, hw₀_0, hW0]
  obtain ⟨ε, hε, θ₀, hθ₀, hv0_polar⟩ := exists_sign_polar_angle_Ico_pi hR₀ hv0_sq
  let w : ℝ → E₂ := fun s ↦ ε • w₀ s
  let w' : ℝ → E₂ := fun s ↦ ε • w₀'_ext s
  have hw_cont : ContinuousOn w (Icc 0 S_max) := hw₀_cont.const_smul ε
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hw_sq_eq : ∀ s, leviCivitaSq (w s) = leviCivitaSq (w₀ s) :=
    fun s ↦ by rw [leviCivitaSq_smul, hε_sq, one_smul]
  have hw_norm_sq : ∀ s, ‖w s‖ ^ 2 = ‖w₀ s‖ ^ 2 := fun s ↦ by
    rw [← norm_leviCivitaSq, hw_sq_eq, norm_leviCivitaSq]
  have hpush_eq_τ : ∀ s ∈ Icc 0 S_max, leviCivitaPushTime w s = τ s := by
    let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
    have hg_eq : sundmanTime g = fun s ↦ ∫ u in (0 : ℝ)..s, g u := funext (sundmanTime_def g)
    have hg_cont : ContinuousOn g (Icc 0 S_max) := continuousOn_const.mul (hw_cont.norm.pow 2)
    have hdiff_cont : ContinuousOn (fun s ↦ sundmanTime g s - τ s) (Icc 0 S_max) := by
      have hτg_cont : ContinuousOn (sundmanTime g) (Icc 0 S_max) := by
        rw [hg_eq]
        have hint_g : IntervalIntegrable g volume 0 S_max :=
          (hg_cont.mono (by rw [uIcc_of_le hS_pos.le])).intervalIntegrable
        have hp := intervalIntegral.continuousOn_primitive_interval' hint_g
          (by rw [uIcc_of_le hS_pos.le]; exact ⟨le_rfl, hS_pos.le⟩)
        rwa [uIcc_of_le hS_pos.le] at hp
      exact hτg_cont.sub hτ_cont
    have hdiff_d0 : ∀ u ∈ Ioo 0 S_max, HasDerivAt (fun x ↦ sundmanTime g x - τ x) 0 u := by
      intro u hu
      have hd1 : HasDerivAt (sundmanTime g) (g u) u := by
        rw [hg_eq]; exact intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono
            (by rw [uIcc_of_le hu.1.le]; exact Icc_subset_Icc_right hu.2.le)).intervalIntegrable)
          ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
          (hg_cont.continuousAt (Icc_mem_nhds hu.1 hu.2))
      have hd2 : HasDerivAt τ (g u) u := by dsimp [g]; rw [hw_norm_sq]; exact hτ_deriv' u hu
      exact (hd1.sub hd2).congr_deriv (sub_self _)
    have hdw_zero : ∀ u ∈ Icc 0 S_max, HasDerivWithinAt (fun x ↦ sundmanTime g x - τ x) 0
        (Icc 0 S_max) u := fun u hu ↦
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn hdiff_cont continuousOn_const hdiff_d0 hu
    intro s hs
    have hc := (convex_Icc 0 S_max).norm_image_sub_le_of_norm_hasDerivWithin_le hdw_zero (C := 0)
      (fun _ _ ↦ by simp) ⟨le_rfl, hS_pos.le⟩ hs
    rw [zero_mul, sundmanTime_zero, hτ0, sub_self, sub_zero] at hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)
  refine ⟨S_max, hS_pos, θ₀, hθ₀, w, w', ?_, fun s hs ↦ (hdw₀_Icc s hs).const_smul ε, ?_,
    fun s hs ↦ by rcases hε with rfl | rfl <;> simp [w, w', hW_neg, hen_Icc s hs],
    by simp [w, hw₀_0], by simp [w, hw₀_S],
    fun s hs ↦ by rcases hε with rfl | rfl <;> simp [w, hw₀_ne s hs],
    hv0_polar, by rw [hpush_eq_τ S_max ⟨hS_pos.le, le_rfl⟩, hτS], ?_⟩
  · exact fun s hs ↦ by rw [hw_sq_eq]; exact (hw₀_img s hs).imp (fun h0 ↦ by simp [w, h0]) id
  · intro s hs; refine ((hdw₀'_Icc s hs).const_smul ε).congr_deriv ?_
    rcases hε with rfl | rfl
    · simp [w, w']
    · dsimp only [w, w']
      rw [neg_one_smul, neg_one_smul, neg_one_smul, hF_neg, norm_neg, planarJ_neg, smul_neg,
        neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]
  · intro t ht
    let g : ℝ → ℝ := fun u ↦ 4 * ‖w u‖ ^ 2
    have hg_cont : ContinuousOn g (Icc 0 S_max) := continuousOn_const.mul (hw_cont.norm.pow 2)
    have hg_pos : ∀ u ∈ Ioo 0 S_max, 0 < g u := fun u hu ↦ by
      dsimp [g]; rw [hw_norm_sq]; positivity [norm_pos_iff.mpr (hw₀_ne u hu)]
    have hs_mem : S_of t ∈ Icc 0 S_max :=
      ⟨(by simpa [hS0] using hS_mono.monotoneOn ⟨le_rfl, hT.le⟩ ht ht.1),
       hS_mono.monotoneOn ht ⟨hT.le, le_rfl⟩ ht.2⟩
    have htg : sundmanTime g (S_of t) = t := by
      change leviCivitaPushTime w (S_of t) = t
      rw [hpush_eq_τ (S_of t) hs_mem, hτ_left t ht]
    have hinv_eq := sundmanInv_sundmanTime hS_pos hg_cont hg_pos hs_mem
    rw [htg] at hinv_eq
    rw [hinv_eq, hw_sq_eq]
    by_cases ht0 : t = 0
    · subst ht0; simp [hS0, hw₀_0, hz0]
    · by_cases htT : t = T_max
      · rw [htT]; change P₀ + leviCivitaSq (w₀ S_max) = P₀ + z T_max; simp [hw₀_S, hzT]
      · have ht_oo : t ∈ Ioo 0 T_max :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
        have hs_oo : S_of t ∈ Ioo 0 S_max :=
          ⟨(by simpa [hS0] using hS_mono ⟨le_rfl, hT.le⟩ ht ht_oo.1),
           hS_mono ht ⟨hT.le, le_rfl⟩ ht_oo.2⟩
        rw [hw₀_sq (S_of t) hs_oo, hτ_left t ht]

private lemma coriolis_virial_lower (z v : E₂) :
    -(16 * ‖z‖ ^ 2) ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2 - 4 * ⟪z, planarJ v⟫ := by
  have h0 : 0 ≤ (v 0 - 8 * z 1) ^ 2 + (v 1 + 8 * z 0) ^ 2 := by positivity
  rw [norm_sq_eq_coords, norm_sq_eq_coords, inner_coords, planarJ_zero_apply, planarJ_one_apply]
  linarith

end PrivateCore

/-! ### 2. Forward Pushforward and Symmetry Transport (Regularized to Synodic) -/

/-- **Deck invariance of `hillLeviCivitaPushOrbit`**: sign-flipping $w_2 = -w_1$ on $[0, S_{\max}]$
preserves `leviCivitaPushTime` and `hillLeviCivitaPushOrbit` on $[0, T_{\max}]$. -/
theorem hillLeviCivitaPushOrbit_deck_eqOn {S_max : ℝ} {w₁ w₂ : ℝ → E₂} (hS : 0 ≤ S_max)
    (hdeck : ∀ s ∈ Icc 0 S_max, w₂ s = -w₁ s) :
    leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max ∧
      EqOn (hillLeviCivitaPushOrbit S_max w₂) (hillLeviCivitaPushOrbit S_max w₁)
        (Icc 0 (leviCivitaPushTime w₁ S_max)) := by
  have hτ : ∀ s ∈ Icc 0 S_max,
      sundmanTime (fun u ↦ 4 * ‖w₂ u‖ ^ 2) s = sundmanTime (fun u ↦ 4 * ‖w₁ u‖ ^ 2) s := by
    intro s hs; rw [sundmanTime_def, sundmanTime_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs.1] at hu
    simp [hdeck u ⟨hu.1, hu.2.trans hs.2⟩]
  have hinv : ∀ t : ℝ,
      sundmanInv (fun u ↦ 4 * ‖w₂ u‖ ^ 2) S_max t =
        sundmanInv (fun u ↦ 4 * ‖w₁ u‖ ^ 2) S_max t := fun t ↦ by
    rw [sundmanInv_def, sundmanInv_def]; congr 1; ext s
    exact and_congr_right fun hs ↦ by rw [hτ s hs]
  refine ⟨hτ S_max ⟨hS, le_rfl⟩, fun t ht ↦ ?_⟩
  rw [hillLeviCivitaPushOrbit_def, hillLeviCivitaPushOrbit_def, hinv t]
  have hmem : sundmanInv (fun u ↦ 4 * ‖w₁ u‖ ^ 2) S_max t ∈ Icc 0 S_max := by
    rw [sundmanInv_def]
    have hS_in : S_max ∈ {s ∈ Icc 0 S_max | t ≤ sundmanTime (fun u ↦ 4 * ‖w₁ u‖ ^ 2) s} :=
      ⟨⟨hS, le_rfl⟩, ht.2⟩
    exact ⟨le_csInf ⟨S_max, hS_in⟩ fun _ hu ↦ hu.1.1,
      csInf_le ⟨0, fun _ hu ↦ hu.1.1⟩ hS_in⟩
  rw [hdeck _ hmem, leviCivitaSq_neg]

/-- **Deck invariance of `rtbpLeviCivitaPushOrbit`**: sign-flipping $w_2 = -w_1$ on $[0, S_{\max}]$
preserves `leviCivitaPushTime` and `rtbpLeviCivitaPushOrbit` on $[0, T_{\max}]$. -/
theorem rtbpLeviCivitaPushOrbit_deck_eqOn (μ : ℝ) {S_max : ℝ} {w₁ w₂ : ℝ → E₂} (hS : 0 ≤ S_max)
    (hdeck : ∀ s ∈ Icc 0 S_max, w₂ s = -w₁ s) :
    leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max ∧
      EqOn (rtbpLeviCivitaPushOrbit μ S_max w₂) (rtbpLeviCivitaPushOrbit μ S_max w₁)
        (Icc 0 (leviCivitaPushTime w₁ S_max)) := by
  obtain ⟨hT, heq⟩ := hillLeviCivitaPushOrbit_deck_eqOn hS hdeck
  exact ⟨hT, fun t ht ↦ by
    rw [rtbpLeviCivitaPushOrbit_eq_add_hill, rtbpLeviCivitaPushOrbit_eq_add_hill, heq ht]⟩

/-- **Reflection time-reversal pushforward for Hill**: either `planarReflX` or `planarReflY`
time-reversal in Levi-Civita coordinates pushes forward to `planarReflX` time-reversal on
`hillLeviCivitaPushOrbit`. -/
theorem hillLeviCivitaPushOrbit_refl_time_rev {S_max : ℝ} {w₁ w₂ : ℝ → E₂} (hS : 0 < S_max)
    (hw₁ : ContinuousOn w₁ (Icc 0 S_max)) (hne₁ : ∀ s ∈ Ioo 0 S_max, w₁ s ≠ 0)
    (hsym : (∀ s ∈ Icc 0 S_max, w₂ (S_max - s) = planarReflX (w₁ s)) ∨
      (∀ s ∈ Icc 0 S_max, w₂ (S_max - s) = planarReflY (w₁ s))) :
    leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max ∧
      ∀ t ∈ Icc 0 (leviCivitaPushTime w₁ S_max),
        hillLeviCivitaPushOrbit S_max w₂ (leviCivitaPushTime w₁ S_max - t) =
          planarReflX (hillLeviCivitaPushOrbit S_max w₁ t) := by
  have hnorm : ∀ s ∈ Icc 0 S_max, ‖w₂ (S_max - s)‖ = ‖w₁ s‖ := fun s hs ↦ by
    rcases hsym with h | h <;> simp [h s hs]
  obtain ⟨hT, hinv⟩ := pushTime_and_sundmanInv_time_rev hS hw₁ hne₁ hnorm
  have hg₁_cont : ContinuousOn (fun u ↦ 4 * ‖w₁ u‖ ^ 2) (Icc 0 S_max) :=
    continuousOn_const.mul (hw₁.norm.pow 2)
  have hg₁_pos : ∀ s ∈ Ioo 0 S_max, 0 < 4 * ‖w₁ s‖ ^ 2 :=
    fun s hs ↦ by positivity [norm_pos_iff.mpr (hne₁ s hs)]
  refine ⟨hT, fun t ht ↦ ?_⟩
  have hs_mem := (sundmanTime_sundmanInv hS hg₁_cont hg₁_pos ht).1
  rw [hillLeviCivitaPushOrbit_def, hillLeviCivitaPushOrbit_def, hinv t ht]
  rcases hsym with h | h <;>
    { rw [h _ hs_mem]; exact planarVec_ext (by simp) (by simp) }

/-- **Reflection time-reversal pushforward for RTBP**: either `planarReflX` or `planarReflY`
time-reversal in Levi-Civita coordinates pushes forward to synodic `planarReflX` time-reversal on
`rtbpLeviCivitaPushOrbit`. -/
theorem rtbpLeviCivitaPushOrbit_refl_time_rev (μ : ℝ) {S_max : ℝ} {w₁ w₂ : ℝ → E₂}
    (hS : 0 < S_max) (hw₁ : ContinuousOn w₁ (Icc 0 S_max)) (hne₁ : ∀ s ∈ Ioo 0 S_max, w₁ s ≠ 0)
    (hsym : (∀ s ∈ Icc 0 S_max, w₂ (S_max - s) = planarReflX (w₁ s)) ∨
      (∀ s ∈ Icc 0 S_max, w₂ (S_max - s) = planarReflY (w₁ s))) :
    leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max ∧
      ∀ t ∈ Icc 0 (leviCivitaPushTime w₁ S_max),
        rtbpLeviCivitaPushOrbit μ S_max w₂ (leviCivitaPushTime w₁ S_max - t) =
          planarReflX (rtbpLeviCivitaPushOrbit μ S_max w₁ t) := by
  obtain ⟨hT, heq⟩ := hillLeviCivitaPushOrbit_refl_time_rev hS hw₁ hne₁ hsym
  refine ⟨hT, fun t ht ↦ ?_⟩
  rw [rtbpLeviCivitaPushOrbit_eq_add_hill, rtbpLeviCivitaPushOrbit_eq_add_hill, heq t ht]
  exact planarVec_ext (by simp) (by simp)

/-- **Diagonal swap time-reversal pushforward for Hill**: either `planarSwap` or `-planarSwap`
time-reversal in Levi-Civita coordinates pushes forward to synodic vertical reflection
`planarReflY` time-reversal on `hillLeviCivitaPushOrbit`. -/
theorem hillLeviCivitaPushOrbit_swap_time_rev {S_max : ℝ} {w₁ w₂ : ℝ → E₂} (hS : 0 < S_max)
    (hw₁ : ContinuousOn w₁ (Icc 0 S_max)) (hne₁ : ∀ s ∈ Ioo 0 S_max, w₁ s ≠ 0)
    (hsym : (∀ s ∈ Icc 0 S_max, w₂ (S_max - s) = planarSwap (w₁ s)) ∨
      (∀ s ∈ Icc 0 S_max, w₂ (S_max - s) = -planarSwap (w₁ s))) :
    leviCivitaPushTime w₂ S_max = leviCivitaPushTime w₁ S_max ∧
      ∀ t ∈ Icc 0 (leviCivitaPushTime w₁ S_max),
        hillLeviCivitaPushOrbit S_max w₂ (leviCivitaPushTime w₁ S_max - t) =
          planarReflY (hillLeviCivitaPushOrbit S_max w₁ t) := by
  have hnorm : ∀ s ∈ Icc 0 S_max, ‖w₂ (S_max - s)‖ = ‖w₁ s‖ := fun s hs ↦ by
    rcases hsym with h | h <;> simp [h s hs]
  obtain ⟨hT, hinv⟩ := pushTime_and_sundmanInv_time_rev hS hw₁ hne₁ hnorm
  have hg₁_cont : ContinuousOn (fun u ↦ 4 * ‖w₁ u‖ ^ 2) (Icc 0 S_max) :=
    continuousOn_const.mul (hw₁.norm.pow 2)
  have hg₁_pos : ∀ s ∈ Ioo 0 S_max, 0 < 4 * ‖w₁ s‖ ^ 2 :=
    fun s hs ↦ by positivity [norm_pos_iff.mpr (hne₁ s hs)]
  refine ⟨hT, fun t ht ↦ ?_⟩
  have hs_mem := (sundmanTime_sundmanInv hS hg₁_cont hg₁_pos ht).1
  rw [hillLeviCivitaPushOrbit_def, hillLeviCivitaPushOrbit_def, hinv t ht]
  have hsq : leviCivitaSq (w₂ (S_max - sundmanInv (fun u ↦ 4 * ‖w₁ u‖ ^ 2) S_max t)) =
      leviCivitaSq (planarSwap (w₁ (sundmanInv (fun u ↦ 4 * ‖w₁ u‖ ^ 2) S_max t))) := by
    rcases hsym with h | h <;> simp [h _ hs_mem]
  rw [hsq]
  exact planarVec_ext (by simp)
    (by simp only [leviCivitaSq_one_apply, planarSwap_zero_apply, planarSwap_one_apply,
          planarReflY_one_apply]; ring)

/-- **Forward regularized-to-synodic collision-to-collision trajectory correspondence (RTBP)**:
pushing forward a regularized RTBP collision-to-collision solution on `[0, S_max]` yields a
continuous synodic collision-to-collision solution around `rtbpPrimary1 μ` on `[0, T_max]` at
Jacobi constant `C`, preserving the exact `Nat.card` of interior radial local maxima. -/
theorem IsRTBPLeviCivitaSolutionOn.pushOrbit_collision {μ C S_max : ℝ} {w : ℝ → E₂}
    (hsol : IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w) (hS : 0 < S_max)
    (hw0 : w 0 = 0) (hwS : w S_max = 0) (hne : ∀ s ∈ Ioo 0 S_max, w s ≠ 0) :
    0 < leviCivitaPushTime w S_max ∧
      ContinuousOn (rtbpLeviCivitaPushOrbit μ S_max w) (Icc 0 (leviCivitaPushTime w S_max)) ∧
      rtbpLeviCivitaPushOrbit μ S_max w 0 = rtbpPrimary1 μ ∧
      rtbpLeviCivitaPushOrbit μ S_max w (leviCivitaPushTime w S_max) = rtbpPrimary1 μ ∧
      (∀ t ∈ Ioo 0 (leviCivitaPushTime w S_max),
        rtbpLeviCivitaPushOrbit μ S_max w t ≠ rtbpPrimary1 μ ∧
          rtbpLeviCivitaPushOrbit μ S_max w t ≠ rtbpPrimary2 μ) ∧
      IsRTBPSolutionOn μ (Ioo 0 (leviCivitaPushTime w S_max))
        (rtbpLeviCivitaPushOrbit μ S_max w) ∧
      (∀ t ∈ Ioo 0 (leviCivitaPushTime w S_max),
        rtbpJacobi μ (rtbpLeviCivitaPushOrbit μ S_max w t)
          (deriv (rtbpLeviCivitaPushOrbit μ S_max w) t) = C) ∧
      (∀ s ∈ Icc 0 S_max,
        rtbpLeviCivitaPushOrbit μ S_max w (leviCivitaPushTime w s) =
          rtbpPrimary1 μ + leviCivitaSq (w s) ∧
        ‖rtbpLeviCivitaPushOrbit μ S_max w (leviCivitaPushTime w s) - rtbpPrimary1 μ‖ =
          ‖w s‖ ^ 2) ∧
      Nat.card {t : ℝ | t ∈ Ioo 0 (leviCivitaPushTime w S_max) ∧
          IsLocalMax (fun τ ↦ ‖rtbpLeviCivitaPushOrbit μ S_max w τ - rtbpPrimary1 μ‖) t} =
        Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} := by
  have hw_cont := hsol.continuousOn
  rw [isRTBPLeviCivitaSolutionOn_def] at hsol
  rcases hsol with ⟨hr2, w', hdw, hdw', hen⟩
  obtain ⟨hT, hqc, hq0, hqT, hq_ne1, ⟨q', hdq, hdq', hjac⟩, hparam, hcard⟩ :=
    leviCivita_pushforward_core (P₀ := rtbpPrimary1 μ) (V := rtbpPotential μ)
      (W := rtbpLeviCivitaEnergy μ C) (gradV := rtbpPotentialGrad μ)
      (F := rtbpLeviCivitaForce μ C) (C₀ := C) hS hw0 hwS hne hdw hdw' hen
      (fun s hs ↦ rtbpLeviCivitaEnergy_eq_mul_potential μ C (hne s hs))
      (fun s hs ↦ rtbpLeviCivitaForce_eq_potentialGrad μ C (hne s hs)
        (hr2 s (Ioo_subset_Icc_self hs)))
  have hg_cont : ContinuousOn (fun u ↦ 4 * ‖w u‖ ^ 2) (Icc 0 S_max) :=
    continuousOn_const.mul (hw_cont.norm.pow 2)
  have hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < 4 * ‖w s‖ ^ 2 :=
    fun s hs ↦ by positivity [norm_pos_iff.mpr (hne s hs)]
  have hq_ne : ∀ t ∈ Ioo 0 (leviCivitaPushTime w S_max),
      rtbpLeviCivitaPushOrbit μ S_max w t ≠ rtbpPrimary1 μ ∧
        rtbpLeviCivitaPushOrbit μ S_max w t ≠ rtbpPrimary2 μ := fun t ht ↦ by
    refine ⟨hq_ne1 t ht, fun h2 ↦ ?_⟩
    have hs_mem := (sundmanTime_sundmanInv hS hg_cont hg_pos (Ioo_subset_Icc_self ht)).1
    refine hr2 _ hs_mem ?_
    rw [rtbpLeviCivitaR2_eq_dist_primary2 μ, ← rtbpLeviCivitaPushOrbit_def, h2, sub_self, norm_zero]
  refine ⟨hT, hqc, hq0, hqT, hq_ne, ?_, fun t ht ↦ by
      rw [rtbpJacobi_def, show deriv (rtbpLeviCivitaPushOrbit μ S_max w) t = q' t
        from (hdq t ht).deriv]
      exact hjac t ht, hparam, hcard⟩
  rw [isRTBPSolutionOn_def]
  exact ⟨hq_ne, q', fun t ht ↦ (hdq t ht).hasDerivWithinAt, fun t ht ↦ (hdq' t ht).hasDerivWithinAt⟩

/-- **Forward regularized-to-synodic collision-to-collision trajectory correspondence (Hill)**:
pushing forward a regularized Hill collision-to-collision solution on `[0, S_max]` yields a
continuous synodic Hill collision-to-collision solution on `[0, T_max]` at Jacobi constant `K`,
preserving the exact `Nat.card` of interior radial local maxima. -/
theorem IsHillLeviCivitaSolutionOn.pushOrbit_collision {K S_max : ℝ} {w : ℝ → E₂}
    (hsol : IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w) (hS : 0 < S_max)
    (hw0 : w 0 = 0) (hwS : w S_max = 0) (hne : ∀ s ∈ Ioo 0 S_max, w s ≠ 0) :
    0 < leviCivitaPushTime w S_max ∧
      ContinuousOn (hillLeviCivitaPushOrbit S_max w) (Icc 0 (leviCivitaPushTime w S_max)) ∧
      hillLeviCivitaPushOrbit S_max w 0 = 0 ∧
      hillLeviCivitaPushOrbit S_max w (leviCivitaPushTime w S_max) = 0 ∧
      (∀ t ∈ Ioo 0 (leviCivitaPushTime w S_max), hillLeviCivitaPushOrbit S_max w t ≠ 0) ∧
      IsHillSolutionOn (Ioo 0 (leviCivitaPushTime w S_max)) (hillLeviCivitaPushOrbit S_max w) ∧
      (∀ t ∈ Ioo 0 (leviCivitaPushTime w S_max),
        hillJacobi (hillLeviCivitaPushOrbit S_max w t)
          (deriv (hillLeviCivitaPushOrbit S_max w) t) = K) ∧
      (∀ s ∈ Icc 0 S_max,
        hillLeviCivitaPushOrbit S_max w (leviCivitaPushTime w s) = leviCivitaSq (w s) ∧
        ‖hillLeviCivitaPushOrbit S_max w (leviCivitaPushTime w s)‖ = ‖w s‖ ^ 2) ∧
      Nat.card {t : ℝ | t ∈ Ioo 0 (leviCivitaPushTime w S_max) ∧
          IsLocalMax (fun τ ↦ ‖hillLeviCivitaPushOrbit S_max w τ‖) t} =
        Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} := by
  rw [isHillLeviCivitaSolutionOn_def] at hsol
  rcases hsol with ⟨w', hdw, hdw', hen⟩
  obtain ⟨hT, hqc, hq0, hqT, hq_ne, ⟨q', hdq, hdq', hjac⟩, hparam, hcard⟩ :=
    leviCivita_pushforward_core (P₀ := 0) (V := hillPotential)
      (W := hillLeviCivitaEnergy K) (gradV := hillPotentialGrad)
      (F := hillLeviCivitaForce K) (C₀ := K) hS hw0 hwS hne hdw hdw' hen
      (fun s hs ↦ by simpa [zero_add] using hillLeviCivitaEnergy_eq_mul_potential K (hne s hs))
      (fun s hs ↦ by simpa [zero_add] using hillLeviCivitaForce_eq_potentialGrad K (hne s hs))
  simp only [zero_add, sub_zero] at hqc hq0 hqT hq_ne hdq hdq' hjac hparam hcard
  refine ⟨hT, hqc, hq0, hqT, hq_ne, ?_, fun t ht ↦ by
      rw [hillJacobi_def, show deriv (hillLeviCivitaPushOrbit S_max w) t = q' t
        from (hdq t ht).deriv]
      exact hjac t ht, hparam, hcard⟩
  rw [isHillSolutionOn_def]
  exact ⟨hq_ne, q', fun t ht ↦ (hdq t ht).hasDerivWithinAt, fun t ht ↦ (hdq' t ht).hasDerivWithinAt⟩

/-! ### 3. Reverse Lift of Synodic Collision-to-Collision Trajectories -/

/-- **Reverse synodic-to-regularized collision-to-collision lift (RTBP)**: for $\mu < 1$, any
continuous synodic collision-to-collision trajectory $q$ on `[0, T_max]` around `rtbpPrimary1 μ`
solving `IsRTBPSolutionOn μ (Ioo 0 T_max) q` at Jacobi constant `C` lifts to a regularized
collision-to-collision solution $(w, w')$ on `[0, S_max]` ($S_{\max} > 0$) with initial launch
angle $\theta_0 \in [0, \pi)$ whose pushforward recovers $q$. -/
theorem exists_isRTBPLeviCivitaSolutionOn_of_collision {μ C T_max : ℝ} {q : ℝ → E₂}
    (hμ : μ < 1) (hT : 0 < T_max) (hq_cont : ContinuousOn q (Icc 0 T_max))
    (hq0 : q 0 = rtbpPrimary1 μ) (hqT : q T_max = rtbpPrimary1 μ)
    (hsol : IsRTBPSolutionOn μ (Ioo 0 T_max) q)
    (hjac : ∀ t ∈ Ioo 0 T_max, rtbpJacobi μ (q t) (deriv q t) = C) :
    ∃ S_max > 0, ∃ θ₀ ∈ Ico 0 Real.pi, ∃ w w' : ℝ → E₂,
      (∀ s ∈ Icc 0 S_max, rtbpLeviCivitaR2 (w s) ≠ 0) ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w'
        (rtbpLeviCivitaForce μ C (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, ‖w' s‖ ^ 2 = 8 * rtbpLeviCivitaEnergy μ C (w s)) ∧
      IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w ∧
      w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
      w' 0 = planarVec (2 * √(2 * (1 - μ)) * Real.cos θ₀) (2 * √(2 * (1 - μ)) * Real.sin θ₀) ∧
      leviCivitaPushTime w S_max = T_max ∧
      (∀ t ∈ Icc 0 T_max, rtbpLeviCivitaPushOrbit μ S_max w t = q t) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} =
        Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ - rtbpPrimary1 μ‖) t} := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ
  rw [isRTBPSolutionOn_def] at hsol
  rcases hsol with ⟨hq_ne, q', hdq_w, hdv_w⟩
  let z : ℝ → E₂ := fun t ↦ q t - rtbpPrimary1 μ
  let z'' : ℝ → E₂ := fun t ↦ rtbpPotentialGrad μ (q t) - (2 : ℝ) • planarJ (q' t)
  have hz_eq : ∀ t, rtbpPrimary1 μ + z t = q t := fun t ↦ add_sub_cancel _ _
  have hz_cont : ContinuousOn z (Icc 0 T_max) := hq_cont.sub continuousOn_const
  have hz0 : z 0 = 0 := sub_eq_zero.mpr hq0
  have hzT : z T_max = 0 := sub_eq_zero.mpr hqT
  have hz_ne : ∀ t ∈ Ioo 0 T_max, z t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr (hq_ne t ht).1
  have hdq : ∀ t ∈ Ioo 0 T_max, HasDerivAt q (q' t) t :=
    fun t ht ↦ (hdq_w t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hz : ∀ t ∈ Ioo 0 T_max, HasDerivAt z (q' t) t :=
    fun t ht ↦ (hdq t ht).sub_const (rtbpPrimary1 μ)
  have hz' : ∀ t ∈ Ioo 0 T_max, HasDerivAt q' (z'' t) t :=
    fun t ht ↦ (hdv_w t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hjac' : ∀ t ∈ Ioo 0 T_max, 2 * rtbpPotential μ (rtbpPrimary1 μ + z t) - ‖q' t‖ ^ 2 = C :=
    fun t ht ↦ by rw [hz_eq, ← rtbpJacobi_def, ← (hdq t ht).deriv]; exact hjac t ht
  have hz''_cont : ContinuousOn z'' (Ioo 0 T_max) := by
    have hqc_oo := hq_cont.mono Ioo_subset_Icc_self
    have hq'c_oo : ContinuousOn q' (Ioo 0 T_max) :=
      fun t ht ↦ (hz' t ht).continuousAt.continuousWithinAt
    have hq0c : ContinuousOn (fun t ↦ q t 0) (Ioo 0 T_max) :=
      (continuous_coord 0).comp_continuousOn hqc_oo
    have hq1c : ContinuousOn (fun t ↦ q t 1) (Ioo 0 T_max) :=
      (continuous_coord 1).comp_continuousOn hqc_oo
    have hr1_ne : ∀ t ∈ Ioo 0 T_max, ‖q t - rtbpPrimary1 μ‖ ^ 3 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq_ne t ht).1))
    have hr2_ne : ∀ t ∈ Ioo 0 T_max, ‖q t - rtbpPrimary2 μ‖ ^ 3 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq_ne t ht).2))
    have hgrad_c : ContinuousOn (fun t ↦ rtbpPotentialGrad μ (q t)) (Ioo 0 T_max) :=
      continuousOn_of_coords
        (by simp only [rtbpPotentialGrad_zero_apply]; fun_prop (disch := assumption))
        (by simp only [rtbpPotentialGrad_one_apply]; fun_prop (disch := assumption))
    exact hgrad_c.sub ((continuous_planarJ.comp_continuousOn hq'c_oo).const_smul (2 : ℝ))
  let B := 30 * (1 + |μ| + |C|)
  let η := min (1 / 2 : ℝ) ((1 - μ) / (2 * (B + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos h1m (by dsimp [B]; positivity))
  have hint : IntervalIntegrable (fun t ↦ (4 * ‖z t‖)⁻¹) volume 0 T_max :=
    two_sided_virial_integrable hT h1m hη_pos hz_cont hz0 hzT hz_ne hz hz' fun t ht hlt ↦ by
      have hzn_pos : 0 < ‖z t‖ := norm_pos_iff.mpr (hz_ne t ht)
      have hzn_lt_half : ‖z t‖ < 1 / 2 := hlt.trans_le (min_le_left _ _)
      have hzn_B : ‖z t‖ < (1 - μ) / (2 * (B + 1)) := hlt.trans_le (min_le_right _ _)
      have hpole_B : B ≤ (1 / 2) * ((1 - μ) / ‖z t‖) := by
        have hm := (lt_div_iff₀ (by dsimp [B]; positivity)).mp hzn_B
        have h1 : B * (2 * ‖z t‖) ≤ 1 - μ := by nlinarith only [hm, hzn_pos]
        calc B = (B * (2 * ‖z t‖)) / (2 * ‖z t‖) := by field_simp [hzn_pos.ne']
          _ ≤ (1 - μ) / (2 * ‖z t‖) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = (1 / 2) * ((1 - μ) / ‖z t‖) := by ring
      let R2 := ‖q t - rtbpPrimary2 μ‖
      have hq_sub2 : q t - rtbpPrimary2 μ = planarVec 1 0 + z t :=
        planarVec_ext
          (by simp only [z, PiLp.sub_apply, PiLp.add_apply, rtbpPrimary1_zero_apply,
                rtbpPrimary2_zero_apply, planarVec_zero_apply]; ring)
          (by simp [z])
      have hR2_ge : 1 / 2 < R2 := by
        have htri : ‖planarVec 1 0‖ ≤ ‖planarVec 1 0 + z t‖ + ‖-z t‖ := by
          simpa using norm_add_le (planarVec 1 0 + z t) (-z t)
        rw [norm_planarVec, norm_neg, ← hq_sub2] at htri
        have h1 : √((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
        linarith only [htri, h1, hzn_lt_half]
      have hR2_le : R2 < 3 / 2 := by
        calc R2 = ‖planarVec 1 0 + z t‖ := congr_arg norm hq_sub2
          _ ≤ ‖planarVec 1 0‖ + ‖z t‖ := norm_add_le _ _
          _ < 3 / 2 := by rw [norm_planarVec]; norm_num; linarith only [hzn_lt_half]
      have habs_z0 : |z t 0| ≤ ‖z t‖ := by
        have hs : |z t 0| ^ 2 ≤ ‖z t‖ ^ 2 := by
          rw [sq_abs, norm_sq_eq_coords]; linarith only [sq_nonneg (z t 1)]
        nlinarith only [hs, abs_nonneg (z t 0), hzn_pos]
      have hcor := coriolis_virial_lower (z t) (q' t)
      have hj := hjac' t ht; rw [hz_eq] at hj
      have hpot := rtbpPotential_eq_barycentric μ (q t)
      have hinner_grad : ⟪z t, rtbpPotentialGrad μ (q t)⟫ =
          ‖z t‖ ^ 2 + μ * z t 0 - (1 - μ) / ‖z t‖ - μ * (‖z t‖ ^ 2 + z t 0) / R2 ^ 3 := by
        rw [inner_coords, rtbpPotentialGrad_zero_apply, rtbpPotentialGrad_one_apply]
        have hq0_eq : q t 0 = μ + z t 0 := by simp [z]
        have hq1_eq : q t 1 = z t 1 := by simp [z]
        rw [show ‖q t - rtbpPrimary1 μ‖ = ‖z t‖ from rfl,
          show ‖q t - rtbpPrimary2 μ‖ = R2 from rfl, hq0_eq, hq1_eq]
        calc z t 0 * (μ + z t 0 - (1 - μ) * (μ + z t 0 - μ) / ‖z t‖ ^ 3 -
                μ * (μ + z t 0 - μ + 1) / R2 ^ 3) +
              z t 1 * (z t 1 - (1 - μ) * z t 1 / ‖z t‖ ^ 3 - μ * z t 1 / R2 ^ 3)
            = (z t 0 ^ 2 + z t 1 ^ 2) + μ * z t 0 -
                (1 - μ) * (z t 0 ^ 2 + z t 1 ^ 2) / ‖z t‖ ^ 3 -
                μ * ((z t 0 ^ 2 + z t 1 ^ 2) + z t 0) / R2 ^ 3 := by ring
          _ = ‖z t‖ ^ 2 + μ * z t 0 - (1 - μ) * ‖z t‖ ^ 2 / ‖z t‖ ^ 3 -
                μ * (‖z t‖ ^ 2 + z t 0) / R2 ^ 3 := by rw [← norm_sq_eq_coords]
          _ = ‖z t‖ ^ 2 + μ * z t 0 - (1 - μ) / ‖z t‖ -
                μ * (‖z t‖ ^ 2 + z t 0) / R2 ^ 3 := by
              rw [show (1 - μ) * ‖z t‖ ^ 2 / ‖z t‖ ^ 3 = (1 - μ) / ‖z t‖ by
                field_simp [hzn_pos.ne']]
      have hd2_expand : 2 * ‖q' t‖ ^ 2 + 2 * ⟪z t, z'' t⟫ =
          (7 / 4) * (2 * rtbpPotential μ (q t) - C) + 2 * ⟪z t, rtbpPotentialGrad μ (q t)⟫ +
            ((1 / 4) * ‖q' t‖ ^ 2 - 4 * ⟪z t, planarJ (q' t)⟫) := by
        dsimp [z'']; rw [inner_sub_right, real_inner_smul_right, ← hj]; ring
      have hb_r2sq : |(7 / 4) * ((1 - μ) * ‖z t‖ ^ 2 + μ * R2 ^ 2)| ≤ 6 * (1 + |μ|) := by
        have h1 : |1 - μ| ≤ 1 + |μ| := by
          rw [sub_eq_add_neg]; exact (abs_add_le 1 (-μ)).trans (by rw [abs_one, abs_neg])
        calc |(7 / 4) * ((1 - μ) * ‖z t‖ ^ 2 + μ * R2 ^ 2)|
            ≤ (7 / 4) * (|1 - μ| * ‖z t‖ ^ 2 + |μ| * R2 ^ 2) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
              gcongr; exact (abs_add_le _ _).trans (by simp [abs_mul])
          _ ≤ (7 / 4) * ((1 + |μ|) * (1 / 4) + |μ| * (9 / 4)) := by
              gcongr; · nlinarith only [hzn_pos, hzn_lt_half]
              · nlinarith only [hR2_ge, hR2_le]
          _ ≤ 6 * (1 + |μ|) := by linarith only [abs_nonneg μ]
      have hR2_pos : 0 < R2 := by linarith only [hR2_ge]
      have hb_invR2 : |(7 / 2) * (μ / R2)| ≤ 7 * |μ| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2), abs_div,
          abs_of_pos hR2_pos, ← mul_div_assoc, div_le_iff₀ hR2_pos]
        calc (7 / 2) * |μ| = 7 * |μ| * (1 / 2) := by ring
          _ ≤ 7 * |μ| * R2 := by gcongr
      have hb_R23 : |2 * (μ * (‖z t‖ ^ 2 + z t 0) / R2 ^ 3)| ≤ 12 * |μ| := by
        have hnum : |‖z t‖ ^ 2 + z t 0| ≤ 3 / 4 :=
          (abs_add_le _ _).trans
            (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [hzn_pos, hzn_lt_half, habs_z0])
        have hR23 : (1 / 8 : ℝ) ≤ R2 ^ 3 := by
          rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num]; gcongr
        rw [abs_mul, abs_of_pos zero_lt_two, abs_div, abs_mul,
          abs_of_pos (pow_pos hR2_pos 3), ← mul_div_assoc, ← mul_assoc,
          div_le_iff₀ (pow_pos hR2_pos 3)]
        calc 2 * |μ| * |‖z t‖ ^ 2 + z t 0| ≤ 2 * |μ| * (3 / 4) := by gcongr
          _ ≤ 12 * |μ| * (1 / 8) := by linarith only [abs_nonneg μ]
          _ ≤ 12 * |μ| * R2 ^ 3 := by gcongr
      have hb_lin : |2 * (‖z t‖ ^ 2 + μ * z t 0)| ≤ 2 * (1 + |μ|) := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have h1 : |‖z t‖ ^ 2 + μ * z t 0| ≤ ‖z t‖ ^ 2 + |μ| * |z t 0| :=
          (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_mul])
        nlinarith only [h1, hzn_pos, hzn_lt_half, habs_z0, abs_nonneg μ]
      have hb_C : |(7 / 4) * C| ≤ 2 * |C| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]; linarith only [abs_nonneg C]
      rw [hd2_expand, hpot, hinner_grad]
      have h1 := neg_abs_le ((7 / 4) * ((1 - μ) * ‖z t‖ ^ 2 + μ * R2 ^ 2))
      have h2 := neg_abs_le ((7 / 2) * (μ / R2))
      have h3 := neg_abs_le (-(2 * (μ * (‖z t‖ ^ 2 + z t 0) / R2 ^ 3)))
      have h4 := neg_abs_le (2 * (‖z t‖ ^ 2 + μ * z t 0))
      have h5 := neg_abs_le (-((7 / 4) * C))
      rw [abs_neg] at h3 h5
      have hz16 : 16 * ‖z t‖ ^ 2 ≤ 4 := by nlinarith only [hzn_pos, hzn_lt_half]
      dsimp [B] at hpole_B
      have hr1_eq : ‖q t - rtbpPrimary1 μ‖ = ‖z t‖ := rfl
      have hr2_eq : ‖q t - rtbpPrimary2 μ‖ = R2 := rfl
      rw [hr1_eq, hr2_eq]
      linarith only [hcor, hb_r2sq, hb_invR2, hb_R23, hb_lin, hb_C, h1, h2, h3, h4, h5, hz16,
        hpole_B, abs_nonneg μ, abs_nonneg C]
  let R₀ := 2 * √(2 * (1 - μ))
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hr2_ne_of_img : ∀ y : E₂, y = 0 ∨ leviCivitaSq y ∈ z '' Ioo 0 T_max →
      rtbpLeviCivitaR2 y ≠ 0 := by
    rintro y (rfl | ⟨t, ht, hyt⟩)
    · simp
    · rw [rtbpLeviCivitaR2_eq_dist_primary2 μ, ← hyt, hz_eq]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq_ne t ht).2)
  have hcont_r2sq : Continuous rtbpLeviCivitaR2Sq := by
    have h0 := continuous_coord 0; have h1 := continuous_coord 1
    have heq : rtbpLeviCivitaR2Sq = fun y ↦ (1 + y 0 ^ 2 - y 1 ^ 2) ^ 2 + 4 * y 0 ^ 2 * y 1 ^ 2 :=
      funext rtbpLeviCivitaR2Sq_def
    rw [heq]; fun_prop
  have hcont_r2 : Continuous rtbpLeviCivitaR2 := by
    have heq : rtbpLeviCivitaR2 = fun y ↦ √(rtbpLeviCivitaR2Sq y) := funext rtbpLeviCivitaR2_def
    rw [heq]; exact Real.continuous_sqrt.comp hcont_r2sq
  obtain ⟨S_max, hS_pos, θ₀, hθ₀, w, w', hw_img, hdw, hdw', hen, hw0, hwS, hne, hw'0, hT_eq,
      hq_rec⟩ :=
    leviCivita_lift_core (P₀ := rtbpPrimary1 μ) (V := rtbpPotential μ)
      (W := rtbpLeviCivitaEnergy μ C) (gradV := rtbpPotentialGrad μ)
      (F := rtbpLeviCivitaForce μ C) (C₀ := C) (R₀ := R₀) hT hR₀ hz_cont hz0 hzT hz_ne hz hz'
      (fun t _ ↦ by simp [z'', hz_eq]) hz''_cont hjac' hint
      (by dsimp [R₀]; rw [rtbpLeviCivitaEnergy_zero, mul_pow, Real.sq_sqrt (by positivity)]; ring)
      (rtbpLeviCivitaEnergy_neg μ C) (rtbpLeviCivitaForce_neg μ C)
      (fun y hy ↦ rtbpLeviCivitaEnergy_eq_mul_potential μ C hy)
      (fun y hy himg ↦ rtbpLeviCivitaForce_eq_potentialGrad μ C hy (hr2_ne_of_img y (Or.inr himg)))
      (fun y hy ↦ hasFDerivAt_four_mul_rtbpLeviCivitaEnergy μ C (hr2_ne_of_img y hy))
      (fun {S u} hu_cont hu_img ↦ by
        have hr2_u : ∀ s ∈ S, rtbpLeviCivitaR2 (u s) ≠ 0 :=
          fun s hs ↦ hr2_ne_of_img _ (hu_img s hs)
        have hr2_u3 : ∀ s ∈ S, rtbpLeviCivitaR2 (u s) ^ 3 ≠ 0 :=
          fun s hs ↦ pow_ne_zero 3 (hr2_u s hs)
        have hr2_c := hcont_r2.comp_continuousOn hu_cont
        have hr2sq_c := hcont_r2sq.comp_continuousOn hu_cont
        have hu0 := (continuous_coord 0).comp_continuousOn hu_cont
        have hu1 := (continuous_coord 1).comp_continuousOn hu_cont
        refine ⟨continuousOn_of_coords ?_ ?_, ?_⟩
        · simp only [rtbpLeviCivitaForce_def, planarVec_zero_apply]; fun_prop (disch := assumption)
        · simp only [rtbpLeviCivitaForce_def, planarVec_one_apply]; fun_prop (disch := assumption)
        · simp only [rtbpLeviCivitaEnergy_def]; fun_prop (disch := assumption))
  have hr2_w : ∀ s ∈ Icc 0 S_max, rtbpLeviCivitaR2 (w s) ≠ 0 :=
    fun s hs ↦ hr2_ne_of_img (w s) (hw_img s hs)
  have hsol_w : IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w := by
    rw [isRTBPLeviCivitaSolutionOn_def]; exact ⟨hr2_w, w', hdw, hdw', hen⟩
  have hq_push : ∀ t ∈ Icc 0 T_max, rtbpLeviCivitaPushOrbit μ S_max w t = q t := fun t ht ↦ by
    simpa [rtbpLeviCivitaPushOrbit_def, hz_eq] using hq_rec t ht
  have hcard : Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} =
      Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ - rtbpPrimary1 μ‖) t} := by
    rw [← (hsol_w.pushOrbit_collision hS_pos hw0 hwS hne).2.2.2.2.2.2.2.2, hT_eq]
    refine congr_arg (fun s : Set ℝ ↦ Nat.card s) ?_
    ext t; simp only [mem_ofPred, and_congr_right_iff]; intro ht
    refine Filter.EventuallyEq.isLocalMax_iff ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [hq_push τ (Ioo_subset_Icc_self hτ)]
  exact ⟨S_max, hS_pos, θ₀, hθ₀, w, w', hr2_w, hdw, hdw', hen, hsol_w, hw0, hwS, hne, hw'0,
    hT_eq, hq_push, hcard⟩

/-- **Reverse synodic-to-regularized collision-to-collision lift (Hill)**: any continuous synodic
Hill collision-to-collision trajectory $q$ on `[0, T_max]` solving
`IsHillSolutionOn (Ioo 0 T_max) q` at Jacobi constant `K` lifts to a regularized Hill
collision-to-collision solution $(w, w')$ on `[0, S_max]` ($S_{\max} > 0$) with initial launch
angle $\theta_0 \in [0, \pi)$ whose pushforward recovers $q$. -/
theorem exists_isHillLeviCivitaSolutionOn_of_collision {K T_max : ℝ} {q : ℝ → E₂}
    (hT : 0 < T_max) (hq_cont : ContinuousOn q (Icc 0 T_max)) (hq0 : q 0 = 0)
    (hqT : q T_max = 0) (hsol : IsHillSolutionOn (Ioo 0 T_max) q)
    (hjac : ∀ t ∈ Ioo 0 T_max, hillJacobi (q t) (deriv q t) = K) :
    ∃ S_max > 0, ∃ θ₀ ∈ Ico 0 Real.pi, ∃ w w' : ℝ → E₂,
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w'
        (hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, ‖w' s‖ ^ 2 = 8 * hillLeviCivitaEnergy K (w s)) ∧
      IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w ∧
      w 0 = 0 ∧ w S_max = 0 ∧ (∀ s ∈ Ioo 0 S_max, w s ≠ 0) ∧
      w' 0 = planarVec (2 * √2 * Real.cos θ₀) (2 * √2 * Real.sin θ₀) ∧
      leviCivitaPushTime w S_max = T_max ∧
      (∀ t ∈ Icc 0 T_max, hillLeviCivitaPushOrbit S_max w t = q t) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} =
        Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ‖) t} := by
  rw [isHillSolutionOn_def] at hsol
  rcases hsol with ⟨hq_ne, q', hdq_w, hdv_w⟩
  let q'' : ℝ → E₂ := fun t ↦ hillPotentialGrad (q t) - (2 : ℝ) • planarJ (q' t)
  have hdq : ∀ t ∈ Ioo 0 T_max, HasDerivAt q (q' t) t :=
    fun t ht ↦ (hdq_w t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hdq' : ∀ t ∈ Ioo 0 T_max, HasDerivAt q' (q'' t) t :=
    fun t ht ↦ (hdv_w t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hjac' : ∀ t ∈ Ioo 0 T_max, 2 * hillPotential (0 + q t) - ‖q' t‖ ^ 2 = K :=
    fun t ht ↦ by rw [zero_add, ← hillJacobi_def, ← (hdq t ht).deriv]; exact hjac t ht
  have hq''_cont : ContinuousOn q'' (Ioo 0 T_max) := by
    have hqc_oo := hq_cont.mono Ioo_subset_Icc_self
    have hq'c_oo : ContinuousOn q' (Ioo 0 T_max) :=
      fun t ht ↦ (hdq' t ht).continuousAt.continuousWithinAt
    have hq0c := (continuous_coord 0).comp_continuousOn hqc_oo
    have hq1c := (continuous_coord 1).comp_continuousOn hqc_oo
    have hr_ne : ∀ t ∈ Ioo 0 T_max, ‖q t‖ ^ 3 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hq_ne t ht))
    have hgrad_c : ContinuousOn (fun t ↦ hillPotentialGrad (q t)) (Ioo 0 T_max) :=
      continuousOn_of_coords
        (by simp only [hillPotentialGrad_zero_apply]; fun_prop (disch := assumption))
        (by simp only [hillPotentialGrad_one_apply]; fun_prop (disch := assumption))
    exact hgrad_c.sub ((continuous_planarJ.comp_continuousOn hq'c_oo).const_smul (2 : ℝ))
  let η := min (1 : ℝ) ((1 / 2) / (2 * |K| + 17))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (by norm_num) (by positivity))
  have hint : IntervalIntegrable (fun t ↦ (4 * ‖q t‖)⁻¹) volume 0 T_max :=
    two_sided_virial_integrable hT zero_lt_one hη_pos hq_cont hq0 hqT hq_ne hdq hdq'
      fun t ht hlt ↦ by
        have hqn_pos : 0 < ‖q t‖ := norm_pos_iff.mpr (hq_ne t ht)
        have hqn_le1 : ‖q t‖ ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
        have hqn_B : ‖q t‖ < (1 / 2) / (2 * |K| + 17) := hlt.trans_le (min_le_right _ _)
        have hpole : 2 * |K| + 16 ≤ (1 / 2) * (1 / ‖q t‖) := by
          have hm := (lt_div_iff₀ (by positivity)).mp hqn_B
          have h1 : (2 * |K| + 16) * (2 * ‖q t‖) ≤ 1 := by nlinarith only [hm, hqn_pos]
          calc 2 * |K| + 16 = ((2 * |K| + 16) * (2 * ‖q t‖)) / (2 * ‖q t‖) := by
                field_simp [hqn_pos.ne']
            _ ≤ 1 / (2 * ‖q t‖) := div_le_div_of_nonneg_right h1 (by positivity)
            _ = (1 / 2) * (1 / ‖q t‖) := by ring
        have hcor := coriolis_virial_lower (q t) (q' t)
        have hj := hjac' t ht; rw [zero_add, hillPotential_def] at hj
        have hinner_grad : ⟪q t, hillPotentialGrad (q t)⟫ = 3 * q t 0 ^ 2 - 1 / ‖q t‖ := by
          rw [inner_coords, hillPotentialGrad_zero_apply, hillPotentialGrad_one_apply]
          calc q t 0 * (3 * q t 0 - q t 0 / ‖q t‖ ^ 3) + q t 1 * (-q t 1 / ‖q t‖ ^ 3)
              = 3 * q t 0 ^ 2 - (q t 0 ^ 2 + q t 1 ^ 2) / ‖q t‖ ^ 3 := by ring
            _ = 3 * q t 0 ^ 2 - ‖q t‖ ^ 2 / ‖q t‖ ^ 3 := by rw [← norm_sq_eq_coords]
            _ = 3 * q t 0 ^ 2 - 1 / ‖q t‖ := by
                rw [show ‖q t‖ ^ 2 / ‖q t‖ ^ 3 = 1 / ‖q t‖ by field_simp [hqn_pos.ne']]
        have hd2_expand : 2 * ‖q' t‖ ^ 2 + 2 * ⟪q t, q'' t⟫ =
            (7 / 4) * (2 * ((3 / 2) * q t 0 ^ 2 + 1 / ‖q t‖) - K) +
              2 * ⟪q t, hillPotentialGrad (q t)⟫ +
              ((1 / 4) * ‖q' t‖ ^ 2 - 4 * ⟪q t, planarJ (q' t)⟫) := by
          dsimp [q'']; rw [inner_sub_right, real_inner_smul_right, ← hj, one_div]; ring
        rw [hd2_expand, hinner_grad]
        have hK_le : -(2 * |K|) ≤ -((7 / 4) * K) := by
          linarith only [le_abs_self K, abs_nonneg K]
        have hq16 : 16 * ‖q t‖ ^ 2 ≤ 16 := by nlinarith only [hqn_pos, hqn_le1]
        have hsq0 : 0 ≤ q t 0 ^ 2 := sq_nonneg _
        linarith only [hpole, hcor, hK_le, hq16, hsq0]
  have hF_cont_glob : Continuous (hillLeviCivitaForce K) := by
    have h0 := continuous_coord 0; have h1 := continuous_coord 1
    exact continuous_of_coords
      (by simp only [hillLeviCivitaForce_def, planarVec_zero_apply]; fun_prop)
      (by simp only [hillLeviCivitaForce_def, planarVec_one_apply]; fun_prop)
  have hW_cont_glob : Continuous (hillLeviCivitaEnergy K) := by
    have h0 := continuous_coord 0; have h1 := continuous_coord 1
    have heq : hillLeviCivitaEnergy K =
        fun y ↦ (3 / 2) * ‖y‖ ^ 2 * (y 0 ^ 2 - y 1 ^ 2) ^ 2 + 1 - (K / 2) * ‖y‖ ^ 2 :=
      funext (hillLeviCivitaEnergy_def K)
    rw [heq]; fun_prop
  obtain ⟨S_max, hS_pos, θ₀, hθ₀, w, w', _, hdw, hdw', hen, hw0, hwS, hne, hw'0, hT_eq, hq_rec⟩ :=
    leviCivita_lift_core (P₀ := 0) (V := hillPotential) (W := hillLeviCivitaEnergy K)
      (gradV := hillPotentialGrad) (F := hillLeviCivitaForce K) (C₀ := K) (R₀ := 2 * √2)
      hT (by positivity) hq_cont hq0 hqT hq_ne hdq hdq'
      (fun _ _ ↦ by simp [q'']) hq''_cont hjac' hint
      (by rw [hillLeviCivitaEnergy_zero, mul_pow, Real.sq_sqrt zero_le_two]; ring)
      (hillLeviCivitaEnergy_neg K) (hillLeviCivitaForce_neg K)
      (fun y hy ↦ by simpa [zero_add] using hillLeviCivitaEnergy_eq_mul_potential K hy)
      (fun y hy _ ↦ by simpa [zero_add] using hillLeviCivitaForce_eq_potentialGrad K hy)
      (fun y _ ↦ hasFDerivAt_four_mul_hillLeviCivitaEnergy K y)
      (fun hu_cont _ ↦ ⟨hF_cont_glob.comp_continuousOn hu_cont,
        hW_cont_glob.comp_continuousOn hu_cont⟩)
  have hsol_w : IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w := by
    rw [isHillLeviCivitaSolutionOn_def]; exact ⟨w', hdw, hdw', hen⟩
  have hq_push : ∀ t ∈ Icc 0 T_max, hillLeviCivitaPushOrbit S_max w t = q t := fun t ht ↦ by
    simpa [hillLeviCivitaPushOrbit_def] using hq_rec t ht
  have hcard : Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} =
      Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ‖) t} := by
    rw [← (hsol_w.pushOrbit_collision hS_pos hw0 hwS hne).2.2.2.2.2.2.2.2, hT_eq]
    refine congr_arg (fun s : Set ℝ ↦ Nat.card s) ?_
    ext t; simp only [mem_ofPred, and_congr_right_iff]; intro ht
    refine Filter.EventuallyEq.isLocalMax_iff ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [hq_push τ (Ioo_subset_Icc_self hτ)]
  exact ⟨S_max, hS_pos, θ₀, hθ₀, w, w', hdw, hdw', hen, hsol_w, hw0, hwS, hne, hw'0, hT_eq,
    hq_push, hcard⟩

/-! ### 4. Intended-Domain Positive and Sharpness Benchmarks -/

section Benchmarks

/-- **Positive synodic collision-to-collision pushforward benchmark**: pushing forward the global
regularized $\mu = 0, C = 4$ harmonic collision orbit from
`exists_isRTBPLeviCivitaSolutionOn_zero_harmonic` on `[0, π / 4]` yields a genuine synodic Kepler
collision-to-collision trajectory on `[0, T_max]` ($T_{\max} > 0$) with **exact** radial
local-maxima count `Nat.card = 1`. -/
theorem exists_rtbpSynodicCollision_zero_harmonic :
    ∃ T_max > 0, ∃ q : ℝ → E₂,
      ContinuousOn q (Icc 0 T_max) ∧ q 0 = rtbpPrimary1 0 ∧ q T_max = rtbpPrimary1 0 ∧
      IsRTBPSolutionOn 0 (Ioo 0 T_max) q ∧
      (∀ t ∈ Ioo 0 T_max, rtbpJacobi 0 (q t) (deriv q t) = 4) ∧
      Nat.card {t : ℝ | t ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ ‖q τ - rtbpPrimary1 0‖) t} = 1 := by
  obtain ⟨w, hsol_univ, hw0, hwS, hne⟩ := exists_isRTBPLeviCivitaSolutionOn_zero_harmonic
  have hS : (0 : ℝ) < Real.pi / 4 := by positivity [Real.pi_pos]
  rw [isRTBPLeviCivitaSolutionOn_def] at hsol_univ
  rcases hsol_univ with ⟨hr2_u, w', hdw_u, hdw'_u, hen_u⟩
  have hsol : IsRTBPLeviCivitaSolutionOn 0 4 (Icc 0 (Real.pi / 4)) w := by
    rw [isRTBPLeviCivitaSolutionOn_def]
    exact ⟨fun s _ ↦ hr2_u s (mem_univ s), w',
      fun s _ ↦ (hdw_u s (mem_univ s)).mono (subset_univ _),
      fun s _ ↦ (hdw'_u s (mem_univ s)).mono (subset_univ _),
      fun s _ ↦ hen_u s (mem_univ s)⟩
  have hw_d : ∀ s, HasDerivAt w (w' s) s := fun s ↦ hasDerivWithinAt_univ.mp (hdw_u s (mem_univ s))
  have hw'_d : ∀ s,
      HasDerivAt w' (rtbpLeviCivitaForce 0 4 (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s)) s :=
    fun s ↦ hasDerivWithinAt_univ.mp (hdw'_u s (mem_univ s))
  have hF0 : ∀ s, rtbpLeviCivitaForce 0 4 (w s) = (12 * ‖w s‖ ^ 4 - 16) • w s := fun s ↦ by
    rw [rtbpLeviCivitaForce_def]
    exact planarVec_ext
      (by simp only [planarVec_zero_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      (by simp only [planarVec_one_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hang_d : ∀ s, HasDerivAt (fun u ↦ ⟪w u, planarJ (w' u)⟫ - 2 * ‖w u‖ ^ 4) 0 s := fun s ↦ by
    let L : E₂ →L[ℝ] E₂ :=
      (innerSL ℝ (planarVec 0 (-1))).smulRight (planarVec 1 0) +
        (innerSL ℝ (planarVec 1 0)).smulRight (planarVec 0 1)
    have hL : ∀ v, L v = planarJ v := fun v ↦
      planarVec_ext (by simp [L, inner_coords]) (by simp [L, inner_coords])
    have hJw' : HasDerivAt (fun u ↦ planarJ (w' u))
        (planarJ (rtbpLeviCivitaForce 0 4 (w s) - (8 * ‖w s‖ ^ 2) • planarJ (w' s))) s :=
      ((L.hasFDerivAt.comp_hasDerivAt s (hw'_d s)).congr_of_eventuallyEq
        (.of_forall fun u ↦ (hL (w' u)).symm)).congr_deriv (hL _)
    have hd1 := (hw_d s).inner ℝ hJw'
    have hns := hasDerivAt_norm_sq_comp (hw_d s)
    have hd2 : HasDerivAt (fun u ↦ 2 * ‖w u‖ ^ 4) (8 * ‖w s‖ ^ 2 * ⟪w s, w' s⟫) s :=
      (((hns.pow 2).const_mul 2).congr_of_eventuallyEq
        (.of_forall fun u ↦ by simp only [Pi.pow_apply]; ring)).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [hF0 s, inner_coords, planarJ_zero_apply, planarJ_one_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hang : ∀ s, ⟪w s, planarJ (w' s)⟫ = 2 * ‖w s‖ ^ 4 := fun s ↦ by
    have hc := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ ↦ (hang_d u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ (hang_d u).deriv) (mem_univ s) (mem_univ 0)
    simp only [hw0, inner_zero_left, norm_zero, zero_pow (by decide : 4 ≠ 0), mul_zero,
      sub_self] at hc
    linarith
  let f : ℝ → ℝ := fun s ↦ ‖w s‖ ^ 2
  have hf_d : ∀ s, HasDerivAt f (2 * ⟪w s, w' s⟫) s := fun s ↦ hasDerivAt_norm_sq_comp (hw_d s)
  have hf'_d : ∀ s, HasDerivAt (fun u ↦ 2 * ⟪w u, w' u⟫) (16 - 64 * f s) s := fun s ↦ by
    refine (((hw_d s).inner ℝ (hw'_d s)).const_mul 2).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, hF0 s, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hang s, hen_u s (mem_univ s),
      rtbpLeviCivitaEnergy_def]
    simp only [zero_mul, zero_div, add_zero, sub_zero, one_mul]; dsimp [f]; ring
  have hs_d : ∀ u, HasDerivAt (fun x ↦ (1 / 2) * Real.sin (4 * x) ^ 2)
      (2 * Real.sin (8 * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.sin (4 * x)) (4 * Real.cos (4 * u)) u :=
      ((Real.hasDerivAt_sin (4 * u)).comp u ((hasDerivAt_id u).const_mul 4)).congr_deriv (by ring)
    refine (((h1.pow 2).const_mul (1 / 2)).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp only [Pi.pow_apply])).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    rw [show 8 * u = 2 * (4 * u) by ring, Real.sin_two_mul]; ring
  have hf_eq : ∀ s, f s = (1 / 2) * Real.sin (4 * s) ^ 2 := fun s ↦ by
    let δ : ℝ → ℝ := fun u ↦ f u - (1 / 2) * Real.sin (4 * u) ^ 2
    let δ' : ℝ → ℝ := fun u ↦ 2 * ⟪w u, w' u⟫ - 2 * Real.sin (8 * u)
    have hδ_d : ∀ u, HasDerivAt δ (δ' u) u := fun u ↦ (hf_d u).sub (hs_d u)
    have hδ'_d : ∀ u, HasDerivAt δ' (-64 * δ u) u := fun u ↦ by
      have hc_d : HasDerivAt (fun x ↦ 2 * Real.sin (8 * x)) (16 * Real.cos (8 * u)) u :=
        (((Real.hasDerivAt_sin (8 * u)).comp u
          ((hasDerivAt_id u).const_mul 8)).const_mul 2).congr_deriv (by ring)
      refine ((hf'_d u).sub hc_d).congr_deriv ?_
      dsimp [δ]; rw [show 8 * u = 2 * (4 * u) by ring, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (4 * u)]
    have hE_d : ∀ u, HasDerivAt (fun x ↦ δ' x ^ 2 + 64 * δ x ^ 2) 0 u := fun u ↦
      (((hδ'_d u).pow 2).add (((hδ_d u).pow 2).const_mul 64)).congr_deriv (by ring)
    have hc := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ ↦ (hE_d u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ (hE_d u).deriv) (mem_univ s) (mem_univ 0)
    have h0 : δ' 0 ^ 2 + 64 * δ 0 ^ 2 = 0 := by simp [δ, δ', f, hw0]
    rw [h0] at hc
    have hδ0 : δ s = 0 := by nlinarith [sq_nonneg (δ' s), sq_nonneg (δ s)]
    dsimp [δ] at hδ0; linarith only [hδ0]
  have hmax_set : {s : ℝ | s ∈ Ioo 0 (Real.pi / 4) ∧ IsLocalMax f s} = {Real.pi / 8} := by
    ext s; simp only [mem_ofPred, mem_singleton_iff]
    refine ⟨fun ⟨hs, hloc⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have hd0 : 2 * Real.sin (8 * s) = 0 :=
        hloc.hasDerivAt_eq_zero ((hs_d s).congr_of_eventuallyEq (.of_forall hf_eq))
      have hsin0 : Real.sin (8 * s) = 0 := by linarith
      by_contra hne_s
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1] : 0 < 8 * s) (by linarith)]
      · have hneg : Real.sin (8 * s - Real.pi) = 0 := by rw [Real.sin_sub_pi, hsin0, neg_zero]
        linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 8 * s - Real.pi)
          (by linarith [hs.2])]
    · subst hs
      refine ⟨⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Filter.Eventually.of_forall fun u ↦ ?_⟩
      change f u ≤ f (Real.pi / 8)
      rw [hf_eq u, hf_eq (Real.pi / 8), show 4 * (Real.pi / 8) = Real.pi / 2 by ring,
        Real.sin_pi_div_two]
      linarith [Real.sin_sq_le_one (4 * u)]
  have hcard1 : Nat.card {s : ℝ | s ∈ Ioo 0 (Real.pi / 4) ∧ IsLocalMax f s} = 1 := by
    rw [hmax_set]; simp
  obtain ⟨hT, hqc, hq0, hqT, _, hq_sol, hjac, _, hcard⟩ :=
    hsol.pushOrbit_collision hS hw0 hwS hne
  exact ⟨leviCivitaPushTime w (Real.pi / 4), hT, rtbpLeviCivitaPushOrbit 0 (Real.pi / 4) w,
    hqc, hq0, hqT, hq_sol, hjac, hcard.trans hcard1⟩

/-- **Round-trip reverse-lift non-vacuity and launch-angle branch sharpness benchmark**:
(1) the synodic Kepler collision-to-collision trajectory from
`exists_rtbpSynodicCollision_zero_harmonic` lifts back via
`exists_isRTBPLeviCivitaSolutionOn_of_collision` to a regularized collision-to-collision solution
with `Nat.card = 1` interior local maximum and launch angle in `[0, π)`;
(2) opposite vectors cannot both have polar launch angles in the half-open interval `[0, π)`. -/
theorem exists_roundtrip_rtbpLeviCivita_and_angle_disjoint :
    (∃ S_max > 0, ∃ θ₀ ∈ Ico 0 Real.pi, ∃ w : ℝ → E₂,
      IsRTBPLeviCivitaSolutionOn 0 4 (Icc 0 S_max) w ∧ w 0 = 0 ∧ w S_max = 0 ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun u ↦ ‖w u‖ ^ 2) s} = 1) ∧
    ∀ {R θ₁ θ₂ : ℝ}, 0 < R → θ₁ ∈ Ico 0 Real.pi → θ₂ ∈ Ico 0 Real.pi →
      planarVec (R * Real.cos θ₁) (R * Real.sin θ₁) ≠
        -planarVec (R * Real.cos θ₂) (R * Real.sin θ₂) := by
  refine ⟨?_, fun {R θ₁ θ₂} hR h1 h2 heq ↦ ?_⟩
  · obtain ⟨T_max, hT, q, hqc, hq0, hqT, hsol, hjac, hcard⟩ :=
      exists_rtbpSynodicCollision_zero_harmonic
    obtain ⟨S_max, hS, θ₀, hθ₀, w, _, _, _, _, _, hsol_w, hw0, hwS, _, _, _, _, hcard_w⟩ :=
      exists_isRTBPLeviCivitaSolutionOn_of_collision zero_lt_one hT hqc hq0 hqT hsol hjac
    exact ⟨S_max, hS, θ₀, hθ₀, w, hsol_w, hw0, hwS, hcard_w.trans hcard⟩
  · have hc : R * Real.cos θ₁ = -(R * Real.cos θ₂) := by simpa using congr_arg (· 0) heq
    have hs : R * Real.sin θ₁ = -(R * Real.sin θ₂) := by simpa using congr_arg (· 1) heq
    have hsin1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h1.1 h1.2.le
    have hsin2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h2.1 h2.2.le
    have hs1_0 : Real.sin θ₁ = 0 := by nlinarith
    have hs2_0 : Real.sin θ₂ = 0 := by nlinarith
    have hθ₁0 : θ₁ = 0 := by
      by_contra hne0
      linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h1.1 (Ne.symm hne0)) h1.2]
    have hθ₂0 : θ₂ = 0 := by
      by_contra hne0
      linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h2.1 (Ne.symm hne0)) h2.2]
    subst hθ₁0 hθ₂0; rw [Real.cos_zero] at hc; linarith

end Benchmarks

end Dynamics
