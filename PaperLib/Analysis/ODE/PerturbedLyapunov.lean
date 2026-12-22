module

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Perturbed-System Ultimate Boundedness and Coupled Small-Gain Quadratic Lyapunov Functions

Reusable Lyapunov perturbation and interconnection theory on real normed and inner product
spaces, building on `PaperLib.Analysis.ODE.LyapunovComparison`:

1. **Khalil Lemma 9.2 (nonvanishing perturbations of exponentially stable systems)**: forward
   invariance of closed and open balls around a nominal equilibrium `zStar`, finite entry time `T`
   into the ultimate-bound ball of radius `(a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ` for `0 < δ`,
   the unconditional `max` envelope valid for all `0 ≤ δ`, and the direct algebraic equilibrium
   perturbation bound `‖zEq - zStar‖ ≤ (a₄ / a₃) * δ`.
2. **Coupled two-subsystem small-gain quadratic Lyapunov construction**: explicit smooth
   (`ContDiff`) weighted quadratic Lyapunov functional `ODE.weightedQuadLyapunov` and Fréchet
   derivative `ODE.weightedQuadLyapunovFDeriv` on `WithLp 2 (E₁ × E₂)`, yielding a strict global
   quadratic Lyapunov certificate and exponential decay whenever `b₁ * b₂ < ξ₁ * ξ₂`.
3. **Concrete witnesses**: scalar perturbed linear decay (active ultimate boundedness, sharp
   equilibrium offset, `T = 0` necessity at `z(0) = 0`, and `0 < δ` necessity for finite entry
   time) and coupled `2`-subsystem small-gain active and sharpness counterexample witnesses on
   `WithLp 2 (ℝ × ℝ)`.

## Main declarations

* `ODE.perturbed_lyapunov_ultimate_bound`, `ODE.perturbed_lyapunov_max_bound`,
  `ODE.perturbed_lyapunov_ultimate_bound_ball`, `ODE.perturbed_lyapunov_max_bound_ball`:
  closed-ball and open-ball perturbed Lyapunov forward invariance and ultimate boundedness.
* `ODE.norm_sub_le_of_perturbed_equilibrium`: direct algebraic bound on perturbed equilibria.
* `ODE.weightedQuadLyapunov`, `ODE.weightedQuadLyapunovFDeriv`,
  `ODE.contDiff_weightedQuadLyapunov`, `ODE.hasFDerivAt_weightedQuadLyapunov`,
  `ODE.weightedQuadLyapunov_bounds`: smooth weighted quadratic Lyapunov functional and derivative.
* `ODE.exists_weightedQuadLyapunov_smallGain`, `ODE.exp_decay_of_coupled_smallGain`:
  small-gain quadratic Lyapunov certificate and exponential convergence for coupled subsystems.
* `ODE.scalar_perturbed_linear_ultimate_bound_witness`, `ODE.coupled_smallGain_witness`:
  concrete non-vacuity and sharpness witnesses.

## References

* Gehui Xu, Guanpu Chen, Hongsheng Qi, Yiguang Hong, *Efficient algorithm for approximating Nash
  equilibrium of distributed aggregative games*, arXiv:2108.12142 (2021) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ODE

/-! ### 1. Perturbed Exponentially Stable Systems (Khalil Lemma 9.2) -/

section PerturbedLyapunov

private lemma exists_first_nonneg_Icc {g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hg : ContinuousOn g (Icc a u)) (hga : g a < 0) (hgu : 0 ≤ g u) :
    ∃ tstar ∈ Ioc a u, g tstar = 0 ∧ ∀ s ∈ Ico a tstar, g s < 0 := by
  let S : Set ℝ := {s ∈ Icc a u | 0 ≤ g s}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨u, ⟨hau, le_rfl⟩, hgu⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hneg : ∀ s ∈ Ico a tstar, g s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : g tstar ≤ 0 := by
    have hcont : ContinuousWithinAt g (Ico a tstar) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

private lemma exists_last_nonpos_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ 0) (hgb : 0 < g b) :
    ∃ tstar ∈ Ico a b, g tstar = 0 ∧ ∀ s ∈ Icc tstar b, 0 ≤ g s := by
  let S : Set ℝ := {s ∈ Icc a b | g s ≤ 0}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hga⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hpos : ∀ s ∈ Ioc tstar b, 0 ≤ g s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hnot).le⟩)
  have hge : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ioc tstar b) tstar :=
      (hg tstar hmem.1).mono (fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hpos s hs)
  refine ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, fun s hs ↦ ?_⟩
  exact hs.1.eq_or_lt.elim (fun h ↦ h ▸ hge) fun hgt ↦ hpos s ⟨hgt, hs.2⟩

private lemma sublevel_invariant_of_hasDerivWithinAt_nonpos {W W' : ℝ → ℝ} {a b : ℝ}
    (hW : ContinuousOn W (Ici a))
    (hWd : ∀ s ∈ Ici a, HasDerivWithinAt W (W' s) (Ici s) s)
    (hWa : W a ≤ b) (hdec : ∀ s ∈ Ici a, b ≤ W s → W' s ≤ 0) :
    ∀ t ≥ a, W t ≤ b := by
  intro t ht
  by_contra hnot
  have hgt : b < W t := lt_of_not_ge hnot
  have hg : ContinuousOn (fun s ↦ W s - b) (Icc a t) :=
    (hW.mono Icc_subset_Ici_self).sub continuousOn_const
  obtain ⟨s₀, hs₀, hWs₀, hge⟩ := exists_last_nonpos_Icc ht hg (by linarith) (by linarith)
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hW.mono (fun _ hr ↦ hs₀.1.trans hr.1)) (fun s hs ↦ hWd s (hs₀.1.trans hs.1))
    (fun s hs ↦ by
      simpa using hdec s (hs₀.1.trans hs.1) (by linarith [hge s (Ico_subset_Icc_self hs)]))
    ⟨hs₀.2.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith

private lemma a1_le_a2_of_exists_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {zStar : E} {r a₁ a₂ : ℝ} (hr : 0 < r)
    (hlow : ∀ w ∈ Metric.closedBall zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ Metric.closedBall zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hne : ∃ w : E, w ≠ zStar) : a₁ ≤ a₂ := by
  obtain ⟨w, hw⟩ := hne
  have hnw : 0 < ‖w - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  let v : E := zStar + (r / ‖w - zStar‖) • (w - zStar)
  have hnv : ‖v - zStar‖ = r := by
    simp only [v, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hr hnw).le]
    field_simp [hnw.ne']
  have hv_mem : v ∈ Metric.closedBall zStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hnv]
  have hle : a₁ * r ^ 2 ≤ a₂ * r ^ 2 := by
    simpa only [hnv] using (hlow v hv_mem).trans (hup v hv_mem)
  nlinarith [sq_pos_of_pos hr]

private lemma perturbed_deriv_le_of_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {zStar w : E}
    {a₂ a₃ a₄ μ δ : ℝ} (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hup : V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ‖V' w‖ ≤ a₄ * ‖w - zStar‖) (he : ‖e w‖ ≤ δ)
    (hV_ge : a₂ * (δ * a₄ / (μ * a₃)) ^ 2 ≤ V w) :
    V' w (G w + e w) ≤ -((1 - μ) * a₃ / a₂) * V w := by
  have hK_le : δ * a₄ / (μ * a₃) ≤ ‖w - zStar‖ := by
    have hsq : (δ * a₄ / (μ * a₃)) ^ 2 ≤ ‖w - zStar‖ ^ 2 := by nlinarith [hV_ge, hup]
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ ‖w - zStar‖ := norm_nonneg _
    nlinarith
  have hmul : δ * a₄ ≤ μ * a₃ * ‖w - zStar‖ := by
    linarith [(div_le_iff₀ (mul_pos hμ₀ ha₃)).mp hK_le]
  have hVe : V' w (e w) ≤ a₄ * ‖w - zStar‖ * δ := by
    calc V' w (e w) ≤ |V' w (e w)| := le_abs_self _
      _ = ‖V' w (e w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖V' w‖ * ‖e w‖ := ContinuousLinearMap.le_opNorm (V' w) (e w)
      _ ≤ (a₄ * ‖w - zStar‖) * δ :=
          mul_le_mul hgrad he (norm_nonneg _) (by
            have : 0 ≤ ‖V' w‖ := norm_nonneg _
            linarith)
  have hsum : V' w (G w + e w) ≤ -((1 - μ) * a₃) * ‖w - zStar‖ ^ 2 := by
    rw [map_add]
    have h1 : a₄ * ‖w - zStar‖ * δ ≤ μ * a₃ * ‖w - zStar‖ ^ 2 := by
      nlinarith [hmul, norm_nonneg (w - zStar)]
    linarith [hdec, hVe, h1]
  have hdiv : V w / a₂ ≤ ‖w - zStar‖ ^ 2 := (div_le_iff₀ ha₂).mpr (by linarith [hup])
  have hnonpos : -((1 - μ) * a₃) ≤ 0 := by nlinarith
  calc V' w (G w + e w) ≤ -((1 - μ) * a₃) * ‖w - zStar‖ ^ 2 := hsum
    _ ≤ -((1 - μ) * a₃) * (V w / a₂) := mul_le_mul_of_nonpos_left hdiv hnonpos
    _ = -((1 - μ) * a₃ / a₂) * V w := by ring

/-- When `a₁ = a₂` and `z t₀` lies on the sphere `‖z t₀ - zStar‖ = r` with strictly negative
Lyapunov right-derivative `V' (z t₀) v < 0`, `z` must remain in `Metric.closedBall zStar r` on a
right neighborhood `[t₀, t₀ + ε]`. -/
private lemma local_closedBall_of_boundary_neg_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {z : ℝ → E} {zStar v : E}
    {t₀ r a₁ : ℝ} (hr : 0 < r) (ha₁ : 0 < a₁)
    (hVeq : ∀ w ∈ Metric.closedBall zStar r, V w = a₁ * ‖w - zStar‖ ^ 2)
    (hVf : HasFDerivAt V (V' (z t₀)) (z t₀))
    (hz_cont : ContinuousWithinAt z (Ici t₀) t₀)
    (hzd : HasDerivWithinAt z v (Ici t₀) t₀)
    (hn0 : ‖z t₀ - zStar‖ = r) (hneg : V' (z t₀) v < 0) :
    ∃ ε > 0, ∀ t ∈ Icc t₀ (t₀ + ε), z t ∈ Metric.closedBall zStar r := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ t ∈ Icc t₀ (t₀ + 1 / ((n : ℝ) + 1)), r < ‖z t - zStar‖ := fun n ↦ by
    obtain ⟨t, ht, hout⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hout
    exact ⟨t, ht, hout⟩
  choose t ht_mem ht_gt using hseq
  let u : E := z t₀ - zStar
  let h : ℕ → ℝ := fun n ↦ t n - t₀
  have hh_pos : ∀ n, 0 < h n := fun n ↦ by
    have hne : t n ≠ t₀ := fun heq ↦ by linarith [ht_gt n, heq ▸ hn0]
    exact sub_pos.mpr (lt_of_le_of_ne (ht_mem n).1 hne.symm)
  have ht_tend : Tendsto t atTop (𝓝[Ici t₀] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (ht_mem n).1⟩
    have h0 : Tendsto (fun n : ℕ ↦ t n - t₀) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hh_pos n).le) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      linarith [(ht_mem n).2]
    simpa using h0.add_const t₀
  have ht_tend' : Tendsto t atTop (𝓝 t₀) := (tendsto_nhdsWithin_iff.mp ht_tend).1
  have hz_tend : Tendsto (fun n ↦ z (t n)) atTop (𝓝 (z t₀)) := hz_cont.tendsto.comp ht_tend
  have hslope_tend : Tendsto (fun n ↦ (h n)⁻¹ • (z (t n) - z t₀)) atTop (𝓝 v) := by
    have ht_nhds : Tendsto t atTop (𝓝[Ioi t₀] t₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_tend', Eventually.of_forall fun n ↦ sub_pos.mp (hh_pos n)⟩
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hzd).comp
      (ht_nhds.mono_right (nhdsWithin_mono t₀ (fun _ (hs : t₀ < _) ↦ ⟨hs.le, hs.ne'⟩)))
    exact hs.congr (fun n ↦ by simp [slope, vsub_eq_sub, h])
  -- Compute `V' (z t₀) u = 2 * a₁ * r ^ 2 > 0` along the inward radial segment `z t₀ - s • u`.
  have hV'u : V' (z t₀) u = 2 * a₁ * r ^ 2 := by
    let γ : ℝ → E := fun s ↦ z t₀ - s • u
    have hγ0 : γ 0 = z t₀ := by simp [γ]
    have hγd : HasDerivAt γ (-u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_sub (z t₀)
    have hcomp : HasDerivWithinAt (V ∘ γ) (V' (z t₀) (-u)) (Ioi (0 : ℝ)) 0 :=
      (((hγ0.symm ▸ hVf).comp_hasDerivAt 0 hγd).congr_deriv (by rw [hγ0])).hasDerivWithinAt
    have hpoly : HasDerivWithinAt (fun s : ℝ ↦ a₁ * (1 - s) ^ 2 * r ^ 2)
        (-2 * a₁ * r ^ 2) (Ioo (0 : ℝ) 1) 0 := by
      have hd : HasDerivAt (fun s : ℝ ↦ a₁ * (1 - s) ^ 2 * r ^ 2) (-2 * a₁ * r ^ 2) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2) 0 := by
          have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
          have hp := HasDerivAt.fun_pow hsub 2
          simpa using hp
        simpa [mul_assoc, mul_comm, mul_left_comm] using (h1.const_mul a₁).mul_const (r ^ 2)
      exact hd.hasDerivWithinAt
    have hcongr : EqOn (V ∘ γ) (fun s : ℝ ↦ a₁ * (1 - s) ^ 2 * r ^ 2) (Ioo (0 : ℝ) 1) := by
      intro s hs
      have hsub : γ s - zStar = (1 - s) • u := by
        simp only [γ, u, sub_smul, one_smul]; abel
      have hnorm : ‖γ s - zStar‖ = (1 - s) * r := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), hn0]
      have hmem : γ s ∈ Metric.closedBall zStar r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; nlinarith [hs.1, hr]
      rw [Function.comp_apply, hVeq (γ s) hmem, hnorm]; ring
    have heq_deriv : V' (z t₀) (-u) = -2 * a₁ * r ^ 2 := by
      have hpoly_ioi : HasDerivWithinAt (V ∘ γ) (-2 * a₁ * r ^ 2) (Ioi (0 : ℝ)) 0 := by
        refine (hpoly.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT zero_lt_one)).congr_of_eventuallyEq
          (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ hcongr hs) ?_
        simp only [Function.comp_apply, γ, zero_smul, sub_zero, one_pow, mul_one]
        rw [hVeq (z t₀) (by rw [Metric.mem_closedBall, dist_eq_norm, hn0]), hn0]
      exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hcomp hpoly_ioi
    rw [map_neg] at heq_deriv; linarith
  -- Project `z (t n)` radially back onto the sphere of radius `r`.
  let α : ℕ → ℝ := fun n ↦ r / ‖z (t n) - zStar‖
  let w : ℕ → E := fun n ↦ zStar + α n • (z (t n) - zStar)
  have hα_lt : ∀ n, α n < 1 := fun n ↦ (div_lt_one (hr.trans (ht_gt n))).mpr (ht_gt n)
  have hα_pos : ∀ n, 0 < α n := fun n ↦ div_pos hr (hr.trans (ht_gt n))
  have hα_tend : Tendsto α atTop (𝓝 1) := by
    have hnorm_tend : Tendsto (fun n ↦ ‖z (t n) - zStar‖) atTop (𝓝 r) := by
      have hsub : Tendsto (fun n ↦ z (t n) - zStar) atTop (𝓝 (z t₀ - zStar)) :=
        hz_tend.sub tendsto_const_nhds
      simpa [hn0] using hsub.norm
    have hdiv : Tendsto (fun n ↦ r / ‖z (t n) - zStar‖) atTop (𝓝 (r / r)) :=
      tendsto_const_nhds.div hnorm_tend hr.ne'
    simpa [α, div_self hr.ne'] using hdiv
  have hw_eq : ∀ n, V (w n) = V (z t₀) := fun n ↦ by
    have hnw : ‖w n - zStar‖ = r := by
      simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα_pos n).le, α]
      field_simp [(hr.trans (ht_gt n)).ne']
    rw [hVeq (w n) (by rw [Metric.mem_closedBall, dist_eq_norm, hnw]),
      hVeq (z t₀) (by rw [Metric.mem_closedBall, dist_eq_norm, hn0]), hnw, hn0]
  have hw_sub : ∀ n, w n - z t₀ = (α n - 1) • u + α n • (z (t n) - z t₀) := fun n ↦ by
    simp only [w, u, sub_smul, one_smul, smul_sub]; abel
  have hw_tend : Tendsto w atTop (𝓝 (z t₀)) := by
    have h0 : Tendsto (fun n ↦ w n - z t₀) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (α n - 1) • u + α n • (z (t n) - z t₀)) atTop
          (𝓝 ((1 - 1 : ℝ) • u + (1 : ℝ) • (z t₀ - z t₀))) :=
        ((hα_tend.sub tendsto_const_nhds).smul tendsto_const_nhds).add
          (hα_tend.smul (hz_tend.sub tendsto_const_nhds))
      simpa [hw_sub] using h1
    simpa using h0.add_const (z t₀)
  have hnorm_slope : ∀ᶠ n in atTop, ‖z (t n) - z t₀‖ ≤ (‖v‖ + 1) * h n := by
    have hev := (hslope_tend.norm.eventually (Iio_mem_nhds (lt_add_one ‖v‖)))
    refine hev.mono fun n hn ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hh_pos n)).le, inv_mul_eq_div,
      div_lt_iff₀ (hh_pos n)] at hn
    exact hn.le
  have hw_norm_bd : ∀ᶠ n in atTop, ‖w n - z t₀‖ ≤ 2 * (‖v‖ + 1) * h n := by
    refine hnorm_slope.mono fun n hn ↦ ?_
    have h1_sub : 1 - α n ≤ ‖z (t n) - z t₀‖ / r := by
      have hpos_n : 0 < ‖z (t n) - zStar‖ := hr.trans (ht_gt n)
      have htri : ‖z (t n) - zStar‖ - r ≤ ‖z (t n) - z t₀‖ := by
        rw [← hn0]
        simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (z (t n) - zStar) (z t₀ - zStar)
      calc 1 - α n = (‖z (t n) - zStar‖ - r) / ‖z (t n) - zStar‖ := by
            dsimp [α]; field_simp [hpos_n.ne']
        _ ≤ ‖z (t n) - z t₀‖ / ‖z (t n) - zStar‖ :=
            div_le_div_of_nonneg_right htri hpos_n.le
        _ ≤ ‖z (t n) - z t₀‖ / r :=
            div_le_div_of_nonneg_left (norm_nonneg _) hr (ht_gt n).le
    calc ‖w n - z t₀‖ = ‖(α n - 1) • u + α n • (z (t n) - z t₀)‖ := by rw [hw_sub]
      _ ≤ ‖(α n - 1) • u‖ + ‖α n • (z (t n) - z t₀)‖ := norm_add_le _ _
      _ = (1 - α n) * r + α n * ‖z (t n) - z t₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonpos (by linarith [hα_lt n]),
            Real.norm_of_nonneg (hα_pos n).le, hn0]; ring
      _ ≤ (‖z (t n) - z t₀‖ / r) * r + 1 * ‖z (t n) - z t₀‖ := by
          gcongr; exact (hα_lt n).le
      _ = 2 * ‖z (t n) - z t₀‖ := by field_simp [hr.ne']; ring
      _ ≤ 2 * ((‖v‖ + 1) * h n) := by gcongr
      _ = 2 * (‖v‖ + 1) * h n := by ring
  let η : ℝ := (-V' (z t₀) v) / (4 * (‖v‖ + 1))
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  have hlittle : ∀ᶠ n in atTop, |V' (z t₀) (w n - z t₀)| ≤ η * ‖w n - z t₀‖ := by
    have ho : ∀ᶠ x in 𝓝 (z t₀), ‖V x - V (z t₀) - V' (z t₀) (x - z t₀)‖ ≤ η * ‖x - z t₀‖ :=
      Asymptotics.isLittleO_iff.mp hVf.isLittleO hη_pos
    have hcomp : ∀ᶠ n in atTop,
        ‖V (w n) - V (z t₀) - V' (z t₀) (w n - z t₀)‖ ≤ η * ‖w n - z t₀‖ :=
      hw_tend.eventually ho
    refine hcomp.mono fun n hn ↦ ?_
    rw [hw_eq n, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at hn
    exact hn
  have hupper : ∀ᶠ n in atTop,
      V' (z t₀) (w n - z t₀) < ((3 / 4 : ℝ) * V' (z t₀) v) * h n := by
    have hlim : Tendsto (fun n ↦ α n * V' (z t₀) ((h n)⁻¹ • (z (t n) - z t₀))) atTop
        (𝓝 (V' (z t₀) v)) := by
      simpa using hα_tend.mul ((V' (z t₀)).continuous.tendsto v |>.comp hslope_tend)
    have hev := hlim.eventually (Iio_mem_nhds (show V' (z t₀) v < (3 / 4 : ℝ) * V' (z t₀) v by
      linarith))
    refine hev.mono fun n hn ↦ ?_
    have hsplit : V' (z t₀) (w n - z t₀) =
        -(1 - α n) * V' (z t₀) u + h n * (α n * V' (z t₀) ((h n)⁻¹ • (z (t n) - z t₀))) := by
      rw [hw_sub, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      field_simp [(hh_pos n).ne']; ring
    have hfirst : -(1 - α n) * V' (z t₀) u < 0 := by
      rw [hV'u]
      have h1a : 0 < 1 - α n := sub_pos.mpr (hα_lt n)
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hprod : 0 < (1 - α n) * (2 * a₁ * r ^ 2) := mul_pos h1a (by positivity)
      linarith
    have hsecond : h n * (α n * V' (z t₀) ((h n)⁻¹ • (z (t n) - z t₀))) <
        ((3 / 4 : ℝ) * V' (z t₀) v) * h n := by nlinarith [hh_pos n, hn]
    linarith
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hw_norm_bd.and hlittle).and hupper).exists
  have hmid : η * ‖w n - z t₀‖ ≤ (-V' (z t₀) v / 2) * h n := by
    calc η * ‖w n - z t₀‖ ≤ η * (2 * (‖v‖ + 1) * h n) := mul_le_mul_of_nonneg_left hn1 hη_pos.le
      _ = (-V' (z t₀) v / 2) * h n := by
          dsimp [η]; field_simp [show (‖v‖ + 1 : ℝ) ≠ 0 by positivity]; ring
  have hlow_n : (V' (z t₀) v / 2) * h n ≤ V' (z t₀) (w n - z t₀) := by
    have := (abs_le.mp (hn2.trans hmid)).1; linarith
  nlinarith [hh_pos n, hneg]

private lemma perturbed_forward_invariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {z : ℝ → E} {zStar : E}
    {t₀ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 ≤ δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hVf : ∀ w ∈ Metric.closedBall zStar r, HasFDerivAt V (V' w) w)
    (hlow : ∀ w ∈ Metric.closedBall zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ Metric.closedBall zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ Metric.closedBall zStar r, V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.closedBall zStar r, ‖V' w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ Metric.closedBall zStar r, ‖e w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z (G (z t) + e (z t)) (Ici t) t)
    (hz₀ : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r) :
    ∀ t ≥ t₀, z t ∈ Metric.closedBall zStar r := by
  by_cases htriv : ∀ w : E, w = zStar
  · intro t _; rw [htriv (z t)]; exact Metric.mem_closedBall_self hr.le
  · push Not at htriv
    have ha12 : a₁ ≤ a₂ := a1_le_a2_of_exists_ne hr hlow hup htriv
    have hsqrt_le : Real.sqrt (a₁ / a₂) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one ha₂).mpr ha12)
    have hB_pos : 0 < a₁ * r ^ 2 := by positivity
    let K : ℝ := δ * a₄ / (μ * a₃)
    have hK_lt : K < Real.sqrt (a₁ / a₂) * r := by
      have hden : 0 < μ * a₃ := mul_pos hμ₀ ha₃
      have h1 : δ * a₄ < a₃ * Real.sqrt (a₁ / a₂) * μ * r := by
        have := mul_lt_mul_of_pos_right hδ ha₄
        calc δ * a₄ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r * a₄ := this
          _ = a₃ * Real.sqrt (a₁ / a₂) * μ * r := by field_simp [ha₄.ne']
      exact (div_lt_iff₀ hden).mpr (by linarith)
    have hb_lt_B : a₂ * K ^ 2 < a₁ * r ^ 2 := by
      have hK_nn : 0 ≤ K := by dsimp [K]; positivity
      have hsq : K ^ 2 < (Real.sqrt (a₁ / a₂) * r) ^ 2 := sq_lt_sq' (by linarith) hK_lt
      rw [mul_pow, Real.sq_sqrt (div_pos ha₁ ha₂).le] at hsq
      have := mul_lt_mul_of_pos_left hsq ha₂
      calc a₂ * K ^ 2 < a₂ * (a₁ / a₂ * r ^ 2) := this
        _ = a₁ * r ^ 2 := by field_simp [ha₂.ne']
    have hz₀_mem : z t₀ ∈ Metric.closedBall zStar r := by
      rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hz₀, hsqrt_le, hr]
    have hVz₀_le : V (z t₀) ≤ a₁ * r ^ 2 := by
      have hsq : ‖z t₀ - zStar‖ ^ 2 ≤ (Real.sqrt (a₁ / a₂) * r) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (z t₀ - zStar), hz₀]) hz₀
      rw [mul_pow, Real.sq_sqrt (div_pos ha₁ ha₂).le] at hsq
      calc V (z t₀) ≤ a₂ * ‖z t₀ - zStar‖ ^ 2 := hup (z t₀) hz₀_mem
        _ ≤ a₂ * (a₁ / a₂ * r ^ 2) := mul_le_mul_of_nonneg_left hsq ha₂.le
        _ = a₁ * r ^ 2 := by field_simp [ha₂.ne']
    -- Step 1: once `V (z t₁) < a₁ * r ^ 2` with `z t₁ ∈ closedBall`, `z` stays in `ball` for
    -- all `t ≥ t₁`.
    have hstay : ∀ {t₁ : ℝ}, t₀ ≤ t₁ → z t₁ ∈ Metric.closedBall zStar r →
        V (z t₁) < a₁ * r ^ 2 → ∀ t ≥ t₁, z t ∈ Metric.ball zStar r := by
      intro t₁ ht₁ hz₁_mem hVz₁ t ht
      by_contra hnot
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
      have hn₁ : ‖z t₁ - zStar‖ < r := by
        have hsq : ‖z t₁ - zStar‖ ^ 2 < r ^ 2 := by nlinarith [hlow (z t₁) hz₁_mem, hVz₁]
        nlinarith [norm_nonneg (z t₁ - zStar)]
      have hg_cont : ContinuousOn (fun s ↦ ‖z s - zStar‖ - r) (Icc t₁ t) :=
        (((hz_cont.mono (fun (_ : ℝ) (hsr : _ ∈ Icc t₁ t) ↦ ht₁.trans hsr.1)).sub
          continuousOn_const).norm).sub continuousOn_const
      obtain ⟨tstar, htstar, hnorm_star, hlt_star⟩ :=
        exists_first_nonneg_Icc ht hg_cont (by linarith) (by linarith)
      have hcb_seg : ∀ s ∈ Icc t₁ tstar, z s ∈ Metric.closedBall zStar r := fun s hs ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        rcases hs.2.eq_or_lt with rfl | hlt
        · linarith [hnorm_star]
        · exact (by linarith [hlt_star s ⟨hs.1, hlt⟩] : ‖z s - zStar‖ < r).le
      have hV_cont : ContinuousOn (V ∘ z) (Icc t₁ tstar) := fun s hs ↦
        (hVf (z s) (hcb_seg s hs)).continuousAt.continuousWithinAt.comp
          ((hz_cont s (ht₁.trans hs.1)).mono (fun _ hsr ↦ ht₁.trans hsr.1))
          (fun _ _ ↦ Set.mem_univ _)
      have hV_star : a₁ * r ^ 2 ≤ V (z tstar) := by
        have := hlow (z tstar) (hcb_seg tstar ⟨htstar.1.le, le_rfl⟩)
        have hreq : ‖z tstar - zStar‖ = r := by linarith
        simpa [hreq] using this
      let c : ℝ := max (a₂ * K ^ 2) (V (z t₁))
      have hc_lt : c < a₁ * r ^ 2 := max_lt hb_lt_B hVz₁
      have hh_cont : ContinuousOn (fun s ↦ V (z s) - c) (Icc t₁ tstar) :=
        hV_cont.sub continuousOn_const
      obtain ⟨s₀, hs₀, hVs₀, hge_c⟩ := exists_last_nonpos_Icc htstar.1.le hh_cont
        (by dsimp [c]; linarith [le_max_right (a₂ * K ^ 2) (V (z t₁))]) (by linarith)
      have hle_star := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
        (hV_cont.mono (fun _ hsr ↦ ⟨hs₀.1.trans hsr.1, hsr.2⟩))
        (fun s hs ↦ (hVf (z s) (hcb_seg s ⟨hs₀.1.trans hs.1, hs.2.le⟩)).comp_hasDerivWithinAt s
          (hzd s (ht₁.trans (hs₀.1.trans hs.1))))
        (fun s hs ↦ by
          have hs_mem := hcb_seg s ⟨hs₀.1.trans hs.1, hs.2.le⟩
          have hVs_ge : a₂ * K ^ 2 ≤ V (z s) := by
            have := hge_c s (Ico_subset_Icc_self hs)
            dsimp [c] at this
            linarith [le_max_left (a₂ * K ^ 2) (V (z t₁))]
          have hVd := perturbed_deriv_le_of_ge ha₂ ha₃ hμ₀ hμ₁ (hup _ hs_mem) (hdec _ hs_mem)
            (hgrad _ hs_mem) (he _ hs_mem) hVs_ge
          have hVs_nn : 0 ≤ V (z s) := (by positivity : 0 ≤ a₁ * ‖z s - zStar‖ ^ 2).trans
            (hlow _ hs_mem)
          have hrate_nn : 0 ≤ (1 - μ) * a₃ / a₂ := by positivity
          simp only [zero_mul, neg_zero]
          exact hVd.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate_nn) hVs_nn))
        ⟨hs₀.2.le, le_rfl⟩
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_apply] at hle_star
      linarith
    -- Step 2: either `V (z t₀) < a₁ * r ^ 2` already, or `V (z t₀) = a₁ * r ^ 2` and `V` drops.
    rcases hVz₀_le.lt_or_eq with hVz₀_lt | hVz₀_eq
    · intro t ht; exact Metric.ball_subset_closedBall (hstay le_rfl hz₀_mem hVz₀_lt t ht)
    · have hVd₀ : V' (z t₀) (G (z t₀) + e (z t₀)) < 0 := by
        have hle := perturbed_deriv_le_of_ge ha₂ ha₃ hμ₀ hμ₁ (hup _ hz₀_mem) (hdec _ hz₀_mem)
          (hgrad _ hz₀_mem) (he _ hz₀_mem) (hVz₀_eq ▸ hb_lt_B.le)
        have hpos : 0 < ((1 - μ) * a₃ / a₂) * V (z t₀) := by rw [hVz₀_eq]; positivity
        linarith
      -- Obtain a right neighborhood `[t₀, t₀ + ε]` inside `closedBall zStar r`.
      have hloc : ∃ ε > 0, ∀ s ∈ Icc t₀ (t₀ + ε), z s ∈ Metric.closedBall zStar r := by
        rcases ha12.lt_or_eq with ha_lt | ha_eq
        · have hsqrt_lt : Real.sqrt (a₁ / a₂) < 1 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt (div_pos ha₁ ha₂).le ((div_lt_one ha₂).mpr ha_lt)
          have hball₀ : z t₀ ∈ Metric.ball zStar r := by
            rw [Metric.mem_ball, dist_eq_norm]; nlinarith [hz₀, hsqrt_lt, hr]
          have hmem_nhds := (hz_cont t₀ le_rfl).preimage_mem_nhdsWithin
            (Metric.isOpen_ball.mem_nhds hball₀)
          rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
          obtain ⟨ε, hε, hsub⟩ := hmem_nhds
          refine ⟨ε / 2, half_pos hε, fun s hs ↦ Metric.ball_subset_closedBall (hsub ⟨?_, hs.1⟩)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        · have hVeq : ∀ w ∈ Metric.closedBall zStar r, V w = a₁ * ‖w - zStar‖ ^ 2 := fun w hw ↦
            le_antisymm (ha_eq ▸ hup w hw) (hlow w hw)
          have hn₀ : ‖z t₀ - zStar‖ = r := by
            have hsq : ‖z t₀ - zStar‖ ^ 2 = r ^ 2 := by
              nlinarith [hVeq (z t₀) hz₀_mem, hVz₀_eq]
            nlinarith [norm_nonneg (z t₀ - zStar)]
          exact local_closedBall_of_boundary_neg_deriv hr ha₁ hVeq (hVf (z t₀) hz₀_mem)
            (hz_cont t₀ le_rfl) (hzd t₀ le_rfl) hn₀ hVd₀
      obtain ⟨ε, hε, hloc_mem⟩ := hloc
      have hslope : Tendsto (slope (V ∘ z) t₀) (𝓝[>] t₀) (𝓝 (V' (z t₀) (G (z t₀) + e (z t₀)))) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp
          ((hVf (z t₀) hz₀_mem).comp_hasDerivWithinAt t₀ (hzd t₀ le_rfl))).mono_left
          (nhdsWithin_mono t₀ (fun _ (hs : t₀ < _) ↦ ⟨hs.le, hs.ne'⟩))
      obtain ⟨t₁, ht₁_neg, ht₁_ioo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hVd₀)).and
          (Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ hε))).exists
      have hVt₁_lt : V (z t₁) < a₁ * r ^ 2 := by
        have hs0 : (V (z t₁) - V (z t₀)) / (t₁ - t₀) < 0 := by
          simpa [slope_def_field] using ht₁_neg
        have hnum : V (z t₁) - V (z t₀) < 0 :=
          (div_neg_iff.mp hs0).elim (fun h ↦ by linarith [ht₁_ioo.1, h.2]) (·.1)
        linarith [hVz₀_eq]
      intro t ht
      rcases le_total t t₁ with hle | hge
      · exact hloc_mem t ⟨ht, hle.trans ht₁_ioo.2.le⟩
      · exact Metric.ball_subset_closedBall
          (hstay ht₁_ioo.1.le (hloc_mem t₁ ⟨ht₁_ioo.1.le, ht₁_ioo.2.le⟩) hVt₁_lt t hge)

/-- **Khalil Lemma 9.2 (Ultimate boundedness of nonvanishingly perturbed exponentially stable
systems on a closed ball)**: if `V` is a local quadratic Lyapunov function on
`Metric.closedBall zStar r` with nominal decay rate `a₃` and gradient bound `a₄`, and the
perturbation satisfies `‖e w‖ ≤ δ` with `0 < δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r`
(`μ ∈ (0, 1)`), then every forward solution `z` starting with
`‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r` remains in `Metric.closedBall zStar r` for all
`t ≥ t₀` and enters the ultimate-bound ball of radius
`(a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ` in finite time `T ≥ 0`, with exponential decay at rate
`(1 - μ) * a₃ / (2 * a₂)` prior to `t₀ + T` and `0 < T` whenever `V (z t₀)` starts strictly
above `a₂ * (δ * a₄ / (μ * a₃)) ^ 2`. -/
theorem perturbed_lyapunov_ultimate_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {z : ℝ → E} {zStar : E}
    {t₀ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 < δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hVf : ∀ w ∈ Metric.closedBall zStar r, HasFDerivAt V (V' w) w)
    (hlow : ∀ w ∈ Metric.closedBall zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ Metric.closedBall zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ Metric.closedBall zStar r, V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.closedBall zStar r, ‖V' w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ Metric.closedBall zStar r, ‖e w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z (G (z t) + e (z t)) (Ici t) t)
    (hz₀ : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ Metric.closedBall zStar r) ∧
      ∃ T ≥ 0,
        (a₂ * (δ * a₄ / (μ * a₃)) ^ 2 < V (z t₀) → 0 < T) ∧
        (∀ t, t₀ ≤ t → t < t₀ + T →
          ‖z t - zStar‖ ≤
            Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) *
              ‖z t₀ - zStar‖) ∧
        (∀ t, t₀ + T ≤ t →
          ‖z t - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  have hinv : ∀ t ≥ t₀, z t ∈ Metric.closedBall zStar r :=
    perturbed_forward_invariance hr ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ₀.le hδ hVf hlow hup hdec hgrad he
      hz_cont hzd hz₀
  refine ⟨hinv, ?_⟩
  let K : ℝ := δ * a₄ / (μ * a₃)
  let b : ℝ := a₂ * K ^ 2
  let ω : ℝ := (1 - μ) * a₃ / (2 * a₂)
  let R : ℝ := (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have hV_cont : ContinuousOn (V ∘ z) (Ici t₀) := fun s hs ↦
    (hVf (z s) (hinv s hs)).continuousAt.continuousWithinAt.comp (hz_cont s hs)
      (fun _ _ ↦ Set.mem_univ _)
  have hV_deriv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (V ∘ z) (V' (z s) (G (z s) + e (z s))) (Ici s) s := fun s hs ↦
    (hVf (z s) (hinv s hs)).comp_hasDerivWithinAt s (hzd s hs)
  have hV_dec : ∀ s ∈ Ici t₀, b ≤ V (z s) → V' (z s) (G (z s) + e (z s)) ≤ -(2 * ω) * V (z s) :=
    fun s hs hge ↦ by
      have h1 := perturbed_deriv_le_of_ge ha₂ ha₃ hμ₀ hμ₁ (hup _ (hinv s hs)) (hdec _ (hinv s hs))
        (hgrad _ (hinv s hs)) (he _ (hinv s hs)) hge
      have heq : 2 * ω = (1 - μ) * a₃ / a₂ := by dsimp [ω]; ring
      simpa only [heq] using h1
  have hnorm_of_le_b : ∀ s ≥ t₀, V (z s) ≤ b → ‖z s - zStar‖ ≤ R := fun s hs hVs ↦ by
    refine le_of_sq_le_sq ?_ (by dsimp [R]; positivity)
    have h1 : a₁ * ‖z s - zStar‖ ^ 2 ≤ a₂ * K ^ 2 := (hlow (z s) (hinv s hs)).trans hVs
    have h2 : ‖z s - zStar‖ ^ 2 ≤ (a₂ / a₁) * K ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha₁]; linarith
    calc ‖z s - zStar‖ ^ 2 ≤ (a₂ / a₁) * K ^ 2 := h2
      _ = R ^ 2 := by
          dsimp [R, K]
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos ha₂ ha₁).le]
          ring
  by_cases hinit : V (z t₀) ≤ b
  · refine ⟨0, le_rfl, fun hlt ↦ (not_lt_of_ge hinit hlt).elim, fun t ht hlt ↦ by linarith, ?_⟩
    have hstay_b : ∀ t ≥ t₀, V (z t) ≤ b :=
      sublevel_invariant_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hinit (fun s hs hge ↦
        (hV_dec s hs hge).trans (by nlinarith [hb_pos, hω_pos]))
    intro t ht
    exact hnorm_of_le_b t (by linarith) (hstay_b t (by linarith))
  · push Not at hinit
    -- `V (z t)` must reach `b` in finite time; pick a time `u > t₀` with `V (z u) ≤ b`.
    have hex : ∃ u ≥ t₀, V (z u) ≤ b := by
      by_contra hall
      push Not at hall
      let u : ℝ := t₀ + (1 / (2 * ω)) * Real.log (V (z t₀) / b) + 1
      have hlog_pos : 0 < Real.log (V (z t₀) / b) := Real.log_pos ((one_lt_div hb_pos).mpr hinit)
      have hu_ge : t₀ ≤ u := by
        have hpos_term : 0 ≤ (1 / (2 * ω)) * Real.log (V (z t₀) / b) := by positivity
        dsimp [u]; linarith
      have hVu : (V ∘ z) u ≤ (V ∘ z) t₀ * Real.exp (-(2 * ω) * (u - t₀)) := by
        simpa only [neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont
          hV_deriv (fun s hs ↦ hV_dec s hs (hall s hs).le) hu_ge
      have hexp_lt : Real.exp (-(2 * ω) * (u - t₀)) < b / V (z t₀) := by
        have harg : -(2 * ω) * (u - t₀) < -Real.log (V (z t₀) / b) := by
          dsimp [u]; field_simp [hω_pos.ne']; linarith
        have hlt := Real.exp_lt_exp.mpr harg
        rw [Real.exp_neg, Real.exp_log (div_pos (hb_pos.trans hinit) hb_pos), inv_div] at hlt
        exact hlt
      have hV_lt : V (z t₀) * Real.exp (-(2 * ω) * (u - t₀)) < b := by
        calc V (z t₀) * Real.exp (-(2 * ω) * (u - t₀)) < V (z t₀) * (b / V (z t₀)) :=
              mul_lt_mul_of_pos_left hexp_lt (hb_pos.trans hinit)
          _ = b := mul_div_cancel₀ b (hb_pos.trans hinit).ne'
      have hVu_lt : V (z u) < b := (show V (z u) = (V ∘ z) u from rfl) ▸ hVu.trans_lt hV_lt
      linarith [hall u hu_ge]
    obtain ⟨u, hu_ge, hVu_le⟩ := hex
    have hg_cont : ContinuousOn (fun s ↦ b - V (z s)) (Icc t₀ u) :=
      continuousOn_const.sub (hV_cont.mono Icc_subset_Ici_self)
    obtain ⟨tstar, htstar, hVstar_eq, hgt_star⟩ :=
      exists_first_nonneg_Icc hu_ge hg_cont (by linarith) (by linarith)
    refine ⟨tstar - t₀, sub_nonneg.mpr htstar.1.le, fun _ ↦ sub_pos.mpr htstar.1, ?_, ?_⟩
    · intro t ht hlt
      have ht_lt : t < tstar := by linarith
      have hVt := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 2 * ω)
        (hV_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hV_deriv s hs.1)
        (fun s hs ↦ hV_dec s hs.1 (by linarith [hgt_star s ⟨hs.1, hs.2.trans ht_lt⟩]))
        ⟨ht, le_rfl⟩
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 : a₁ * ‖z t - zStar‖ ^ 2 ≤
          a₂ * ‖z t₀ - zStar‖ ^ 2 * Real.exp (-(2 * ω * (t - t₀))) :=
        (hlow (z t) (hinv t ht)).trans (hVt.trans (by gcongr; exact hup (z t₀) (hinv t₀ le_rfl)))
      have h2 : ‖z t - zStar‖ ^ 2 ≤
          (a₂ / a₁) * ‖z t₀ - zStar‖ ^ 2 * Real.exp (-(2 * ω * (t - t₀))) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha₁]; linarith
      have hsq_exp : (Real.exp (-ω * (t - t₀))) ^ 2 = Real.exp (-(2 * ω * (t - t₀))) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      calc ‖z t - zStar‖ ^ 2 ≤ (a₂ / a₁) * ‖z t₀ - zStar‖ ^ 2 * Real.exp (-(2 * ω * (t - t₀))) := h2
        _ = (Real.sqrt (a₂ / a₁) * Real.exp (-ω * (t - t₀)) * ‖z t₀ - zStar‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos ha₂ ha₁).le, hsq_exp]; ring
    · have hstay_b : ∀ t ≥ tstar, V (z t) ≤ b :=
        sublevel_invariant_of_hasDerivWithinAt_nonpos
          (hV_cont.mono (fun _ hsr ↦ htstar.1.le.trans hsr))
          (fun s hs ↦ hV_deriv s (htstar.1.le.trans hs)) (by linarith)
          (fun s hs hge ↦ (hV_dec s (htstar.1.le.trans hs) hge).trans
            (by nlinarith [hb_pos, hω_pos]))
      intro t ht
      have ht_ge : tstar ≤ t := by linarith
      exact hnorm_of_le_b t (htstar.1.le.trans ht_ge) (hstay_b t ht_ge)

/-- **Unconditional perturbed Lyapunov envelope (valid for all `0 ≤ δ`)**: under the closed-ball
hypotheses of `ODE.perturbed_lyapunov_ultimate_bound` with `0 ≤ δ` (including the unperturbed case
`δ = 0`), the trajectory remains in `Metric.closedBall zStar r` and satisfies the unified pointwise
`max` bound between exponential decay and the ultimate-bound radius. -/
theorem perturbed_lyapunov_max_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {z : ℝ → E} {zStar : E}
    {t₀ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 ≤ δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hVf : ∀ w ∈ Metric.closedBall zStar r, HasFDerivAt V (V' w) w)
    (hlow : ∀ w ∈ Metric.closedBall zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ Metric.closedBall zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ Metric.closedBall zStar r, V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.closedBall zStar r, ‖V' w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ Metric.closedBall zStar r, ‖e w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z (G (z t) + e (z t)) (Ici t) t)
    (hz₀ : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ Metric.closedBall zStar r) ∧
      ∀ t ≥ t₀,
        ‖z t - zStar‖ ≤
          max (Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) *
              ‖z t₀ - zStar‖)
            ((a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  rcases hδ₀.lt_or_eq with hδ_pos | rfl
  · obtain ⟨hinv, T, _, _, hbef, haft⟩ := perturbed_lyapunov_ultimate_bound hr ha₁ ha₂ ha₃ ha₄
      hμ₀ hμ₁ hδ_pos hδ hVf hlow hup hdec hgrad he hz_cont hzd hz₀
    refine ⟨hinv, fun t ht ↦ ?_⟩
    rcases lt_or_ge t (t₀ + T) with hlt | hge
    · exact (hbef t ht hlt).trans (le_max_left _ _)
    · exact (haft t hge).trans (le_max_right _ _)
  · have hinv := perturbed_forward_invariance hr ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ le_rfl hδ hVf hlow hup
      hdec hgrad he hz_cont hzd hz₀
    refine ⟨hinv, fun t ht ↦ ?_⟩
    have hV_cont : ContinuousOn (V ∘ z) (Ici t₀) := fun s hs ↦
      (hVf (z s) (hinv s hs)).continuousAt.continuousWithinAt.comp (hz_cont s hs)
        (fun _ _ ↦ Set.mem_univ _)
    have hV_deriv : ∀ s ∈ Ici t₀,
        HasDerivWithinAt (V ∘ z) (V' (z s) (G (z s) + e (z s))) (Ici s) s := fun s hs ↦
      (hVf (z s) (hinv s hs)).comp_hasDerivWithinAt s (hzd s hs)
    have hV_dec : ∀ s ∈ Ici t₀,
        V' (z s) (G (z s) + e (z s)) ≤ -((1 - μ) * a₃) * ‖z s - zStar‖ ^ 2 :=
      fun s hs ↦ by
        have hes : e (z s) = 0 := norm_le_zero_iff.mp (he _ (hinv s hs))
        rw [hes, add_zero]
        have h1 := hdec (z s) (hinv s hs)
        have h2 : -a₃ * ‖z s - zStar‖ ^ 2 ≤ -((1 - μ) * a₃) * ‖z s - zStar‖ ^ 2 := by
          have hμa : 0 ≤ μ * a₃ * ‖z s - zStar‖ ^ 2 := by positivity
          linarith
        exact h1.trans h2
    have hq := (quadraticLyapunov_exp_decay (p := fun s ↦ z s - zStar) (V := V ∘ z)
      (V' := fun s ↦ V' (z s) (G (z s) + e (z s))) ha₁ ha₂ (by positivity) hV_cont hV_deriv
      (fun s hs ↦ hlow _ (hinv s hs)) (fun s hs ↦ hup _ (hinv s hs)) hV_dec ht).2
    refine (hq.trans_eq ?_).trans (le_max_left _ _)
    ring

/-- **Open-ball variant of Khalil Lemma 9.2**: under local quadratic Lyapunov and perturbation
hypotheses on `Metric.ball zStar r` with strict initial condition
`‖z t₀ - zStar‖ < Real.sqrt (a₁ / a₂) * r` and `0 < δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r`,
the trajectory remains in `Metric.ball zStar r` and satisfies the finite-time ultimate bound. -/
theorem perturbed_lyapunov_ultimate_bound_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {z : ℝ → E} {zStar : E}
    {t₀ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 < δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hVf : ∀ w ∈ Metric.ball zStar r, HasFDerivAt V (V' w) w)
    (hlow : ∀ w ∈ Metric.ball zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ Metric.ball zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ Metric.ball zStar r, V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.ball zStar r, ‖V' w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ Metric.ball zStar r, ‖e w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z (G (z t) + e (z t)) (Ici t) t)
    (hz₀ : ‖z t₀ - zStar‖ < Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ Metric.ball zStar r) ∧
      ∃ T ≥ 0,
        (a₂ * (δ * a₄ / (μ * a₃)) ^ 2 < V (z t₀) → 0 < T) ∧
        (∀ t, t₀ ≤ t → t < t₀ + T →
          ‖z t - zStar‖ ≤
            Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) *
              ‖z t₀ - zStar‖) ∧
        (∀ t, t₀ + T ≤ t →
          ‖z t - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  have hsq_pos : 0 < Real.sqrt (a₁ / a₂) := Real.sqrt_pos.mpr (div_pos ha₁ ha₂)
  have hc_pos : 0 < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ := by positivity
  let r₁ : ℝ := ‖z t₀ - zStar‖ / Real.sqrt (a₁ / a₂)
  let r₂ : ℝ := δ / ((a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ)
  let r' : ℝ := (max (max r₁ r₂) 0 + r) / 2
  have hr₁_lt : r₁ < r := (div_lt_iff₀ hsq_pos).mpr (by linarith)
  have hr₂_lt : r₂ < r := (div_lt_iff₀ hc_pos).mpr (by linarith)
  have hr'_pos : 0 < r' := by dsimp [r']; linarith [le_max_right (max r₁ r₂) 0]
  have hr'_lt : r' < r := by
    have : max (max r₁ r₂) 0 < r := max_lt (max_lt hr₁_lt hr₂_lt) hr
    dsimp [r']; linarith
  have hsub : Metric.closedBall zStar r' ⊆ Metric.ball zStar r :=
    Metric.closedBall_subset_ball hr'_lt
  have hz₀' : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r' := by
    have hr₁_le : r₁ ≤ r' := by
      have : r₁ ≤ max (max r₁ r₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
      dsimp [r']; linarith [max_lt (max_lt hr₁_lt hr₂_lt) hr]
    exact (div_le_iff₀ hsq_pos).mp hr₁_le |>.trans_eq (mul_comm _ _)
  have hδ' : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r' := by
    have hr₂_lt' : r₂ < r' := by
      have h1 : r₂ ≤ max (max r₁ r₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      have h2 : max (max r₁ r₂) 0 < r := max_lt (max_lt hr₁_lt hr₂_lt) hr
      dsimp [r']; linarith
    exact (div_lt_iff₀ hc_pos).mp hr₂_lt' |>.trans_eq (mul_comm _ _)
  obtain ⟨hinv, hT⟩ := perturbed_lyapunov_ultimate_bound hr'_pos ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ₀ hδ'
    (fun w hw ↦ hVf w (hsub hw)) (fun w hw ↦ hlow w (hsub hw)) (fun w hw ↦ hup w (hsub hw))
    (fun w hw ↦ hdec w (hsub hw)) (fun w hw ↦ hgrad w (hsub hw)) (fun w hw ↦ he w (hsub hw))
    hz_cont hzd hz₀'
  exact ⟨fun t ht ↦ hsub (hinv t ht), hT⟩

/-- **Open-ball unconditional perturbed Lyapunov envelope (valid for all `0 ≤ δ`)**:
open-ball counterpart of `ODE.perturbed_lyapunov_max_bound`. -/
theorem perturbed_lyapunov_max_bound_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {z : ℝ → E} {zStar : E}
    {t₀ r a₁ a₂ a₃ a₄ μ δ : ℝ}
    (hr : 0 < r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ₀ : 0 ≤ δ)
    (hδ : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r)
    (hVf : ∀ w ∈ Metric.ball zStar r, HasFDerivAt V (V' w) w)
    (hlow : ∀ w ∈ Metric.ball zStar r, a₁ * ‖w - zStar‖ ^ 2 ≤ V w)
    (hup : ∀ w ∈ Metric.ball zStar r, V w ≤ a₂ * ‖w - zStar‖ ^ 2)
    (hdec : ∀ w ∈ Metric.ball zStar r, V' w (G w) ≤ -a₃ * ‖w - zStar‖ ^ 2)
    (hgrad : ∀ w ∈ Metric.ball zStar r, ‖V' w‖ ≤ a₄ * ‖w - zStar‖)
    (he : ∀ w ∈ Metric.ball zStar r, ‖e w‖ ≤ δ)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z (G (z t) + e (z t)) (Ici t) t)
    (hz₀ : ‖z t₀ - zStar‖ < Real.sqrt (a₁ / a₂) * r) :
    (∀ t ≥ t₀, z t ∈ Metric.ball zStar r) ∧
      ∀ t ≥ t₀,
        ‖z t - zStar‖ ≤
          max (Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * (t - t₀)) *
              ‖z t₀ - zStar‖)
            ((a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  have hsq_pos : 0 < Real.sqrt (a₁ / a₂) := Real.sqrt_pos.mpr (div_pos ha₁ ha₂)
  have hc_pos : 0 < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ := by positivity
  let r₁ : ℝ := ‖z t₀ - zStar‖ / Real.sqrt (a₁ / a₂)
  let r₂ : ℝ := δ / ((a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ)
  let r' : ℝ := (max (max r₁ r₂) 0 + r) / 2
  have hr₁_lt : r₁ < r := (div_lt_iff₀ hsq_pos).mpr (by linarith)
  have hr₂_lt : r₂ < r := (div_lt_iff₀ hc_pos).mpr (by linarith)
  have hr'_pos : 0 < r' := by dsimp [r']; linarith [le_max_right (max r₁ r₂) 0]
  have hr'_lt : r' < r := by
    have : max (max r₁ r₂) 0 < r := max_lt (max_lt hr₁_lt hr₂_lt) hr
    dsimp [r']; linarith
  have hsub : Metric.closedBall zStar r' ⊆ Metric.ball zStar r :=
    Metric.closedBall_subset_ball hr'_lt
  have hz₀' : ‖z t₀ - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r' := by
    have hr₁_le : r₁ ≤ r' := by
      have : r₁ ≤ max (max r₁ r₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
      dsimp [r']; linarith [max_lt (max_lt hr₁_lt hr₂_lt) hr]
    exact (div_le_iff₀ hsq_pos).mp hr₁_le |>.trans_eq (mul_comm _ _)
  have hδ' : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r' := by
    have hr₂_lt' : r₂ < r' := by
      have h1 : r₂ ≤ max (max r₁ r₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      have h2 : max (max r₁ r₂) 0 < r := max_lt (max_lt hr₁_lt hr₂_lt) hr
      dsimp [r']; linarith
    exact (div_lt_iff₀ hc_pos).mp hr₂_lt' |>.trans_eq (mul_comm _ _)
  obtain ⟨hinv, hmax⟩ := perturbed_lyapunov_max_bound hr'_pos ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ₀ hδ'
    (fun w hw ↦ hVf w (hsub hw)) (fun w hw ↦ hlow w (hsub hw)) (fun w hw ↦ hup w (hsub hw))
    (fun w hw ↦ hdec w (hsub hw)) (fun w hw ↦ hgrad w (hsub hw)) (fun w hw ↦ he w (hsub hw))
    hz_cont hzd hz₀'
  exact ⟨fun t ht ↦ hsub (hinv t ht), hmax⟩

/-- **Direct equilibrium perturbation bound**: if `zEq` is a perturbed equilibrium satisfying
`G zEq + e zEq = 0` together with the local quadratic Lyapunov bounds, nominal decay, gradient
bound, and perturbation bound `‖e zEq‖ ≤ δ` at `zEq`, then `‖zEq - zStar‖ ≤ (a₄ / a₃) * δ` and
`‖zEq - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ` for any `μ ∈ (0, 1]`. -/
theorem norm_sub_le_of_perturbed_equilibrium {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {V' : E → (E →L[ℝ] ℝ)} {G e : E → E} {zStar zEq : E}
    {a₁ a₂ a₃ a₄ μ δ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hδ : 0 ≤ δ)
    (hlow : a₁ * ‖zEq - zStar‖ ^ 2 ≤ V zEq) (hup : V zEq ≤ a₂ * ‖zEq - zStar‖ ^ 2)
    (hdec : V' zEq (G zEq) ≤ -a₃ * ‖zEq - zStar‖ ^ 2) (hgrad : ‖V' zEq‖ ≤ a₄ * ‖zEq - zStar‖)
    (he : ‖e zEq‖ ≤ δ) (heq : G zEq + e zEq = 0) :
    ‖zEq - zStar‖ ≤ (a₄ / a₃) * δ ∧
      ‖zEq - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ := by
  by_cases h0 : zEq = zStar
  · subst h0
    rw [sub_self, norm_zero]
    exact ⟨by positivity, by positivity⟩
  · have hpos : 0 < ‖zEq - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hsum0 : V' zEq (G zEq) + V' zEq (e zEq) = 0 := by
      rw [← map_add, heq, map_zero]
    have hVe : V' zEq (e zEq) ≤ a₄ * ‖zEq - zStar‖ * δ := by
      calc V' zEq (e zEq) ≤ |V' zEq (e zEq)| := le_abs_self _
        _ = ‖V' zEq (e zEq)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖V' zEq‖ * ‖e zEq‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (a₄ * ‖zEq - zStar‖) * δ := mul_le_mul hgrad he (norm_nonneg _) (by positivity)
    have hsq : a₃ * ‖zEq - zStar‖ ^ 2 ≤ a₄ * ‖zEq - zStar‖ * δ := by linarith [hdec, hsum0, hVe]
    have hsharp : ‖zEq - zStar‖ ≤ (a₄ / a₃) * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha₃]
      have : a₃ * ‖zEq - zStar‖ ≤ a₄ * δ := by nlinarith [hsq, hpos]
      linarith
    have ha12 : a₁ ≤ a₂ := by nlinarith [hlow, hup, sq_pos_of_pos hpos]
    have hsqrt_ge : 1 ≤ Real.sqrt (a₂ / a₁) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div ha₁).mpr ha12)
    have hcoef_le : a₄ / a₃ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) := by
      have h1 : a₄ / a₃ ≤ a₄ / (μ * a₃) := by
        rw [div_le_div_iff₀ ha₃ (mul_pos hμ₀ ha₃)]
        nlinarith [mul_le_mul_of_nonneg_left hμ₁ (mul_pos ha₄ ha₃).le]
      exact h1.trans (le_mul_of_one_le_right (by positivity) hsqrt_ge)
    exact ⟨hsharp, hsharp.trans (mul_le_mul_of_nonneg_right hcoef_le hδ)⟩

end PerturbedLyapunov

/-! ### 2. Coupled Two-Subsystem Small-Gain Quadratic Lyapunov Construction -/

section CoupledSmallGain

section BasicDef

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Explicit weighted quadratic Lyapunov functional
`V(z) = (1 / 2) * (‖z.fst - zStar.fst‖ ^ 2 + θ * ‖z.snd - zStar.snd‖ ^ 2)` on
`WithLp 2 (E₁ × E₂)`. -/
noncomputable def weightedQuadLyapunov (θ : ℝ) (zStar z : WithLp 2 (E₁ × E₂)) : ℝ :=
  (1 / 2 : ℝ) * (‖z.fst - zStar.fst‖ ^ 2 + θ * ‖z.snd - zStar.snd‖ ^ 2)

/-- Definitional equation for `ODE.weightedQuadLyapunov`. -/
lemma weightedQuadLyapunov_def (θ : ℝ) (zStar z : WithLp 2 (E₁ × E₂)) :
    weightedQuadLyapunov θ zStar z =
      (1 / 2 : ℝ) * (‖z.fst - zStar.fst‖ ^ 2 + θ * ‖z.snd - zStar.snd‖ ^ 2) := rfl

/-- `ODE.weightedQuadLyapunov θ zStar` vanishes at `zStar`. -/
@[simp, grind =]
theorem weightedQuadLyapunov_self (θ : ℝ) (zStar : WithLp 2 (E₁ × E₂)) :
    weightedQuadLyapunov θ zStar zStar = 0 := by
  simp [weightedQuadLyapunov_def]

end BasicDef

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Explicit Fréchet derivative of `ODE.weightedQuadLyapunov θ zStar` at `z`, acting by
`v ↦ ⟪z.fst - zStar.fst, v.fst⟫_ℝ + θ * ⟪z.snd - zStar.snd, v.snd⟫_ℝ`. -/
noncomputable def weightedQuadLyapunovFDeriv (θ : ℝ) (zStar z : WithLp 2 (E₁ × E₂)) :
    WithLp 2 (E₁ × E₂) →L[ℝ] ℝ :=
  (innerSL ℝ (z.fst - zStar.fst)).comp (WithLp.fstL 2 ℝ E₁ E₂) +
    θ • ((innerSL ℝ (z.snd - zStar.snd)).comp (WithLp.sndL 2 ℝ E₁ E₂))

/-- Definitional equation for `ODE.weightedQuadLyapunovFDeriv`. -/
lemma weightedQuadLyapunovFDeriv_def (θ : ℝ) (zStar z : WithLp 2 (E₁ × E₂)) :
    weightedQuadLyapunovFDeriv θ zStar z =
      (innerSL ℝ (z.fst - zStar.fst)).comp (WithLp.fstL 2 ℝ E₁ E₂) +
        θ • ((innerSL ℝ (z.snd - zStar.snd)).comp (WithLp.sndL 2 ℝ E₁ E₂)) := rfl

/-- Pointwise evaluation formula for `ODE.weightedQuadLyapunovFDeriv`. -/
@[simp, grind =]
theorem weightedQuadLyapunovFDeriv_apply (θ : ℝ) (zStar z v : WithLp 2 (E₁ × E₂)) :
    weightedQuadLyapunovFDeriv θ zStar z v =
      ⟪z.fst - zStar.fst, v.fst⟫ + θ * ⟪z.snd - zStar.snd, v.snd⟫ := by
  simp [weightedQuadLyapunovFDeriv_def, inner_sub_left]

/-- `ODE.weightedQuadLyapunovFDeriv θ zStar` vanishes at `zStar`. -/
@[simp, grind =]
theorem weightedQuadLyapunovFDeriv_self (θ : ℝ) (zStar : WithLp 2 (E₁ × E₂)) :
    weightedQuadLyapunovFDeriv θ zStar zStar = 0 := by
  ext v; simp

/-- `ODE.weightedQuadLyapunov θ zStar` is globally smooth of any order `n` (in particular `C^∞`). -/
theorem contDiff_weightedQuadLyapunov {n : WithTop ℕ∞} (θ : ℝ) (zStar : WithLp 2 (E₁ × E₂)) :
    ContDiff ℝ n (weightedQuadLyapunov θ zStar) := by
  have h1 : ContDiff ℝ n (fun z : WithLp 2 (E₁ × E₂) ↦ ‖z.fst - zStar.fst‖ ^ 2) :=
    ((WithLp.fstL 2 ℝ E₁ E₂).contDiff.sub contDiff_const).norm_sq ℝ
  have h2 : ContDiff ℝ n (fun z : WithLp 2 (E₁ × E₂) ↦ ‖z.snd - zStar.snd‖ ^ 2) :=
    ((WithLp.sndL 2 ℝ E₁ E₂).contDiff.sub contDiff_const).norm_sq ℝ
  exact contDiff_const.mul (h1.add (contDiff_const.mul h2))

/-- `ODE.weightedQuadLyapunovFDeriv θ zStar z` is the Fréchet derivative of
`ODE.weightedQuadLyapunov θ zStar` at `z`. -/
theorem hasFDerivAt_weightedQuadLyapunov (θ : ℝ) (zStar z : WithLp 2 (E₁ × E₂)) :
    HasFDerivAt (weightedQuadLyapunov θ zStar) (weightedQuadLyapunovFDeriv θ zStar z) z := by
  have h1 : HasFDerivAt (fun w : WithLp 2 (E₁ × E₂) ↦ ‖w.fst - zStar.fst‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (z.fst - zStar.fst)).comp (WithLp.fstL 2 ℝ E₁ E₂))) z := by
    have hlin : HasFDerivAt (fun w : WithLp 2 (E₁ × E₂) ↦ w.fst - zStar.fst)
        (WithLp.fstL 2 ℝ E₁ E₂) z :=
      (WithLp.fstL 2 ℝ E₁ E₂).hasFDerivAt.sub_const zStar.fst
    have hsq := hlin.norm_sq
    convert hsq using 1
    ext v; simp [two_smul]
  have h2 : HasFDerivAt (fun w : WithLp 2 (E₁ × E₂) ↦ ‖w.snd - zStar.snd‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (z.snd - zStar.snd)).comp (WithLp.sndL 2 ℝ E₁ E₂))) z := by
    have hlin : HasFDerivAt (fun w : WithLp 2 (E₁ × E₂) ↦ w.snd - zStar.snd)
        (WithLp.sndL 2 ℝ E₁ E₂) z :=
      (WithLp.sndL 2 ℝ E₁ E₂).hasFDerivAt.sub_const zStar.snd
    have hsq := hlin.norm_sq
    convert hsq using 1
    ext v; simp [two_smul]
  have htot : HasFDerivAt (weightedQuadLyapunov θ zStar)
      ((1 / 2 : ℝ) • ((2 : ℝ) • ((innerSL ℝ (z.fst - zStar.fst)).comp (WithLp.fstL 2 ℝ E₁ E₂)) +
        θ • ((2 : ℝ) • ((innerSL ℝ (z.snd - zStar.snd)).comp (WithLp.sndL 2 ℝ E₁ E₂))))) z :=
    ((h1.add (h2.const_mul θ)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp only [weightedQuadLyapunov_def, Pi.add_apply])
  refine htot.congr_fderiv ?_
  ext v
  simp only [weightedQuadLyapunovFDeriv_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

/-- Quadratic sandwich and linear gradient-norm bounds for `ODE.weightedQuadLyapunov` when
`0 < θ`. -/
theorem weightedQuadLyapunov_bounds {θ : ℝ} (hθ : 0 < θ) (zStar z : WithLp 2 (E₁ × E₂)) :
    ((1 / 2 : ℝ) * min 1 θ) * ‖z - zStar‖ ^ 2 ≤ weightedQuadLyapunov θ zStar z ∧
      weightedQuadLyapunov θ zStar z ≤ ((1 / 2 : ℝ) * max 1 θ) * ‖z - zStar‖ ^ 2 ∧
      ‖weightedQuadLyapunovFDeriv θ zStar z‖ ≤ max 1 θ * ‖z - zStar‖ := by
  have hnorm_sq : ‖z - zStar‖ ^ 2 = ‖z.fst - zStar.fst‖ ^ 2 + ‖z.snd - zStar.snd‖ ^ 2 := by
    simpa [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (z - zStar)
  refine ⟨?_, ?_, ?_⟩
  · rw [weightedQuadLyapunov_def, hnorm_sq]
    have h1 : min 1 θ * ‖z.fst - zStar.fst‖ ^ 2 ≤ 1 * ‖z.fst - zStar.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left 1 θ) (sq_nonneg _)
    have h2 : min 1 θ * ‖z.snd - zStar.snd‖ ^ 2 ≤ θ * ‖z.snd - zStar.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right 1 θ) (sq_nonneg _)
    linarith
  · rw [weightedQuadLyapunov_def, hnorm_sq]
    have h1 : 1 * ‖z.fst - zStar.fst‖ ^ 2 ≤ max 1 θ * ‖z.fst - zStar.fst‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left 1 θ) (sq_nonneg _)
    have h2 : θ * ‖z.snd - zStar.snd‖ ^ 2 ≤ max 1 θ * ‖z.snd - zStar.snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 1 θ) (sq_nonneg _)
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [weightedQuadLyapunovFDeriv_apply, Real.norm_eq_abs]
    have hcs : |⟪z.fst - zStar.fst, v.fst⟫ + θ * ⟪z.snd - zStar.snd, v.snd⟫| ≤
        ‖z.fst - zStar.fst‖ * ‖v.fst‖ + θ * ‖z.snd - zStar.snd‖ * ‖v.snd‖ := by
      calc |⟪z.fst - zStar.fst, v.fst⟫ + θ * ⟪z.snd - zStar.snd, v.snd⟫|
            ≤ |⟪z.fst - zStar.fst, v.fst⟫| + |θ * ⟪z.snd - zStar.snd, v.snd⟫| := abs_add_le _ _
        _ = |⟪z.fst - zStar.fst, v.fst⟫| + θ * |⟪z.snd - zStar.snd, v.snd⟫| := by
            rw [abs_mul, abs_of_pos hθ]
        _ ≤ ‖z.fst - zStar.fst‖ * ‖v.fst‖ + θ * (‖z.snd - zStar.snd‖ * ‖v.snd‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ = ‖z.fst - zStar.fst‖ * ‖v.fst‖ + θ * ‖z.snd - zStar.snd‖ * ‖v.snd‖ := by ring
    refine hcs.trans (le_of_sq_le_sq ?_ (by positivity))
    have hv_sq : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
    have h1 : 1 ≤ max 1 θ := le_max_left 1 θ
    have h2 : θ ≤ max 1 θ := le_max_right 1 θ
    have hsq1 : (‖z.fst - zStar.fst‖ * ‖v.fst‖ + θ * ‖z.snd - zStar.snd‖ * ‖v.snd‖) ^ 2 ≤
        (‖z.fst - zStar.fst‖ ^ 2 + (θ * ‖z.snd - zStar.snd‖) ^ 2) *
          (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z.fst - zStar.fst‖ * ‖v.snd‖ - θ * ‖z.snd - zStar.snd‖ * ‖v.fst‖)]
    have hsq2 : ‖z.fst - zStar.fst‖ ^ 2 + (θ * ‖z.snd - zStar.snd‖) ^ 2 ≤
        (max 1 θ) ^ 2 * ‖z - zStar‖ ^ 2 := by
      rw [hnorm_sq]
      have hθsq : θ ^ 2 ≤ (max 1 θ) ^ 2 := sq_le_sq' (by linarith) h2
      have h1sq : (1 : ℝ) ^ 2 ≤ (max 1 θ) ^ 2 := sq_le_sq' (by linarith) h1
      nlinarith [sq_nonneg ‖z.fst - zStar.fst‖, sq_nonneg ‖z.snd - zStar.snd‖]
    calc (‖z.fst - zStar.fst‖ * ‖v.fst‖ + θ * ‖z.snd - zStar.snd‖ * ‖v.snd‖) ^ 2
          ≤ (‖z.fst - zStar.fst‖ ^ 2 + (θ * ‖z.snd - zStar.snd‖) ^ 2) *
              (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) := hsq1
      _ ≤ ((max 1 θ) ^ 2 * ‖z - zStar‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [← hv_sq]; exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)
      _ = (max 1 θ * ‖z - zStar‖ * ‖v‖) ^ 2 := by ring

/-- **Coupled two-subsystem small-gain quadratic Lyapunov construction**: if two coupled inner
product subsystems satisfy the dissipation inequalities with `ξ₁ > 0`, `ξ₂ > 0`, `b₁ ≥ 0`,
`b₂ ≥ 0`, and the small-gain condition `b₁ * b₂ < ξ₁ * ξ₂` on `S`, then there exist a positive
weight `θ > 0` and positive constants `a₁, a₂, a₃, a₄ > 0` such that
`ODE.weightedQuadLyapunov θ` and `ODE.weightedQuadLyapunovFDeriv θ` form a strict global quadratic
Lyapunov certificate on `S`. -/
theorem exists_weightedQuadLyapunov_smallGain {G : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)}
    {zStar : WithLp 2 (E₁ × E₂)} {S : Set (WithLp 2 (E₁ × E₂))} {ξ₁ ξ₂ b₁ b₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hsg : b₁ * b₂ < ξ₁ * ξ₂)
    (h1 : ∀ z ∈ S, ⟪z.fst - zStar.fst, (G z).fst⟫ ≤
      -ξ₁ * ‖z.fst - zStar.fst‖ ^ 2 + b₁ * ‖z.fst - zStar.fst‖ * ‖z.snd - zStar.snd‖)
    (h2 : ∀ z ∈ S, ⟪z.snd - zStar.snd, (G z).snd⟫ ≤
      -ξ₂ * ‖z.snd - zStar.snd‖ ^ 2 + b₂ * ‖z.snd - zStar.snd‖ * ‖z.fst - zStar.fst‖) :
    ∃ (θ a₁ a₂ a₃ a₄ : ℝ), 0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      (∀ z, HasFDerivAt (weightedQuadLyapunov θ zStar)
        (weightedQuadLyapunovFDeriv θ zStar z) z) ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ weightedQuadLyapunov θ zStar z) ∧
      (∀ z, weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ S, weightedQuadLyapunovFDeriv θ zStar z (G z) ≤ -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖) := by
  let θ : ℝ :=
    if 0 < b₂ then (if 0 < b₁ then b₁ / b₂ else ξ₁ * ξ₂ / (2 * b₂ ^ 2))
    else (if 0 < b₁ then 2 * b₁ ^ 2 / (ξ₁ * ξ₂) else 1)
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    split_ifs <;> positivity
  have hdisc : (b₁ + θ * b₂) ^ 2 < 4 * θ * ξ₁ * ξ₂ := by
    dsimp [θ]
    split_ifs with h2p h1p h1p'
    · have heq : b₁ + b₁ / b₂ * b₂ = 2 * b₁ := by field_simp [h2p.ne']; ring
      rw [heq]
      have hmul : b₁ * b₂ < ξ₁ * ξ₂ := hsg
      have h4 : 4 * b₁ ^ 2 * b₂ < 4 * b₁ * ξ₁ * ξ₂ := by nlinarith [h1p]
      have hdiv := (lt_div_iff₀ h2p).mpr h4
      calc (2 * b₁) ^ 2 = 4 * b₁ ^ 2 := by ring
        _ < 4 * b₁ * ξ₁ * ξ₂ / b₂ := hdiv
        _ = 4 * (b₁ / b₂) * ξ₁ * ξ₂ := by ring
    · have hb₁0 : b₁ = 0 := le_antisymm (not_lt.mp h1p) hb₁
      rw [hb₁0, zero_add]
      have hnum : (ξ₁ * ξ₂ / (2 * b₂ ^ 2) * b₂) ^ 2 = (ξ₁ * ξ₂) ^ 2 / (4 * b₂ ^ 2) := by
        field_simp [h2p.ne']; ring
      have hrhs : 4 * (ξ₁ * ξ₂ / (2 * b₂ ^ 2)) * ξ₁ * ξ₂ = 2 * (ξ₁ * ξ₂) ^ 2 / b₂ ^ 2 := by
        field_simp [h2p.ne']; ring
      rw [hnum, hrhs]
      have hpos : 0 < (ξ₁ * ξ₂) ^ 2 / b₂ ^ 2 := by positivity
      have hrhs2 : 2 * (ξ₁ * ξ₂) ^ 2 / b₂ ^ 2 = 2 * ((ξ₁ * ξ₂) ^ 2 / b₂ ^ 2) := by ring
      have hdiv4 : (ξ₁ * ξ₂) ^ 2 / (4 * b₂ ^ 2) = ((ξ₁ * ξ₂) ^ 2 / b₂ ^ 2) / 4 := by ring
      linarith
    · have hb₂0 : b₂ = 0 := le_antisymm (not_lt.mp h2p) hb₂
      rw [hb₂0, mul_zero, add_zero]
      have hrhs : 4 * (2 * b₁ ^ 2 / (ξ₁ * ξ₂)) * ξ₁ * ξ₂ = 8 * b₁ ^ 2 := by
        field_simp [hξ₁.ne', hξ₂.ne']; ring
      rw [hrhs]; nlinarith [sq_pos_of_pos h1p']
    · have hb₁0 : b₁ = 0 := le_antisymm (not_lt.mp h1p') hb₁
      have hb₂0 : b₂ = 0 := le_antisymm (not_lt.mp h2p) hb₂
      rw [hb₁0, hb₂0]; norm_num; positivity
  let A : ℝ := ξ₁
  let B : ℝ := b₁ + θ * b₂
  let C : ℝ := θ * ξ₂
  have hA_pos : 0 < A := hξ₁
  have hC_pos : 0 < C := mul_pos hθ_pos hξ₂
  have hΔ_pos : 0 < 4 * A * C - B ^ 2 := by
    have : 4 * A * C = 4 * θ * ξ₁ * ξ₂ := by dsimp [A, C]; ring
    linarith [hdisc]
  let a₁ : ℝ := (1 / 2 : ℝ) * min 1 θ
  let a₂ : ℝ := (1 / 2 : ℝ) * max 1 θ
  let a₃ : ℝ := (4 * A * C - B ^ 2) / (4 * (A + C))
  let a₄ : ℝ := max 1 θ
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; positivity
  have ha₂_pos : 0 < a₂ := by dsimp [a₂]; positivity
  have ha₃_pos : 0 < a₃ := by dsimp [a₃]; positivity
  have ha₄_pos : 0 < a₄ := by dsimp [a₄]; positivity
  refine ⟨θ, a₁, a₂, a₃, a₄, hθ_pos, ha₁_pos, ha₂_pos, ha₃_pos, ha₄_pos,
    fun z ↦ hasFDerivAt_weightedQuadLyapunov θ zStar z,
    fun z ↦ (weightedQuadLyapunov_bounds hθ_pos zStar z).1,
    fun z ↦ (weightedQuadLyapunov_bounds hθ_pos zStar z).2.1,
    fun z hz ↦ ?_,
    fun z ↦ (weightedQuadLyapunov_bounds hθ_pos zStar z).2.2⟩
  have hnorm_sq : ‖z - zStar‖ ^ 2 = ‖z.fst - zStar.fst‖ ^ 2 + ‖z.snd - zStar.snd‖ ^ 2 := by
    simpa [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (z - zStar)
  let u : ℝ := ‖z.fst - zStar.fst‖
  let w : ℝ := ‖z.snd - zStar.snd‖
  have hAa₃ : 0 < A - a₃ := by
    have heq : A - a₃ = (4 * A ^ 2 + B ^ 2) / (4 * (A + C)) := by
      dsimp [a₃]; field_simp [(by positivity : (4 * (A + C) : ℝ) ≠ 0)]; ring
    rw [heq]; positivity
  have hquad : a₃ * (u ^ 2 + w ^ 2) ≤ A * u ^ 2 - B * u * w + C * w ^ 2 := by
    have h4AC : 4 * (A - a₃) * (C - a₃) - B ^ 2 = 4 * a₃ ^ 2 := by
      have hmul : 4 * (A + C) * a₃ = 4 * A * C - B ^ 2 := by
        dsimp [a₃]; field_simp [(by positivity : (4 * (A + C) : ℝ) ≠ 0)]
      nlinarith
    have hident : A * u ^ 2 - B * u * w + C * w ^ 2 - a₃ * (u ^ 2 + w ^ 2) =
        (A - a₃) * (u - B / (2 * (A - a₃)) * w) ^ 2 + (a₃ ^ 2 / (A - a₃)) * w ^ 2 := by
      have hne : (A - a₃) ≠ 0 := hAa₃.ne'
      field_simp [hne]
      nlinarith [h4AC]
    have hnn : 0 ≤ (A - a₃) * (u - B / (2 * (A - a₃)) * w) ^ 2 + (a₃ ^ 2 / (A - a₃)) * w ^ 2 := by
      positivity
    linarith
  rw [weightedQuadLyapunovFDeriv_apply, hnorm_sq]
  have h1z := h1 z hz
  have h2z := mul_le_mul_of_nonneg_left (h2 z hz) hθ_pos.le
  dsimp [A, B, C, u, w] at hquad ⊢
  linarith

/-- **Global exponential convergence of coupled small-gain subsystems**: any forward solution
`z : ℝ → WithLp 2 (E₁ × E₂)` remaining in `S` under the small-gain dissipation inequalities
decays exponentially to `zStar` with explicit Lyapunov constants `C = Real.sqrt (a₂ / a₁)` and
`ω = a₃ / (2 * a₂)`. -/
theorem exp_decay_of_coupled_smallGain {G : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)}
    {zStar : WithLp 2 (E₁ × E₂)} {S : Set (WithLp 2 (E₁ × E₂))} {z : ℝ → WithLp 2 (E₁ × E₂)}
    {t₀ ξ₁ ξ₂ b₁ b₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hsg : b₁ * b₂ < ξ₁ * ξ₂)
    (h1 : ∀ w ∈ S, ⟪w.fst - zStar.fst, (G w).fst⟫ ≤
      -ξ₁ * ‖w.fst - zStar.fst‖ ^ 2 + b₁ * ‖w.fst - zStar.fst‖ * ‖w.snd - zStar.snd‖)
    (h2 : ∀ w ∈ S, ⟪w.snd - zStar.snd, (G w).snd⟫ ≤
      -ξ₂ * ‖w.snd - zStar.snd‖ ^ 2 + b₂ * ‖w.snd - zStar.snd‖ * ‖w.fst - zStar.fst‖)
    (hz_cont : ContinuousOn z (Ici t₀))
    (hz_mem : ∀ t ≥ t₀, z t ∈ S)
    (hzd : ∀ t ≥ t₀, HasDerivWithinAt z (G (z t)) (Ici t) t) :
    ∃ (a₁ a₂ a₃ : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      ∀ t ≥ t₀, ‖z t - zStar‖ ≤
        Real.sqrt (a₂ / a₁) * Real.exp (-(a₃ / (2 * a₂)) * (t - t₀)) * ‖z t₀ - zStar‖ := by
  obtain ⟨θ, a₁, a₂, a₃, _, _, ha₁, ha₂, ha₃, _, hVf, hlow, hup, hdec, _⟩ :=
    exists_weightedQuadLyapunov_smallGain hξ₁ hξ₂ hb₁ hb₂ hsg h1 h2
  refine ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, fun t ht ↦ ?_⟩
  have hV_cont : ContinuousOn (weightedQuadLyapunov θ zStar ∘ z) (Ici t₀) := fun s hs ↦
    (hVf (z s)).continuousAt.continuousWithinAt.comp (hz_cont s hs) (fun _ _ ↦ Set.mem_univ _)
  have hV_deriv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (weightedQuadLyapunov θ zStar ∘ z)
        (weightedQuadLyapunovFDeriv θ zStar (z s) (G (z s))) (Ici s) s := fun s hs ↦
    (hVf (z s)).comp_hasDerivWithinAt s (hzd s hs)
  have hq := (quadraticLyapunov_exp_decay (p := fun s ↦ z s - zStar)
    (V := weightedQuadLyapunov θ zStar ∘ z)
    (V' := fun s ↦ weightedQuadLyapunovFDeriv θ zStar (z s) (G (z s)))
    ha₁ ha₂ ha₃.le hV_cont hV_deriv (fun s _ ↦ hlow (z s)) (fun s _ ↦ hup (z s))
    (fun s hs ↦ hdec (z s) (hz_mem s hs)) ht).2
  exact hq.trans_eq (by ring)

end CoupledSmallGain

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Scalar perturbed linear decay witnesses**: on `ℝ` with `G x = -x`, `e x = δ = 1 / 4`,
`V x = x ^ 2`, `zStar = 0`, `r = 2`, `a₁ = a₂ = 1`, `a₃ = a₄ = 2`, `μ = 1 / 2`:
1. the trajectory `z t = (3 / 4) * exp (-t) + 1 / 4` satisfies
   `ODE.perturbed_lyapunov_ultimate_bound` with strictly positive entry time `0 < T`, forward
   invariance in `[-2, 2]`, exponential decay on `[0, T)`, and ultimate bound `|z t| ≤ 1 / 2` on
   `[T, ∞)`;
2. the perturbed equilibrium `zEq = 1 / 4` satisfies `G zEq + e zEq = 0` and attains exact
   equality `‖zEq - 0‖ = (a₄ / a₃) * δ` in `ODE.norm_sub_le_of_perturbed_equilibrium`;
3. the trajectory `z₀ t = (1 / 4) * (1 - exp (-t))` starting at `z₀ 0 = 0` forces `T = 0` as the
   unique valid entry time (no `T > 0` can satisfy the exponential-decay clause on `[0, T)`);
4. when `δ = 0`, `z t = exp (-t)` has no finite entry time `T ≥ 0` into the radius-`0` ball,
   showing that `0 < δ` is necessary for a finite entry time. -/
theorem scalar_perturbed_linear_ultimate_bound_witness :
    (∃ T > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), (3 / 4 : ℝ) * Real.exp (-t) + 1 / 4 ∈ Metric.closedBall (0 : ℝ) 2) ∧
      (∀ t, 0 ≤ t → t < T →
        ‖((3 / 4 : ℝ) * Real.exp (-t) + 1 / 4) - 0‖ ≤
          Real.sqrt (1 / 1) * Real.exp (-((1 - 1 / 2) * 2 / (2 * 1)) * (t - 0)) *
            ‖(1 : ℝ) - 0‖) ∧
      (∀ t, T ≤ t → ‖((3 / 4 : ℝ) * Real.exp (-t) + 1 / 4) - 0‖ ≤ (2 / ((1 / 2) * 2)) *
        Real.sqrt (1 / 1) * (1 / 4))) ∧
    ((-(1 / 4 : ℝ) + 1 / 4 = 0) ∧ ‖(1 / 4 : ℝ) - 0‖ = (2 / 2 : ℝ) * (1 / 4)) ∧
    (∀ T > (0 : ℝ), ¬ ∀ t, (0 : ℝ) ≤ t → t < T →
      ‖(1 / 4 : ℝ) * (1 - Real.exp (-t)) - 0‖ ≤
        Real.sqrt (1 / 1) * Real.exp (-((1 - 1 / 2) * 2 / (2 * 1)) * (t - 0)) *
          ‖(1 / 4 : ℝ) * (1 - Real.exp (-0)) - 0‖) ∧
    (¬ ∃ T ≥ (0 : ℝ), ∀ t ≥ T, ‖Real.exp (-t) - 0‖ ≤ 0) := by
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  let V' : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
  let G : ℝ → ℝ := fun x ↦ -x
  let e : ℝ → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let z : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * Real.exp (-t) + 1 / 4
  have hVf : ∀ w ∈ Metric.closedBall (0 : ℝ) 2, HasFDerivAt V (V' w) w := fun w _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * w) w := by
      have hp := (hasDerivAt_id w).fun_pow 2
      simpa using hp
    have hfd : HasFDerivAt V (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * w)) w :=
      hd.hasFDerivAt
    exact hfd.congr_fderiv (by ext; simp [V', mul_comm])
  have hzd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt z (G (z t) + e (z t)) (Ici t) t := fun t _ ↦ by
    have hd : HasDerivAt z (-(3 / 4 : ℝ) * Real.exp (-t)) t := by
      have h1 := (((hasDerivAt_id t).neg.exp).const_mul (3 / 4 : ℝ)).add_const (1 / 4 : ℝ)
      exact h1.congr_deriv (by simp)
    exact (hd.congr_deriv (by dsimp [G, e, z]; ring)).hasDerivWithinAt
  have hcont : ContinuousOn z (Ici 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).add
      continuous_const).continuousOn
  obtain ⟨hinv, T, _, hTpos, hbef, haft⟩ := perturbed_lyapunov_ultimate_bound
    (V := V) (V' := V') (G := G) (e := e) (z := z) (zStar := (0 : ℝ)) (t₀ := 0) (r := 2)
    (a₁ := 1) (a₂ := 1) (a₃ := 2) (a₄ := 2) (μ := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hVf (fun w _ ↦ by simp [V]) (fun w _ ↦ by simp [V])
    (fun w _ ↦ by dsimp [V', G]; simp; nlinarith)
    (fun w _ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp [V', mul_assoc])
    (fun _ _ ↦ by norm_num [e]) hcont hzd (by norm_num [z])
  have hT_gt : 0 < T := hTpos (by norm_num [V, z])
  have hz0_eq : z 0 = 1 := by norm_num [z]
  refine ⟨⟨T, hT_gt, hinv, fun t ht hlt ↦ ?_, fun t ht ↦ ?_⟩,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hb := hbef t ht (by linarith)
    rw [hz0_eq] at hb
    exact hb
  · simpa [z] using haft t (by linarith)
  · intro T' hT' hdecay
    have hmid := hdecay (T' / 2) (by linarith) (by linarith)
    have hzero : ‖(1 / 4 : ℝ) * (1 - Real.exp (-0)) - 0‖ = 0 := by simp
    rw [hzero, mul_zero] at hmid
    have hpos : 0 < (1 / 4 : ℝ) * (1 - Real.exp (-(T' / 2))) := by
      have : Real.exp (-(T' / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hnorm : ‖(1 / 4 : ℝ) * (1 - Real.exp (-(T' / 2)))‖ =
        (1 / 4 : ℝ) * (1 - Real.exp (-(T' / 2))) := Real.norm_of_nonneg hpos.le
    rw [sub_zero, hnorm] at hmid
    linarith
  · rintro ⟨T', hT', hbd⟩
    have h0 := hbd T' le_rfl
    rw [sub_zero, Real.norm_of_nonneg (Real.exp_pos _).le] at h0
    linarith [Real.exp_pos (-T')]

/-- **Coupled two-subsystem small-gain witnesses**: on `WithLp 2 (ℝ × ℝ)`:
1. when `ξ₁ = ξ₂ = 2` and `b₁ = b₂ = 1` (`b₁ * b₂ = 1 < 4 = ξ₁ * ξ₂`), the linear coupled system
   `G (x, y) = (-2 x + y, x - 2 y)` admits the nontrivial trajectory
   `z t = toLp 2 (exp (-t), exp (-t))` with global exponential decay certified by
   `ODE.exp_decay_of_coupled_smallGain`;
2. when `ξ₁ = ξ₂ = 1` and `b₁ = b₂ = 2` (`b₁ * b₂ = 4 > 1 = ξ₁ * ξ₂`), `G (x, y) = (-x + 2 y,
   2 x - y)` satisfies the subsystem dissipation inequalities with `z t = toLp 2 (exp t, exp t)`
   solving `z' = G (z t)`, yet fails exponential decay for every `C > 0` and `ω > 0`. -/
theorem coupled_smallGain_witness :
    (∃ (G : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) (z : ℝ → WithLp 2 (ℝ × ℝ))
      (a₁ a₂ a₃ : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ z 0 ≠ 0 ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (G (z t)) (Ici t) t) ∧
      ∀ t ≥ (0 : ℝ), ‖z t‖ ≤
        Real.sqrt (a₂ / a₁) * Real.exp (-(a₃ / (2 * a₂)) * t) * ‖z 0‖) ∧
    (∃ (G : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) (z : ℝ → WithLp 2 (ℝ × ℝ)),
      (∀ w, ⟪w.fst, (G w).fst⟫ ≤ -1 * ‖w.fst‖ ^ 2 + 2 * ‖w.fst‖ * ‖w.snd‖) ∧
      (∀ w, ⟪w.snd, (G w).snd⟫ ≤ -1 * ‖w.snd‖ ^ 2 + 2 * ‖w.snd‖ * ‖w.fst‖) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt z (G (z t)) (Ici t) t) ∧
      ∀ C ω : ℝ, 0 < C → 0 < ω → ¬ ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ C * Real.exp (-ω * t) * ‖z 0‖) := by
  refine ⟨?_, ?_⟩
  · let G : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      fun w ↦ WithLp.toLp 2 (-2 * w.fst + w.snd, w.fst - 2 * w.snd)
    let z : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (Real.exp (-t), Real.exp (-t))
    have hz_deriv_all : ∀ t : ℝ, HasDerivAt z (G (z t)) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hpair : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s), Real.exp (-s)))
          (-Real.exp (-t), -Real.exp (-t)) t := hd1.prodMk hd1
      have hto : HasDerivAt z (WithLp.toLp 2 (-Real.exp (-t), -Real.exp (-t))) t :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpair
      exact hto.congr_deriv (by
        apply WithLp.ofLp_injective 2
        ext <;> simp [G, z] <;> ring)
    have hzd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt z (G (z t)) (Ici t) t := fun t _ ↦
      (hz_deriv_all t).hasDerivWithinAt
    have hz_cont : ContinuousOn z (Ici 0) := fun t _ ↦
      (hz_deriv_all t).continuousAt.continuousWithinAt
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hdec⟩ := exp_decay_of_coupled_smallGain
      (G := G) (zStar := (0 : WithLp 2 (ℝ × ℝ))) (S := Set.univ) (z := z) (t₀ := 0)
      (ξ₁ := 2) (ξ₂ := 2) (b₁ := 1) (b₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun w _ ↦ by
        simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, G, WithLp.toLp_fst]
        rw [sq_abs]
        have hxy : w.fst * w.snd ≤ |w.fst| * |w.snd| := by
          simpa [abs_mul] using le_abs_self (w.fst * w.snd)
        nlinarith)
      (fun w _ ↦ by
        simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, RCLike.inner_apply, conj_trivial,
          Real.norm_eq_abs, G, WithLp.toLp_snd]
        rw [sq_abs]
        have hxy : w.snd * w.fst ≤ |w.snd| * |w.fst| := by
          simpa [abs_mul] using le_abs_self (w.snd * w.fst)
        nlinarith)
      hz_cont (fun _ _ ↦ Set.mem_univ _) hzd
    have hz0 : z 0 ≠ 0 := fun h ↦ by
      have := congrArg WithLp.fst h
      simp [z] at this
    exact ⟨G, z, a₁, a₂, a₃, ha₁, ha₂, ha₃, hz0, hzd, fun t ht ↦ by simpa using hdec t ht⟩
  · let G : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      fun w ↦ WithLp.toLp 2 (-w.fst + 2 * w.snd, 2 * w.fst - w.snd)
    let z : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (Real.exp t, Real.exp t)
    have hzd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt z (G (z t)) (Ici t) t := fun t _ ↦ by
      have hd1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have hpair : HasDerivAt (fun s : ℝ ↦ (Real.exp s, Real.exp s)) (Real.exp t, Real.exp t) t :=
        hd1.prodMk hd1
      have hto : HasDerivAt z (WithLp.toLp 2 (Real.exp t, Real.exp t)) t :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpair
      exact (hto.congr_deriv (by
        apply WithLp.ofLp_injective 2
        ext <;> simp [G, z] <;> ring)).hasDerivWithinAt
    refine ⟨G, z, fun w ↦ ?_, fun w ↦ ?_, hzd, fun C ω hC hω hbd ↦ ?_⟩
    · simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, G, WithLp.toLp_fst]
      rw [sq_abs]
      have hxy : w.fst * w.snd ≤ |w.fst| * |w.snd| := by
        simpa [abs_mul] using le_abs_self (w.fst * w.snd)
      nlinarith
    · simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, G, WithLp.toLp_snd]
      rw [sq_abs]
      have hxy : w.snd * w.fst ≤ |w.snd| * |w.fst| := by
        simpa [abs_mul] using le_abs_self (w.snd * w.fst)
      nlinarith
    · have hnorm_z : ∀ t : ℝ, ‖z t‖ = Real.sqrt 2 * Real.exp t := fun t ↦ by
        have hsq : ‖z t‖ ^ 2 = (Real.sqrt 2 * Real.exp t) ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
          simp [z, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      let t : ℝ := max 0 (Real.log (C + 1))
      have ht0 : 0 ≤ t := le_max_left _ _
      have hbt := hbd t ht0
      rw [hnorm_z t, hnorm_z 0, Real.exp_zero, mul_one] at hbt
      have hexp_le : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hC_lt : C < Real.exp t := by
        have h1 : Real.log (C + 1) ≤ t := le_max_right _ _
        have h2 : C + 1 ≤ Real.exp t := by
          simpa [Real.exp_log (by linarith : 0 < C + 1)] using Real.exp_le_exp.mpr h1
        linarith
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hexp_le hC.le]

end Witnesses

end ODE
