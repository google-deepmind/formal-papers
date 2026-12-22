module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Dynamics.Flow.PoincareSection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Compact Sublevel Invariance, Coupled Dissipation, and Autonomous LaSalle Convergence

This module provides local Lyapunov sublevel invariance, right-derivative monotonicity,
coupled projection convergence from dissipation bounds, and local autonomous LaSalle
invariance principles on real normed and proper pseudometric spaces in `PaperLib.Dynamics`, reusing
`PaperLib.Analysis.ODE.LyapunovComparison` and `PaperLib.Dynamics.Flow.PoincareSection`.

1. **Local sublevel sets**: localized $\overline{B}(z^*, r) \cap \{z \mid L(z) \le \varepsilon\}$,
   membership/monotonicity API, closedness, and compactness under `[ProperSpace E]`.
2. **Right-derivative monotonicity and forward invariance**: `AntitoneOn` on `[a, b]` and
   `[a, ∞)` via `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc`, forward invariance under
   strict sphere separation, and open neighborhoods inside compact invariant local sublevels.
3. **Coupled projection convergence from dissipation**: zero-dissipation limit points and
   $e(t) \to y^*$ for Lipschitz or bounded right-derivative curves in compact $K$ coupled to
   bounded-below scalar $V$ with $D^+ V(t) \le -H(e(t))$.
4. **Local autonomous LaSalle invariance principle**: convergence $z(t) \to z^*$ in compact $M$
   for $\dot{z} = F(z)$ with antitone $L \circ z$ (with or without explicit shift sequence
   $\tau_k \to +\infty$), plus a `Metric.infDist` equilibrium-set corollary.

## Main declarations

* `PaperLib.Dynamics.localSublevelSet`, `PaperLib.Dynamics.localSublevelSet_def`,
  `PaperLib.Dynamics.mem_localSublevelSet_iff`,
  `PaperLib.Dynamics.localSublevelSet_subset_closedBall`,
  `PaperLib.Dynamics.isClosed_localSublevelSet`, `PaperLib.Dynamics.isCompact_localSublevelSet`.
* `PaperLib.Dynamics.antitoneOn_Icc_of_hasDerivWithinAt_nonpos`,
  `PaperLib.Dynamics.antitoneOn_Ici_of_hasDerivWithinAt_nonpos`,
  `PaperLib.Dynamics.localSublevel_forwardInvariant`,
  `PaperLib.Dynamics.exists_local_invariant_sublevel`.
* `PaperLib.Dynamics.eq_zero_of_hasDerivWithinAt_right_le_neg`,
  `PaperLib.Dynamics.tendsto_proj_of_dissipation`,
  `PaperLib.Dynamics.tendsto_of_bounded_deriv_dissipation`.
* `PaperLib.Dynamics.tendsto_of_local_lasalle_with_limit`,
  `PaperLib.Dynamics.tendsto_of_local_lasalle`,
  `PaperLib.Dynamics.tendsto_infDist_zero_of_tendsto`.

## References

* Seung-Yeal Ha, Hansol Park, *Emergent behaviors in group ring flocks*, arXiv:2011.07717 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace PaperLib.Dynamics

/-! ### 1. Local sublevel sets -/

section LocalSublevelSet

variable {E : Type*} [PseudoMetricSpace E]

/-- Localized Lyapunov sublevel set $\overline{B}(z^*, r) \cap \{z \mid L(z) \le \varepsilon\}$. -/
@[expose] def localSublevelSet (zStar : E) (L : E → ℝ) (r ε : ℝ) : Set E :=
  Metric.closedBall zStar r ∩ {z : E | L z ≤ ε}

/-- Definitional equality for `PaperLib.Dynamics.localSublevelSet`. -/
lemma localSublevelSet_def (zStar : E) (L : E → ℝ) (r ε : ℝ) :
    localSublevelSet zStar L r ε = Metric.closedBall zStar r ∩ {z : E | L z ≤ ε} := rfl

/-- Membership characterization for `PaperLib.Dynamics.localSublevelSet`. -/
@[simp, grind =]
theorem mem_localSublevelSet_iff {zStar : E} {L : E → ℝ} {r ε : ℝ} {z : E} :
    z ∈ localSublevelSet zStar L r ε ↔ dist z zStar ≤ r ∧ L z ≤ ε := Iff.rfl

/-- Every local sublevel set is contained in `Metric.closedBall zStar r`. -/
theorem localSublevelSet_subset_closedBall {zStar : E} {L : E → ℝ} {r ε : ℝ} :
    localSublevelSet zStar L r ε ⊆ Metric.closedBall zStar r := inter_subset_left

/-- `zStar ∈ localSublevelSet zStar L r ε` whenever `0 ≤ r` and `L zStar ≤ ε`. -/
theorem mem_localSublevelSet_self {zStar : E} {L : E → ℝ} {r ε : ℝ}
    (hr : 0 ≤ r) (hL : L zStar ≤ ε) : zStar ∈ localSublevelSet zStar L r ε :=
  ⟨Metric.mem_closedBall_self hr, hL⟩

/-- Monotonicity of `localSublevelSet` in radius `r` and level `ε`. -/
theorem localSublevelSet_mono {zStar : E} {L : E → ℝ} {r₁ r₂ ε₁ ε₂ : ℝ}
    (hr : r₁ ≤ r₂) (hε : ε₁ ≤ ε₂) :
    localSublevelSet zStar L r₁ ε₁ ⊆ localSublevelSet zStar L r₂ ε₂ :=
  fun _ hz ↦ mem_localSublevelSet_iff.mpr
    ⟨(mem_localSublevelSet_iff.mp hz).1.trans hr, (mem_localSublevelSet_iff.mp hz).2.trans hε⟩

/-- When `L` is continuous on `Metric.closedBall zStar r`, the local sublevel set is closed. -/
theorem isClosed_localSublevelSet {zStar : E} {L : E → ℝ} {r ε : ℝ}
    (hL : ContinuousOn L (Metric.closedBall zStar r)) : IsClosed (localSublevelSet zStar L r ε) :=
  hL.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic

/-- In a proper pseudometric space, if `L` is continuous on `Metric.closedBall zStar r`, then
`localSublevelSet zStar L r ε` is compact. -/
theorem isCompact_localSublevelSet [ProperSpace E] {zStar : E} {L : E → ℝ} {r ε : ℝ}
    (hL : ContinuousOn L (Metric.closedBall zStar r)) : IsCompact (localSublevelSet zStar L r ε) :=
  (isCompact_closedBall zStar r).of_isClosed_subset
    (isClosed_localSublevelSet hL) localSublevelSet_subset_closedBall

end LocalSublevelSet

/-! ### 2. Right-derivative monotonicity and local forward invariance -/

section RightDerivMonotonicity

/-- If `g` is continuous on `[a, b]` and has nonpositive right-hand derivative `g' s ≤ 0` on
`[a, b)`, then `g` is antitone on `[a, b]`. -/
theorem antitoneOn_Icc_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hgd : ∀ s ∈ Ico a b, HasDerivWithinAt g (g' s) (Ici s) s)
    (hnonpos : ∀ s ∈ Ico a b, g' s ≤ 0) : AntitoneOn g (Icc a b) := fun s hs t ht hst ↦ by
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hg.mono (Icc_subset_Icc hs.1 ht.2))
    (fun r hr ↦ hgd r ⟨hs.1.trans hr.1, hr.2.trans_le ht.2⟩)
    (fun r hr ↦ by simpa using hnonpos r ⟨hs.1.trans hr.1, hr.2.trans_le ht.2⟩) ⟨hst, le_rfl⟩

/-- If `g` is continuous on `[a, ∞)` and has nonpositive right-hand derivative `g' s ≤ 0` on
`[a, ∞)`, then `g` is antitone on `[a, ∞)`. -/
theorem antitoneOn_Ici_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousOn g (Ici a))
    (hgd : ∀ s ∈ Ici a, HasDerivWithinAt g (g' s) (Ici s) s)
    (hnonpos : ∀ s ∈ Ici a, g' s ≤ 0) : AntitoneOn g (Ici a) := fun s hs _ _ hst ↦ by
  simpa using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hg.mono (fun _ hr ↦ hs.trans hr)) (fun r hr ↦ hgd r (hs.trans hr))
    (fun r hr ↦ by simpa using hnonpos r (hs.trans hr)) hst

end RightDerivMonotonicity

section LocalForwardInvariance

variable {E : Type*} [PseudoMetricSpace E]

/-- **Local compact sublevel forward invariance**: if `L` is continuous on `closedBall zStar r`,
strictly exceeds `ε` on `sphere zStar r`, `z` is continuous on `[0, ∞)` with
`z 0 ∈ localSublevelSet zStar L r ε`, and `L ∘ z` has a nonpositive right-hand derivative whenever
`t ≥ 0` and `z t ∈ ball zStar r`, then `z t ∈ ball zStar r` and `L (z t) ≤ ε` for all `t ≥ 0`,
and `L ∘ z` is antitone on `[0, ∞)`. -/
theorem localSublevel_forwardInvariant {zStar : E} {L : E → ℝ} {r ε : ℝ} {z : ℝ → E}
    (hL : ContinuousOn L (Metric.closedBall zStar r))
    (hsphere : ∀ p ∈ Metric.sphere zStar r, ε < L p)
    (hz_cont : ContinuousOn z (Ici 0)) (hz0 : z 0 ∈ localSublevelSet zStar L r ε)
    (hdec : ∀ t ≥ 0, z t ∈ Metric.ball zStar r →
      ∃ dL ≤ 0, HasDerivWithinAt (L ∘ z) dL (Ici t) t) :
    (∀ t ≥ 0, z t ∈ Metric.ball zStar r ∧ L (z t) ≤ ε) ∧ AntitoneOn (L ∘ z) (Ici 0) := by
  classical
  have hz0_lt : dist (z 0) zStar < r := (Metric.mem_closedBall.mp hz0.1).lt_or_eq.elim id fun heq ↦
    (not_lt_of_ge hz0.2 (hsphere (z 0) (Metric.mem_sphere.mpr heq))).elim
  have hball : ∀ t ≥ 0, z t ∈ Metric.ball zStar r := fun t ht ↦ by
    by_contra hnot
    have hrt : r ≤ dist (z t) zStar := not_lt.mp (by simpa only [Metric.mem_ball] using hnot)
    let S : Set ℝ := {s ∈ Icc 0 t | r ≤ dist (z s) zStar}
    have hdist_cont : ContinuousOn (fun s ↦ dist (z s) zStar) (Icc 0 t) :=
      (continuous_id.dist continuous_const).comp_continuousOn (hz_cont.mono Icc_subset_Ici_self)
    have hS_closed : IsClosed S :=
      hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hrt⟩ hS_bdd
    have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
    have hlt_ball : ∀ s ∈ Ico 0 tstar, z s ∈ Metric.ball zStar r := fun s hs ↦ by
      by_contra hge
      exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩,
        not_lt.mp (by simpa only [Metric.mem_ball] using hge)⟩)
    have hdist_le : dist (z tstar) zStar ≤ r := by
      have hcwa : ContinuousWithinAt (fun s ↦ dist (z s) zStar) (Ico 0 tstar) tstar :=
        (hdist_cont tstar hmem.1).mono fun _ hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact le_of_tendsto hcwa
        (eventually_nhdsWithin_of_forall fun s hs ↦ (Metric.mem_ball.mp (hlt_ball s hs)).le)
    have hclosed_map : MapsTo z (Icc 0 tstar) (Metric.closedBall zStar r) := fun s hs ↦
      hs.2.lt_or_eq.elim (fun hlt ↦ Metric.ball_subset_closedBall (hlt_ball s ⟨hs.1, hlt⟩))
        fun heq ↦ heq ▸ Metric.mem_closedBall.mpr hdist_le
    let g' : ℝ → ℝ := fun s ↦
      if hs : s ∈ Ico 0 tstar then (hdec s hs.1 (hlt_ball s hs)).choose else 0
    have hanti_sub : AntitoneOn (L ∘ z) (Icc 0 tstar) :=
      antitoneOn_Icc_of_hasDerivWithinAt_nonpos (g' := g')
        (hL.comp (hz_cont.mono fun _ hs ↦ hs.1) hclosed_map)
        (fun s hs ↦ by
          simpa only [g', hs, ↓reduceDIte] using (hdec s hs.1 (hlt_ball s hs)).choose_spec.2)
        (fun s hs ↦ by
          simpa only [g', hs, ↓reduceDIte] using (hdec s hs.1 (hlt_ball s hs)).choose_spec.1)
    exact not_lt_of_ge
      ((hanti_sub (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos.le).trans hz0.2)
      (hsphere (z tstar) (Metric.mem_sphere.mpr (le_antisymm hdist_le hmem.2)))
  let g' : ℝ → ℝ := fun s ↦ if hs : 0 ≤ s then (hdec s hs (hball s hs)).choose else 0
  have hanti : AntitoneOn (L ∘ z) (Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos (g' := g')
      (hL.comp hz_cont fun s hs ↦ Metric.ball_subset_closedBall (hball s hs))
      (fun s hs ↦ by
        simpa only [g', mem_Ici.mp hs, ↓reduceDIte] using (hdec s hs (hball s hs)).choose_spec.2)
      (fun s hs ↦ by
        simpa only [g', mem_Ici.mp hs, ↓reduceDIte] using (hdec s hs (hball s hs)).choose_spec.1)
  exact ⟨fun t ht ↦ ⟨hball t ht, (hanti le_rfl ht ht).trans hz0.2⟩, hanti⟩

/-- **Existence of an open neighborhood inside a compact local invariant sublevel**: given a proper
pseudometric space, `W ∈ 𝓝 zStar`, and continuous positive-definite `L` on open `Ω ∋ zStar`
(`L zStar = 0`, `0 < L p` on `Ω \ {zStar}`), there exist `r > 0` and `ε > 0` with
`ball zStar r ∩ {p | L p < ε}` open, containing `zStar`, inside compact `localSublevelSet`,
`closedBall zStar r ⊆ W ∩ Ω`, and `ε < L p` on `sphere zStar r`. -/
theorem exists_local_invariant_sublevel [ProperSpace E] {zStar : E} {W Ω : Set E} {L : E → ℝ}
    (hW : W ∈ 𝓝 zStar) (hΩ_open : IsOpen Ω) (hΩ_mem : zStar ∈ Ω)
    (hL_cont : ContinuousOn L Ω) (hL_zero : L zStar = 0)
    (hL_pos : ∀ p ∈ Ω, p ≠ zStar → 0 < L p) :
    ∃ r > 0, ∃ ε > 0,
      IsOpen (Metric.ball zStar r ∩ {p : E | L p < ε}) ∧
      zStar ∈ Metric.ball zStar r ∩ {p : E | L p < ε} ∧
      Metric.ball zStar r ∩ {p : E | L p < ε} ⊆ localSublevelSet zStar L r ε ∧
      Metric.closedBall zStar r ⊆ W ∩ Ω ∧ IsCompact (localSublevelSet zStar L r ε) ∧
      ∀ p ∈ Metric.sphere zStar r, ε < L p := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW (hΩ_open.mem_nhds hΩ_mem))
  have hcb_sub_Ω : Metric.closedBall zStar r ⊆ Ω := hr_sub.trans inter_subset_right
  have hL_cb : ContinuousOn L (Metric.closedBall zStar r) := hL_cont.mono hcb_sub_Ω
  obtain ⟨ε, hε_pos, hsphere_gt⟩ : ∃ ε > 0, ∀ p ∈ Metric.sphere zStar r, ε < L p := by
    by_cases hne : (Metric.sphere zStar r).Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (isCompact_sphere zStar r).exists_isMinOn hne
        (hL_cb.mono Metric.sphere_subset_closedBall)
      have hp₀_ne : p₀ ≠ zStar := fun heq ↦ by
        have hdist : dist p₀ zStar = r := Metric.mem_sphere.mp hp₀_mem
        rw [heq, dist_self] at hdist; linarith
      have hLp₀_pos := hL_pos p₀ (hcb_sub_Ω (Metric.sphere_subset_closedBall hp₀_mem)) hp₀_ne
      refine ⟨L p₀ / 2, half_pos hLp₀_pos, fun p hp ↦ ?_⟩
      have hle : L p₀ ≤ L p := hp₀_min hp; linarith
    · exact ⟨1, zero_lt_one, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  refine ⟨r, hr_pos, ε, hε_pos,
    (hL_cont.mono (Metric.ball_subset_closedBall.trans hcb_sub_Ω)).isOpen_inter_preimage
      Metric.isOpen_ball isOpen_Iio,
    ⟨Metric.mem_ball_self hr_pos, show L zStar < ε by rw [hL_zero]; exact hε_pos⟩,
    fun _ hp ↦ mem_localSublevelSet_iff.mpr ⟨(Metric.mem_ball.mp hp.1).le, le_of_lt hp.2⟩,
    hr_sub, isCompact_localSublevelSet hL_cb, hsphere_gt⟩

end LocalForwardInvariance

/-! ### 3. Coupled projection convergence from dissipation -/

section CoupledDissipation

/-- **Zero-dissipation limit point via right-hand derivatives**: if `e` stays in `K` and is
`M`-Lipschitz on `[0, ∞)`, `e (τ k) → y_bar ∈ K` along `τ k ≥ 0`, `τ k → +∞`, `V` is continuous
and bounded below on `[0, ∞)` with right-hand derivative `V' t ≤ -H (e t)` on `[0, ∞)`, and
`H ≥ 0` is continuous on `K`, then `H y_bar = 0`. -/
theorem eq_zero_of_hasDerivWithinAt_right_le_neg {F : Type*} [NormedAddCommGroup F]
    {K : Set F} {e : ℝ → F} {τ : ℕ → ℝ} {y_bar : F} {M : ℝ} {V V' : ℝ → ℝ} {H : F → ℝ}
    (heK : ∀ t ≥ 0, e t ∈ K) (hy : y_bar ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : Tendsto τ atTop atTop) (hlim : Tendsto (fun k ↦ e (τ k)) atTop (𝓝 y_bar))
    (heLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖e t - e s‖ ≤ M * |t - s|)
    (hVcont : ContinuousOn V (Ici 0)) (hVbdd : BddBelow (V '' Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici t) t) (hVle : ∀ t ≥ 0, V' t ≤ -H (e t))
    (hHcont : ContinuousOn H K) (hHnonneg : ∀ y ∈ K, 0 ≤ H y) : H y_bar = 0 := by
  have hanti : AntitoneOn V (Ici 0) := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hVcont hVd
    fun s hs ↦ (hVle s hs).trans (neg_nonpos.mpr (hHnonneg _ (heK s hs)))
  let L : ℝ := sInf (V '' Ici 0)
  have hV_tendsto : Tendsto V atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (V '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image V ⟨0, mem_Ici.mpr le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hVbdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  by_contra hne
  have hpos : 0 < H y_bar := lt_of_le_of_ne (hHnonneg _ hy) (Ne.symm hne)
  set c : ℝ := H y_bar / 2
  obtain ⟨η, hη, hHη⟩ := Metric.continuousOn_iff.mp hHcont y_bar hy c (half_pos hpos)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := η / (2 * max M 1)
  have hδ : 0 < δ := div_pos hη (mul_pos zero_lt_two hM'pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (η / 2) (half_pos hη)
  have hev_drop : ∀ᶠ k in atTop, V (τ k + δ) - V (τ k) ≤ -c * δ :=
    eventually_atTop.mpr ⟨N, fun k hk ↦ by
      have ha0 : 0 ≤ τ k := hτ0 k
      have hsub : Icc (τ k) (τ k + δ) ⊆ Ici 0 := fun _ hs ↦ ha0.trans hs.1
      have hanti_g : AntitoneOn (fun s ↦ V s + c * s) (Icc (τ k) (τ k + δ)) :=
        antitoneOn_Icc_of_hasDerivWithinAt_nonpos
          ((hVcont.mono hsub).add (continuousOn_const.mul continuousOn_id))
          (fun s hs ↦ (hVd s (ha0.trans hs.1)).add
            (by simpa using ((hasDerivAt_id s).const_mul c).hasDerivWithinAt))
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := ha0.trans hs.1
            have hdist : ‖e s - y_bar‖ < η := by
              calc ‖e s - y_bar‖
                  ≤ ‖e s - e (τ k)‖ + ‖e (τ k) - y_bar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
                _ ≤ max M 1 * |s - τ k| + ‖e (τ k) - y_bar‖ := by
                    gcongr; exact (heLip (τ k) ha0 s hs0).trans
                      (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _))
                _ < max M 1 * δ + η / 2 := by
                    have habs : |s - τ k| ≤ δ := by
                      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
                    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left habs hM'pos.le)
                      (by simpa [dist_eq_norm] using hN k hk)
                _ = η := by dsimp [δ]; field_simp [hM'pos.ne']; ring
            have hclose := hHη (e s) (heK s hs0) (by simpa [dist_eq_norm] using hdist)
            rw [Real.dist_eq] at hclose
            linarith [(abs_lt.mp hclose).1, hVle s hs0, show H y_bar - c = c by dsimp [c]; ring])
      have hle := hanti_g (left_mem_Icc.mpr (le_add_of_nonneg_right hδ.le))
        (right_mem_Icc.mpr (le_add_of_nonneg_right hδ.le)) (le_add_of_nonneg_right hδ.le)
      linarith⟩
  have hdiff : Tendsto (fun k ↦ V (τ k + δ) - V (τ k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hV_tendsto.comp (tendsto_atTop_add_const_right atTop δ hτ)).sub (hV_tendsto.comp hτ)
  have hle0 : (0 : ℝ) ≤ -c * δ := le_of_tendsto hdiff hev_drop
  nlinarith [show 0 < c from half_pos hpos]

/-- **Coupled projection convergence from dissipation**: if `e` stays in compact `K` and is
`M`-Lipschitz on `[0, ∞)`, `V` is continuous and bounded below on `[0, ∞)` with right-hand
derivative `V' t ≤ -H (e t)`, and `H ≥ 0` is continuous on `K` with unique zero `yStar` in `K`,
then `e t → yStar` as `t → +∞`. -/
theorem tendsto_proj_of_dissipation {F : Type*} [NormedAddCommGroup F]
    {K : Set F} {e : ℝ → F} {M : ℝ} {V V' : ℝ → ℝ} {H : F → ℝ} {yStar : F}
    (hK : IsCompact K) (heK : ∀ t ≥ 0, e t ∈ K)
    (heLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖e t - e s‖ ≤ M * |t - s|)
    (hVcont : ContinuousOn V (Ici 0)) (hVbdd : BddBelow (V '' Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici t) t) (hVle : ∀ t ≥ 0, V' t ≤ -H (e t))
    (hHcont : ContinuousOn H K) (hHnonneg : ∀ y ∈ K, 0 ≤ H y)
    (hHzero : ∀ y ∈ K, H y = 0 → y = yStar) : Tendsto e atTop (𝓝 yStar) := by
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun k : ℕ ↦ hfreq (k : ℝ)
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k)
  obtain ⟨y_bar, hyK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun k ↦ heK (s k) (hs0 k)
  have hτ_top : Tendsto (s ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop
  have hH_zero := eq_zero_of_hasDerivWithinAt_right_le_neg heK hyK (fun k ↦ hs0 (φ k)) hτ_top
    hφ_lim heLip hVcont hVbdd hVd hVle hHcont hHnonneg
  rw [hHzero y_bar hyK hH_zero] at hφ_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
  exact not_lt_of_ge (hs_dist (φ N)) (hN N le_rfl)

/-- **Coupled projection convergence from bounded right-hand derivative and dissipation**:
wrapper around `tendsto_proj_of_dissipation` deriving Lipschitzness of `e` on `[0, ∞)` from a
uniform bound `‖e' t‖ ≤ C` on its right-hand derivative. -/
theorem tendsto_of_bounded_deriv_dissipation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} {e e' : ℝ → F} {C : ℝ} {V V' : ℝ → ℝ} {H : F → ℝ} {yStar : F}
    (hK : IsCompact K) (heK : ∀ t ≥ 0, e t ∈ K) (heCont : ContinuousOn e (Ici 0))
    (heDeriv : ∀ t ≥ 0, HasDerivWithinAt e (e' t) (Ici t) t) (heBound : ∀ t ≥ 0, ‖e' t‖ ≤ C)
    (hVcont : ContinuousOn V (Ici 0)) (hVbdd : BddBelow (V '' Ici 0))
    (hVd : ∀ t ≥ 0, HasDerivWithinAt V (V' t) (Ici t) t) (hVle : ∀ t ≥ 0, V' t ≤ -H (e t))
    (hHcont : ContinuousOn H K) (hHnonneg : ∀ y ∈ K, 0 ≤ H y)
    (hHzero : ∀ y ∈ K, H y = 0 → y = yStar) : Tendsto e atTop (𝓝 yStar) := by
  have hlip_le : ∀ a ≥ 0, ∀ b ≥ a, ‖e b - e a‖ ≤ C * (b - a) := fun a ha b hab ↦ by
    have hsub : Icc a b ⊆ Ici 0 := fun _ hr ↦ ha.trans hr.1
    simpa [gronwallBound_K0] using norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 0) (K := 0) (ε := C) (f := fun u ↦ e u - e a) (f' := e')
      ((heCont.mono hsub).sub continuousOn_const)
      (fun u hu ↦ (heDeriv u (ha.trans hu.1)).sub_const (e a)) (by simp)
      (fun u hu ↦ by simpa using heBound u (ha.trans hu.1)) b ⟨hab, le_rfl⟩
  have heLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖e t - e s‖ ≤ C * |t - s| := fun s hs t ht ↦ by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hlip_le s hs t hst
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]; exact hlip_le t ht s hts
  exact tendsto_proj_of_dissipation hK heK heLip hVcont hVbdd hVd hVle hHcont hHnonneg hHzero

end CoupledDissipation

/-! ### 4. Local autonomous LaSalle invariance principle -/

section LocalLaSalle

open _root_.Dynamics

private lemma exists_shiftedLimitCurve_subseq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {z : ℝ → E} {M : ℝ} (hzK : ∀ t ≥ 0, z t ∈ K)
    (hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ M * |t - s|)
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hs_top : Tendsto s atTop atTop) :
    ∃ z_bar ∈ K, ∃ φ : ℕ → ℕ, (∀ k, 0 ≤ s (φ k)) ∧
      Tendsto (fun k ↦ s (φ k)) atTop atTop ∧ ∀ v₀ : E,
      shiftedLimitCurve z (s ∘ φ) v₀ 0 = z_bar ∧
      (∀ t ≥ 0, shiftedLimitCurve z (s ∘ φ) v₀ t ∈ K ∧
        Tendsto (fun k ↦ z ((s ∘ φ) k + t)) atTop (𝓝 (shiftedLimitCurve z (s ∘ φ) v₀ t))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun n : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨z (s n + (q : ℝ)), hzK _ (add_nonneg (hs0 n) q.property)⟩ : K))
  let τ : ℕ → ℝ := s ∘ φ
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hs0 (φ k)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hconv : ∀ t ≥ 0, ∃ y ∈ K, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 y) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete
      (fun k ↦ hzK _ (add_nonneg (hτ0 k) ht)) (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hgap : 0 < ε / ((3 : ℝ) * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hgap)
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hstep : ∀ k, dist (z (τ k + t)) (z (τ k + (q : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖z (τ k + t) - z (τ k + (q : ℝ))‖ ≤ M * |t - (q : ℝ)| := by
            simpa only [add_sub_add_left_eq_sub] using
              hzLip (τ k + (q : ℝ)) (add_nonneg (hτ0 k) hq0) (τ k + t) (add_nonneg (hτ0 k) ht)
        _ ≤ max M 1 * |t - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    have hrat :=
      continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) ⟨q, hq0⟩)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrat.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hq_dist : dist (z (τ m + (q : ℝ))) (z (τ n + (q : ℝ))) < ε / 3 := hN m hm n hn
    linarith [dist_triangle4 (z (τ m + t)) (z (τ m + (q : ℝ))) (z (τ n + (q : ℝ))) (z (τ n + t)),
      hstep m, hq_dist, dist_comm (z (τ n + (q : ℝ))) (z (τ n + t)) ▸ hstep n]
  obtain ⟨z_bar, hz_bar_K, hz_bar_lim⟩ := hconv 0 le_rfl
  refine ⟨z_bar, hz_bar_K, φ, hτ0, hs_top.comp hφ.tendsto_atTop, fun v₀ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact shiftedLimitCurve_zero_eq_of_tendsto v₀
      (by simpa only [τ, Function.comp_apply, add_zero] using hz_bar_lim)
  · obtain ⟨y, hyK, hy⟩ := hconv t ht
    have heq := shiftedLimitCurve_eq_of_tendsto_of_nonneg v₀ ht hy
    exact ⟨heq ▸ hyK, heq ▸ hy⟩

/-- **Local autonomous LaSalle invariance principle (shifted-limit form)**: given compact `M`,
continuous `F : E → E` on `M`, `z` in `M` with `HasDerivWithinAt z (F (z t)) (Ici 0) t` (`t ≥ 0`),
continuous `L` on `M` (`L zStar = 0`, `0 < L p` on `M \ {zStar}`), and `AntitoneOn (L ∘ z) (Ici 0)`:
if every shifted limit `z_tilde` along `τ k → +∞` (`z (τ k + t) → z_tilde t`) in `M` solving
`z_tilde' = F (z_tilde)` with `L (z_tilde t) = L (z_tilde 0)` satisfies `z_tilde → zStar`, then
`z t → zStar` as `t → +∞`. -/
theorem tendsto_of_local_lasalle_with_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {F : E → E} {z : ℝ → E} {L : E → ℝ} {zStar : E}
    (hM : IsCompact M) (hF : ContinuousOn F M) (hzM : ∀ t ≥ 0, z t ∈ M)
    (hzDeriv : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Ici 0) t) (hL : ContinuousOn L M)
    (hL_zero : L zStar = 0) (hL_pos : ∀ p ∈ M, p ≠ zStar → 0 < L p)
    (hanti : AntitoneOn (L ∘ z) (Ici 0))
    (hinv : ∀ (z_tilde : ℝ → E) (τ : ℕ → ℝ), (∀ k, 0 ≤ τ k) → Tendsto τ atTop atTop →
      (∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t))) →
      (∀ t ≥ 0, z_tilde t ∈ M) → (∀ t ≥ 0, HasDerivAt z_tilde (F (z_tilde t)) t) →
      (∀ t ≥ 0, L (z_tilde t) = L (z_tilde 0)) → Tendsto z_tilde atTop (𝓝 zStar)) :
    Tendsto z atTop (𝓝 zStar) := by
  obtain ⟨C, hFM⟩ := (hM.image_of_continuousOn hF).isBounded.exists_norm_le
  have hzLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖z t - z s‖ ≤ C * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hzDeriv r hr) (fun r hr ↦ hFM (F (z r)) ⟨z r, hzM r hr, rfl⟩) hs ht
  rw [Metric.tendsto_atTop]; by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun k : ℕ ↦ hfreq (k : ℝ)
  obtain ⟨z_bar, hz_bar_M, φ, hτ0, hτ_top, hlim_all⟩ := exists_shiftedLimitCurve_subseq hM hzM hzLip
    (fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k))
    (tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop)
  obtain ⟨hz0, hzt⟩ := hlim_all (F z_bar)
  let τ : ℕ → ℝ := s ∘ φ; let z_tilde : ℝ → E := shiftedLimitCurve z τ (F z_bar)
  have hztM : ∀ t ≥ 0, z_tilde t ∈ M := fun t ht ↦ (hzt t ht).1
  have hlim : ∀ t ≥ 0, Tendsto (fun k ↦ z (τ k + t)) atTop (𝓝 (z_tilde t)) :=
    fun t ht ↦ (hzt t ht).2
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z_tilde (F (z_tilde t)) t := fun t ht ↦
    hasDerivAt_shiftedLimitCurve_of_autonomous hM hzM hτ0 hF hzDeriv hz0 hlim ht
  have hconst : ∀ t ≥ 0, L (z_tilde t) = L (z_tilde 0) := fun t ht ↦
    lasalle_constancy_of_antitoneOn hzM hztM hτ0 hτ_top hlim hL hanti ht
  have hztend := hinv z_tilde τ hτ0 hτ_top hlim hztM hz_deriv hconst
  have hzStarM : zStar ∈ M :=
    hM.isClosed.mem_of_tendsto hztend (eventually_atTop.mpr ⟨0, fun t ht ↦ hztM t ht⟩)
  have hL_tend_zero : Tendsto (fun t ↦ L (z_tilde t)) atTop (𝓝 0) := hL_zero ▸
    (hL.continuousWithinAt hzStarM).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hztend
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hztM t ht⟩))
  have hL_tend_const : Tendsto (fun t ↦ L (z_tilde t)) atTop (𝓝 (L (z_tilde 0))) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hconst t ht).symm⟩)
  have hL0 : L z_bar = 0 := hz0 ▸ tendsto_nhds_unique hL_tend_const hL_tend_zero
  have hz_bar_eq : z_bar = zStar := by_contra fun hne ↦ (hL_pos z_bar hz_bar_M hne).ne' hL0
  have hlim0 : Tendsto (fun k ↦ z (τ k)) atTop (𝓝 zStar) :=
    (show z_tilde 0 = zStar from hz0.trans hz_bar_eq) ▸ by simpa only [add_zero] using hlim 0 le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
  exact not_lt_of_ge (hs_dist (φ N)) (hN N le_rfl)

/-- **Local autonomous LaSalle invariance principle**: specialization of
`tendsto_of_local_lasalle_with_limit` when `hinv` does not depend on `τ`. -/
theorem tendsto_of_local_lasalle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} {F : E → E} {z : ℝ → E} {L : E → ℝ} {zStar : E}
    (hM : IsCompact M) (hF : ContinuousOn F M) (hzM : ∀ t ≥ 0, z t ∈ M)
    (hzDeriv : ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Ici 0) t) (hL : ContinuousOn L M)
    (hL_zero : L zStar = 0) (hL_pos : ∀ p ∈ M, p ≠ zStar → 0 < L p)
    (hanti : AntitoneOn (L ∘ z) (Ici 0))
    (hinv : ∀ z_tilde : ℝ → E, (∀ t ≥ 0, z_tilde t ∈ M) →
      (∀ t ≥ 0, HasDerivAt z_tilde (F (z_tilde t)) t) →
      (∀ t ≥ 0, L (z_tilde t) = L (z_tilde 0)) → Tendsto z_tilde atTop (𝓝 zStar)) :
    Tendsto z atTop (𝓝 zStar) :=
  tendsto_of_local_lasalle_with_limit hM hF hzM hzDeriv hL hL_zero hL_pos hanti
    fun z_tilde _ _ _ _ hztM hzd hconst ↦ hinv z_tilde hztM hzd hconst

/-- **Equilibrium-set distance corollary**: if `zStar ∈ S` and `z t → zStar`, then
`Metric.infDist (z t) S → 0` as `t → +∞`. -/
theorem tendsto_infDist_zero_of_tendsto {E : Type*} [PseudoMetricSpace E]
    {z : ℝ → E} {zStar : E} {S : Set E} (hz : zStar ∈ S) (ht : Tendsto z atTop (𝓝 zStar)) :
    Tendsto (fun t ↦ Metric.infDist (z t) S) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ Metric.infDist_le_dist_of_mem hz) (tendsto_iff_dist_tendsto_zero.mp ht)

end LocalLaSalle

/-! ### 5. Active positive and sharpness witnesses -/

section Witnesses

/-- **Active damped scalar ODE witness**: for any nonzero `z₀ : ℝ`, the solution
`z(t) = exp (-t) * z₀` of `z' = -z` with Lyapunov function `L(x) = x ^ 2` satisfies
compactness and forward invariance of `localSublevelSet 0 L (|z₀| + 1) (z₀ ^ 2)`,
convergence `z t → 0` via `tendsto_of_local_lasalle`, and `Metric.infDist (z t) {0} → 0`. -/
private theorem expDecay_localSublevel_lasalle_witness {z₀ : ℝ} (hz₀ : z₀ ≠ 0) :
    let L : ℝ → ℝ := fun x ↦ x ^ 2
    let z : ℝ → ℝ := fun t ↦ Real.exp (-t) * z₀
    let r : ℝ := |z₀| + 1
    let ε : ℝ := z₀ ^ 2
    IsCompact (localSublevelSet 0 L r ε) ∧ z 0 ≠ 0 ∧ z 0 ∈ localSublevelSet 0 L r ε ∧
      (∀ t ≥ 0, z t ∈ Metric.ball 0 r ∧ L (z t) ≤ ε) ∧ AntitoneOn (L ∘ z) (Ici 0) ∧
      Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) ({0} : Set ℝ)) atTop (𝓝 0) := by
  intro L z r ε
  have hL_cont : ContinuousOn L (Metric.closedBall (0 : ℝ) r) := (continuous_pow 2).continuousOn
  have hcomp : IsCompact (localSublevelSet 0 L r ε) := isCompact_localSublevelSet hL_cont
  have hz_cont : ContinuousOn z (Ici 0) :=
    ((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousOn
  have hz0_mem : z 0 ∈ localSublevelSet 0 L r ε := by
    simp only [mem_localSublevelSet_iff, Real.dist_eq, sub_zero, z, L, r, ε, neg_zero,
      Real.exp_zero, one_mul]
    exact ⟨by linarith, le_rfl⟩
  have hsphere : ∀ p ∈ Metric.sphere (0 : ℝ) r, ε < L p := fun p hp ↦ by
    have hp_abs : |p| = |z₀| + 1 := by simpa [Metric.mem_sphere, Real.dist_eq, r] using hp
    have hsq : p ^ 2 = (|z₀| + 1) ^ 2 := by rw [← sq_abs p, hp_abs]
    have hsq₀ : z₀ ^ 2 = |z₀| ^ 2 := (sq_abs z₀).symm
    dsimp [L, ε]; nlinarith [abs_nonneg z₀]
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (-z t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    simpa [z, mul_comm, mul_left_comm] using h1.mul_const z₀
  have hLz_deriv : ∀ t ≥ 0, z t ∈ Metric.ball 0 r →
      ∃ dL ≤ 0, HasDerivWithinAt (L ∘ z) dL (Ici t) t := fun t _ _ ↦
    ⟨-2 * (z t) ^ 2, by nlinarith [sq_nonneg (z t)],
      (((hz_deriv t).pow 2).congr_deriv (by ring)).hasDerivWithinAt⟩
  have ⟨hinv_ball, hanti⟩ :=
    localSublevel_forwardInvariant hL_cont hsphere hz_cont hz0_mem hLz_deriv
  have hzM : ∀ t ≥ 0, z t ∈ localSublevelSet 0 L r ε := fun t ht ↦
    mem_localSublevelSet_iff.mpr ⟨(Metric.mem_ball.mp (hinv_ball t ht).1).le, (hinv_ball t ht).2⟩
  have htend : Tendsto z atTop (𝓝 0) :=
    tendsto_of_local_lasalle hcomp continuous_neg.continuousOn hzM
      (fun t _ ↦ (hz_deriv t).hasDerivWithinAt)
      (hL_cont.mono localSublevelSet_subset_closedBall) (zero_pow two_ne_zero)
      (fun p _ hp ↦ sq_pos_of_ne_zero hp) hanti fun z_tilde _ hzd hconst ↦ by
        have hd1 : HasDerivWithinAt (L ∘ z_tilde) (-2 * (z_tilde 0) ^ 2) (Ici 0) 0 :=
          (((hzd 0 le_rfl).pow 2).congr_deriv (by ring)).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (L ∘ z_tilde) 0 (Ici 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (L (z_tilde 0))).congr
            (fun s hs ↦ hconst s hs) rfl
        have hzero0 : (z_tilde 0) ^ 2 = 0 := by
          linarith [(hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
            (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))]
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦
          (sq_eq_zero_iff.mp ((hconst t ht).trans hzero0)).symm⟩)
  exact ⟨hcomp, by simpa [z] using hz₀, hz0_mem, hinv_ball, hanti, htend,
    tendsto_infDist_zero_of_tendsto (mem_singleton 0) htend⟩

/-- **Zero-Lyapunov sharpness witnesses**: with `L(x) = 0`, positive definiteness and strict sphere
separation fail and cannot be omitted:
1. The constant trajectory `z(t) = 1` stays in compact `closedBall 0 1`, solves `z' = 0`, satisfies
   `L 0 = 0`, `AntitoneOn (L ∘ z) (Ici 0)`, and nonpositive dissipation `V' ≤ -H` with `H = 0`,
   yet fails `ε < L p` on `sphere 0 r` for every `r > 0, ε > 0` and does not converge to `0`.
2. The linear escape `u(t) = t` starts in `localSublevelSet 0 L 1 0` with `(L ∘ u)' = 0 ≤ 0`,
   yet exits `ball 0 1` at `t = 2`, showing strict sphere separation `ε < L p` cannot be dropped
   in `localSublevel_forwardInvariant`. -/
private theorem zeroLyapunov_sharpness_witness :
    let L : ℝ → ℝ := fun _ ↦ 0
    let M : Set ℝ := Metric.closedBall 0 1
    let z : ℝ → ℝ := fun _ ↦ 1
    IsCompact M ∧ (∀ t ≥ 0, z t ∈ M) ∧ (∀ t ≥ 0, HasDerivWithinAt z 0 (Ici 0) t) ∧
      L 0 = 0 ∧ AntitoneOn (L ∘ z) (Ici 0) ∧ (∀ t ≥ 0, HasDerivWithinAt (L ∘ z) 0 (Ici t) t) ∧
      (∀ r > 0, ∀ ε > 0, ¬ (∀ p ∈ Metric.sphere (0 : ℝ) r, ε < L p)) ∧
      ¬ Tendsto z atTop (𝓝 0) ∧
      ((0 : ℝ) ∈ localSublevelSet 0 L 1 0 ∧ (∀ t ≥ 0, HasDerivWithinAt (L ∘ id) 0 (Ici t) t) ∧
        (2 : ℝ) ∉ Metric.ball (0 : ℝ) 1) := by
  refine ⟨isCompact_closedBall 0 1, fun _ _ ↦ by simp [Metric.mem_closedBall],
    fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt, rfl,
    fun _ _ _ _ _ ↦ le_rfl, fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
    fun r hr ε hε h ↦ not_lt_of_ge hε.le (h r (by simp [abs_of_pos hr])),
    fun h ↦ one_ne_zero (tendsto_nhds_unique h tendsto_const_nhds).symm,
    ⟨mem_localSublevelSet_self zero_le_one le_rfl,
      fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
      by norm_num [Metric.mem_ball]⟩⟩

end Witnesses

end PaperLib.Dynamics
