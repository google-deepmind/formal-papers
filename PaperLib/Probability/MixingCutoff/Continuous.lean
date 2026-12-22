module

public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Continuous-Time Discrepancy Profiles, Cut-off Equivalences, and Metric Transfer

Reusable continuous-time mixing-time, scale-invariant cut-off, Peres product condition, unbounded
profile cut-off, and metric-transfer infrastructure built on
`PaperLib.Probability.MarkovProcess.ContinuousMixing`:

1. **Continuous-time profile mixing time**: `contProfileMixingTime`, closedness, attainment,
   strict positivity when $\varepsilon < d(0)$, exact threshold equality when
   $\tau_{\mathrm{cont}}(d, \varepsilon) > 0$, antitone order characterizations on $[0, \infty)$,
   antitonicity in $\varepsilon$, and exact bridge to `Matrix.ctmcMixingTime`.
2. **Scale-invariant continuous-time cut-off (`HasContinuousCutoff`)**: cut-off for $[0, 1]$-valued
   profiles at an eventually positive scale $(t_n)$ (without requiring $t_n \to \infty$),
   characterization via $\tau_{\mathrm{cont}}(d_n, \varepsilon) / t_n \to 1$, intrinsic
   characterizations via $\tau_{\mathrm{cont}}(d_n, \varepsilon_0)$ and
   $\tau_{\mathrm{cont}}(d_n, 1 - \varepsilon) / \tau_{\mathrm{cont}}(d_n, \varepsilon) \to 1$, and
   one-sided and two-sided cut-off window criteria.
3. **Continuous-time Peres product condition necessity**: under cut-off and
   $c_0 e^{-\gamma_n s} \le d_n(s)$ ($c_0 > 0$), both $\gamma_n t_n \to \infty$ and
   $\gamma_n \tau_{\mathrm{cont}}(d_n, \varepsilon) \to \infty$.
4. **Unbounded-profile continuous cut-off (`HasUnboundedContinuousCutoff`) and metric transfer**:
   mixing-time ratio equivalence across all thresholds $\varepsilon > 0$, $[0, 1]$-domination
   transfer, and blow-up transfer via $\varphi(x) \to \infty$ as $x \to 1^-$.
5. **Nontrivial witnesses**: logistic $[0, 1]$ cut-off at unit scale, exponential unbounded cut-off
   at unit scale, and pure exponential-decay non-cut-off witnesses.

## Main declarations

`contProfileMixingTime`, `isClosed_contProfileMixingTime_set`, `apply_contProfileMixingTime_le`,
`contProfileMixingTime_pos`, `apply_contProfileMixingTime_eq`, `contProfileMixingTime_le_iff`,
`contProfileMixingTime_antitone_eps`, `contProfileMixingTime_ctmcMaxTvDist`, `HasContinuousCutoff`,
`HasContinuousCutoff.tendsto_contProfileMixingTime_div`,
`hasContinuousCutoff_iff_tendsto_contProfileMixingTime_div`, `HasContinuousCutoff.congr_scale`,
`hasContinuousCutoff_contProfileMixingTime_iff`, `exists_hasContinuousCutoff_iff`,
`hasContinuousCutoff_of_abs_sub_le`, `hasContinuousCutoff_of_window_of_mem_Ioo`,
`hasContinuousCutoff_of_window`, `HasContinuousCutoff.tendsto_mul_atTop`,
`HasContinuousCutoff.tendsto_mul_contProfileMixingTime_atTop`, `HasUnboundedContinuousCutoff`,
`HasUnboundedContinuousCutoff.tendsto_contProfileMixingTime_div`,
`hasUnboundedContinuousCutoff_iff_tendsto_contProfileMixingTime_div`,
`HasContinuousCutoff.of_le_of_tendsto_upper`, `hasUnboundedContinuousCutoff_of_tendsto_nhdsWithin`,
`HasContinuousCutoff.hasUnboundedContinuousCutoff_of_lt_one`, `hasContinuousCutoff_logistic`,
`hasUnboundedContinuousCutoff_exp`, `contProfileMixingTime_exp_neg`,
`not_exists_hasContinuousCutoff_exp_neg`, `not_exists_hasUnboundedContinuousCutoff_exp_neg`
(in `ProbabilityTheory`).

## References

* Justin Salez, *Universality of cutoff for exclusion with reservoirs*, arXiv:2201.03463 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Continuous-Time Profile Mixing Times and Generator Bridge -/

section ContProfileMixingTime

/-- The **continuous-time profile $\varepsilon$-mixing time**
$\inf \{t \in \mathbb{R} \mid 0 \le t \wedge d(t) \le \varepsilon\}$ for a discrepancy profile
$d : \mathbb{R} \to \mathbb{R}$ (defaulting to $0$ when empty via `Real.sInf_empty`). -/
@[expose] noncomputable def contProfileMixingTime (d : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ d t ≤ ε}

/-- Unfolding formula for `ProbabilityTheory.contProfileMixingTime`. -/
theorem contProfileMixingTime_def (d : ℝ → ℝ) (ε : ℝ) :
    contProfileMixingTime d ε = sInf {t : ℝ | 0 ≤ t ∧ d t ≤ ε} := rfl

private lemma bddBelow_contProfileMixingTime_set (d : ℝ → ℝ) (ε : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ d t ≤ ε} := ⟨0, fun _ ht ↦ ht.1⟩

private lemma nonempty_of_contProfileMixingTime_pos {d : ℝ → ℝ} {ε : ℝ}
    (hpos : 0 < contProfileMixingTime d ε) : ∃ t : ℝ, 0 ≤ t ∧ d t ≤ ε := by
  by_contra hemp
  have h0 : {t : ℝ | 0 ≤ t ∧ d t ≤ ε} = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
  rw [contProfileMixingTime_def, h0, Real.sInf_empty] at hpos
  exact lt_irrefl 0 hpos

/-- The continuous-time profile mixing time is always nonnegative. -/
theorem contProfileMixingTime_nonneg (d : ℝ → ℝ) (ε : ℝ) :
    0 ≤ contProfileMixingTime d ε :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- If $0 \le t$ and $d(t) \le \varepsilon$, then $\tau_{\mathrm{cont}}(d, \varepsilon) \le t$. -/
theorem contProfileMixingTime_le_of_le {d : ℝ → ℝ} {ε t : ℝ} (ht : 0 ≤ t) (hd : d t ≤ ε) :
    contProfileMixingTime d ε ≤ t :=
  csInf_le (bddBelow_contProfileMixingTime_set d ε) ⟨ht, hd⟩

/-- Every nonnegative time strictly before $\tau_{\mathrm{cont}}(d, \varepsilon)$ satisfies
$\varepsilon < d(t)$. -/
theorem lt_of_lt_contProfileMixingTime {d : ℝ → ℝ} {ε t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < contProfileMixingTime d ε) : ε < d t := by
  by_contra hle
  exact (not_le_of_gt ht) (contProfileMixingTime_le_of_le ht0 (le_of_not_gt hle))

/-- The continuous-time profile mixing time is antitone in $\varepsilon$ whenever the smaller
threshold is attained on $[0, \infty)$. -/
theorem contProfileMixingTime_antitone_eps {d : ℝ → ℝ} {ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂)
    (h1 : ∃ t, 0 ≤ t ∧ d t ≤ ε₁) :
    contProfileMixingTime d ε₂ ≤ contProfileMixingTime d ε₁ :=
  csInf_le_csInf (bddBelow_contProfileMixingTime_set d ε₂) h1
    fun _ ht ↦ ⟨ht.1, ht.2.trans h12⟩

/-- When $d$ is continuous on $[0, \infty)$, $\{t \ge 0 \mid d(t) \le \varepsilon\}$
is closed in $\mathbb{R}$. -/
theorem isClosed_contProfileMixingTime_set {d : ℝ → ℝ} (hd : ContinuousOn d (Set.Ici 0))
    (ε : ℝ) : IsClosed {t : ℝ | 0 ≤ t ∧ d t ≤ ε} := by
  have heq : {t : ℝ | 0 ≤ t ∧ d t ≤ ε} = Set.Ici 0 ∩ d ⁻¹' Set.Iic ε := by ext t; simp
  rw [heq]
  exact hd.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic

/-- **Attainment at the continuous-time mixing time**: if $d$ is continuous on $[0, \infty)$ and
attains $\varepsilon$ on $[0, \infty)$, then
$d(\tau_{\mathrm{cont}}(d, \varepsilon)) \le \varepsilon$. -/
theorem apply_contProfileMixingTime_le {d : ℝ → ℝ} {ε : ℝ} (hd : ContinuousOn d (Set.Ici 0))
    (h : ∃ t, 0 ≤ t ∧ d t ≤ ε) : d (contProfileMixingTime d ε) ≤ ε :=
  ((isClosed_contProfileMixingTime_set hd ε).csInf_mem h
    (bddBelow_contProfileMixingTime_set d ε)).2

/-- **Positivity of the continuous-time mixing time**: if $d$ is continuous on $[0, \infty)$,
attains $\varepsilon$ on $[0, \infty)$, and $\varepsilon < d(0)$, then
$0 < \tau_{\mathrm{cont}}(d, \varepsilon)$. -/
theorem contProfileMixingTime_pos {d : ℝ → ℝ} {ε : ℝ} (hd : ContinuousOn d (Set.Ici 0))
    (h : ∃ t, 0 ≤ t ∧ d t ≤ ε) (h0 : ε < d 0) :
    0 < contProfileMixingTime d ε := by
  rcases (contProfileMixingTime_nonneg d ε).eq_or_lt with heq | hlt
  · exfalso
    have hle := apply_contProfileMixingTime_le hd h
    rw [← heq] at hle
    exact (not_le_of_gt h0) hle
  · exact hlt

/-- **Exact threshold equality**: if $d$ is continuous on $[0, \infty)$ and
$0 < \tau_{\mathrm{cont}}(d, \varepsilon)$, then
$d(\tau_{\mathrm{cont}}(d, \varepsilon)) = \varepsilon$. -/
theorem apply_contProfileMixingTime_eq {d : ℝ → ℝ} {ε : ℝ} (hd : ContinuousOn d (Set.Ici 0))
    (hpos : 0 < contProfileMixingTime d ε) :
    d (contProfileMixingTime d ε) = ε := by
  set τ := contProfileMixingTime d ε
  have hle : d τ ≤ ε :=
    apply_contProfileMixingTime_le hd (nonempty_of_contProfileMixingTime_pos hpos)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt d τ := hd.continuousAt (Ici_mem_nhds hpos)
  have hnhds : {s : ℝ | 0 < s ∧ d s < ε} ∈ 𝓝 τ :=
    Filter.inter_mem (Ioi_mem_nhds hpos) (hcont.eventually (Iio_mem_nhds hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set s := τ - min (δ / 2) (τ / 2)
  have hmin_pos : 0 < min (δ / 2) (τ / 2) := lt_min (half_pos hδ) (half_pos hpos)
  have hs_ball : s ∈ Metric.ball τ δ := by
    rw [Metric.mem_ball, Real.dist_eq, show s - τ = -min (δ / 2) (τ / 2) by ring, abs_neg,
      abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨hs_pos, hds_lt⟩ := hball hs_ball
  exact (not_le_of_gt (sub_lt_self τ hmin_pos))
    (contProfileMixingTime_le_of_le hs_pos.le hds_lt.le)

/-- For antitone $d$ on $[0, \infty)$ attaining $\varepsilon$, every $t >
\tau_{\mathrm{cont}}(d, \varepsilon)$ satisfies $d(t) \le \varepsilon$. -/
theorem apply_le_of_contProfileMixingTime_lt {d : ℝ → ℝ} {ε t : ℝ}
    (hd : AntitoneOn d (Set.Ici 0)) (h : ∃ s, 0 ≤ s ∧ d s ≤ ε)
    (ht : contProfileMixingTime d ε < t) : d t ≤ ε := by
  obtain ⟨s, ⟨hs0, hds⟩, hst⟩ := exists_lt_of_csInf_lt
    (show ({s : ℝ | 0 ≤ s ∧ d s ≤ ε} : Set ℝ).Nonempty from h) ht
  exact (hd hs0 (hs0.trans hst.le) hst.le).trans hds

/-- For antitone $d$ on $[0, \infty)$ attaining $\varepsilon$, any $t \in \mathbb{R}$ with
$\varepsilon < d(t)$ satisfies $t \le \tau_{\mathrm{cont}}(d, \varepsilon)$. -/
theorem le_contProfileMixingTime_of_lt {d : ℝ → ℝ} {ε t : ℝ}
    (hd : AntitoneOn d (Set.Ici 0)) (h : ∃ s, 0 ≤ s ∧ d s ≤ ε) (ht : ε < d t) :
    t ≤ contProfileMixingTime d ε := by
  by_contra hgt
  exact (not_le_of_gt ht) (apply_le_of_contProfileMixingTime_lt hd h (lt_of_not_ge hgt))

/-- For continuous antitone $d$ on $[0, \infty)$ attaining $\varepsilon$, any $t \in \mathbb{R}$
with $\varepsilon < d(t)$ satisfies $t < \tau_{\mathrm{cont}}(d, \varepsilon)$. -/
theorem lt_contProfileMixingTime_of_lt {d : ℝ → ℝ} {ε t : ℝ}
    (hd_anti : AntitoneOn d (Set.Ici 0)) (hd_cont : ContinuousOn d (Set.Ici 0))
    (h : ∃ s, 0 ≤ s ∧ d s ≤ ε) (ht : ε < d t) :
    t < contProfileMixingTime d ε := by
  rcases (le_contProfileMixingTime_of_lt hd_anti h ht).eq_or_lt with rfl | hlt
  · exact absurd (apply_contProfileMixingTime_le hd_cont h) (not_le_of_gt ht)
  · exact hlt

/-- **Antitone threshold characterization**: if $d$ is antitone and continuous on $[0, \infty)$ and
attains $\varepsilon$ on $[0, \infty)$, then for every $t \ge 0$,
$\tau_{\mathrm{cont}}(d, \varepsilon) \le t \iff d(t) \le \varepsilon$. -/
theorem contProfileMixingTime_le_iff {d : ℝ → ℝ} {ε t : ℝ}
    (hd_anti : AntitoneOn d (Set.Ici 0)) (hd_cont : ContinuousOn d (Set.Ici 0))
    (h : ∃ s, 0 ≤ s ∧ d s ≤ ε) (ht : 0 ≤ t) :
    contProfileMixingTime d ε ≤ t ↔ d t ≤ ε :=
  ⟨fun hle ↦ (hd_anti (contProfileMixingTime_nonneg d ε) ht hle).trans
    (apply_contProfileMixingTime_le hd_cont h), contProfileMixingTime_le_of_le ht⟩

/-- **Exact bridge to finite-state continuous-time Markov chain mixing time**: the profile mixing
time of `Matrix.ctmcMaxTvDist Q π` equals `Matrix.ctmcMixingTime Q π`. -/
@[simp, grind =]
theorem contProfileMixingTime_ctmcMaxTvDist {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    contProfileMixingTime (Q.ctmcMaxTvDist π) ε = Q.ctmcMixingTime π ε := by
  by_cases hE : IsEmpty S
  · have hmax : ∀ t, Q.ctmcMaxTvDist π t = 0 := fun t ↦
      le_antisymm (Matrix.ctmcMaxTvDist_le_of_forall le_rfl fun _ hν ↦
        (IsEmpty.false hν.nonempty.some).elim) (Matrix.ctmcMaxTvDist_nonneg Q π t)
    have hmix_set : {t : ℝ | 0 ≤ t ∧ ∀ ν : S → ℝ, IsProbDist ν →
        tvDistVec (Matrix.vecMul ν (NormedSpace.exp (t • Q))) π ≤ ε} = Set.Ici 0 := by
      ext t; exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, fun _ hν ↦ (IsEmpty.false hν.nonempty.some).elim⟩⟩
    have hsInf_Ici : sInf (Set.Ici (0 : ℝ)) = 0 :=
      le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht⟩ le_rfl) (Real.sInf_nonneg fun _ ht ↦ ht)
    rw [contProfileMixingTime_def, Matrix.ctmcMixingTime_def, hmix_set, hsInf_Ici]
    by_cases hε : 0 ≤ ε
    · have hprof_set : {t : ℝ | 0 ≤ t ∧ Q.ctmcMaxTvDist π t ≤ ε} = Set.Ici 0 := by
        ext t; simp [hmax t, hε]
      rw [hprof_set, hsInf_Ici]
    · have hprof_set : {t : ℝ | 0 ≤ t ∧ Q.ctmcMaxTvDist π t ≤ ε} = ∅ := by
        ext t; simp [hmax t, hε]
      rw [hprof_set, Real.sInf_empty]
  · have : Nonempty S := not_isEmpty_iff.mp hE
    rw [contProfileMixingTime_def, Matrix.ctmcMixingTime_def]
    congr 1; ext t
    exact and_congr_right fun _ ↦ Matrix.ctmcMaxTvDist_le_iff Q π t ε

end ContProfileMixingTime

/-! ### Scale-Invariant Continuous-Time Cut-off for $[0, 1]$-Valued Profiles -/

section ContinuousCutoff

/-- **Scale-invariant continuous-time cut-off** for $[0, 1]$-valued discrepancy profiles
$d_n : \mathbb{R} \to \mathbb{R}$ at scale $t_n$: eventually $0 < t_n$,
$d_n((1 + \varepsilon) t_n) \to 0$ for all $\varepsilon > 0$, and
$d_n((1 - \varepsilon) t_n) \to 1$ for all $\varepsilon \in (0, 1)$. -/
@[expose] def HasContinuousCutoff (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < t n) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1))

/-- Unfolding formula for `ProbabilityTheory.HasContinuousCutoff`. -/
theorem hasContinuousCutoff_def (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) :
    HasContinuousCutoff d t =
      ((∀ᶠ n in atTop, 0 < t n) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1))) := rfl

/-- Defining characterization of `ProbabilityTheory.HasContinuousCutoff`. -/
theorem hasContinuousCutoff_iff {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} :
    HasContinuousCutoff d t ↔
      (∀ᶠ n in atTop, 0 < t n) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1)) := Iff.rfl

/-- Under `HasContinuousCutoff d t`, the cut-off scale is eventually strictly positive. -/
theorem HasContinuousCutoff.eventually_pos {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (h : HasContinuousCutoff d t) : ∀ᶠ n in atTop, 0 < t n := h.1

/-- Under `HasContinuousCutoff d t`, $d_n((1 + \varepsilon) t_n) \to 0$ for $\varepsilon > 0$. -/
theorem HasContinuousCutoff.tendsto_upper {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (h : HasContinuousCutoff d t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0) := h.2.1 ε hε

/-- Under `HasContinuousCutoff d t`, $d_n((1 - \varepsilon) t_n) \to 1$ for
$\varepsilon \in (0, 1)$. -/
theorem HasContinuousCutoff.tendsto_lower {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (h : HasContinuousCutoff d t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop (𝓝 1) := h.2.2 ε hε0 hε1

private lemma tendsto_contProfileMixingTime_div_of_bounds {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} {ε : ℝ}
    (ht : ∀ᶠ n in atTop, 0 < t n) (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hup : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, d n ((1 + η) * t n) < ε)
    (hlo : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, ε < d n ((1 - η) * t n)) :
    Tendsto (fun n ↦ contProfileMixingTime (d n) ε / t n) atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_lt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.and (hd_anti.and ((hup η hη0 hη1).and (hlo η hη0 hη1))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htn, hanti, hdn_up, hdn_lo⟩ := hN n hn
  have hup_nn : 0 ≤ (1 + η) * t n := by positivity
  have hupper : contProfileMixingTime (d n) ε / t n ≤ 1 + η :=
    (div_le_iff₀ htn).mpr (contProfileMixingTime_le_of_le hup_nn hdn_up.le)
  have hlower : 1 - η ≤ contProfileMixingTime (d n) ε / t n :=
    (le_div_iff₀ htn).mpr
      (le_contProfileMixingTime_of_lt hanti ⟨(1 + η) * t n, hup_nn, hdn_up.le⟩ hdn_lo)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Mixing-time convergence under continuous-time cut-off**: if `HasContinuousCutoff d t` holds
and $d_n$ is eventually antitone on $[0, \infty)$, then
$\tau_{\mathrm{cont}}(d_n, \varepsilon) / t_n \to 1$ for every $\varepsilon \in (0, 1)$. -/
theorem HasContinuousCutoff.tendsto_contProfileMixingTime_div {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (hc : HasContinuousCutoff d t) (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ contProfileMixingTime (d n) ε / t n) atTop (𝓝 1) :=
  tendsto_contProfileMixingTime_div_of_bounds hc.eventually_pos hd_anti
    (fun _ hη0 _ ↦ (hc.tendsto_upper hη0).eventually (Iio_mem_nhds hε0))
    (fun _ hη0 hη1 ↦ (hc.tendsto_lower hη0 hη1).eventually (Ioi_mem_nhds hε1))

private lemma tendsto_upper_of_tendsto_contProfileMixingTime_div {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, 0 < t n) (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_nn : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → 0 ≤ d n s)
    (hmix : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ contProfileMixingTime (d n) δ / t n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  set δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'0 : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlim := hmix δ' ⟨hδ'0, hδ'1⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (hd_anti.and (hd_nn.and
    ((hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hlim.eventually (Iio_mem_nhds (by linarith : 1 < 1 + ε)))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htn, hanti, hnn, hgt, hlt⟩ := hN n hn
  have hτ_pos : 0 < contProfileMixingTime (d n) δ' :=
    (by positivity : 0 < (1 / 2 : ℝ) * t n).trans ((lt_div_iff₀ htn).mp hgt)
  have hd_le : d n ((1 + ε) * t n) ≤ δ' :=
    apply_le_of_contProfileMixingTime_lt hanti (nonempty_of_contProfileMixingTime_pos hτ_pos)
      ((div_lt_iff₀ htn).mp hlt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn _ (by positivity))]
  exact hd_le.trans_lt hδ'_lt

/-- **Mixing-time equivalence for $[0, 1]$-valued continuous-time cut-off**: for profiles $d_n$
that are eventually antitone on $[0, \infty)$ with values in $[0, 1]$, `HasContinuousCutoff d t`
holds if and only if $0 < t_n$ eventually and $\tau_{\mathrm{cont}}(d_n, \varepsilon) / t_n \to 1$
for every $\varepsilon \in (0, 1)$. -/
theorem hasContinuousCutoff_iff_tendsto_contProfileMixingTime_div {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1) :
    HasContinuousCutoff d t ↔
      (∀ᶠ n in atTop, 0 < t n) ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          Tendsto (fun n ↦ contProfileMixingTime (d n) ε / t n) atTop (𝓝 1) := by
  refine ⟨fun hc ↦ ⟨hc.eventually_pos,
    fun ε hε ↦ hc.tendsto_contProfileMixingTime_div hd_anti hε.1 hε.2⟩, ?_⟩
  rintro ⟨ht, hmix⟩
  refine ⟨ht, fun ε hε ↦ tendsto_upper_of_tendsto_contProfileMixingTime_div ht hd_anti
    (hd_mem.mono fun _ h s hs ↦ (h s hs).1) hmix hε,
    fun ε hε0 hε1 ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  set ε' : ℝ := 1 - min (δ / 2) (1 / 2)
  have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [min_le_right (δ / 2) (1 / 2)], sub_lt_self 1 hmin_pos⟩
  have hε'_gt : 1 - δ < ε' := by
    linarith [(min_le_left (δ / 2) (1 / 2)).trans_lt (half_lt_self hδ)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (hd_mem.and
    ((hmix ε' hε'_mem).eventually (Ioi_mem_nhds (sub_lt_self 1 hε0)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htn, hmem, hgt⟩ := hN n hn
  have hs_nn : 0 ≤ (1 - ε) * t n := mul_nonneg (sub_nonneg.mpr hε1.le) htn.le
  have hd_gt : ε' < d n ((1 - ε) * t n) :=
    lt_of_lt_contProfileMixingTime hs_nn ((lt_div_iff₀ htn).mp hgt)
  have hd_le1 : d n ((1 - ε) * t n) ≤ 1 := (hmem _ hs_nn).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Asymptotic scale invariance of `HasContinuousCutoff`**: if `HasContinuousCutoff d t` holds for
eventually antitone $[0, 1]$-valued profiles and $t'_n / t_n \to 1$, then
`HasContinuousCutoff d t'` holds. -/
theorem HasContinuousCutoff.congr_scale {d : ℕ → ℝ → ℝ} {t t' : ℕ → ℝ}
    (hc : HasContinuousCutoff d t) (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1)
    (ht' : Tendsto (fun n ↦ t' n / t n) atTop (𝓝 1)) :
    HasContinuousCutoff d t' := by
  rw [hasContinuousCutoff_iff_tendsto_contProfileMixingTime_div hd_anti hd_mem]
  have ht'_pos : ∀ᶠ n in atTop, 0 < t' n := by
    filter_upwards [hc.eventually_pos,
      ht'.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n htn hgt
    exact (by positivity : 0 < (1 / 2 : ℝ) * t n).trans ((lt_div_iff₀ htn).mp hgt)
  refine ⟨ht'_pos, fun ε hε ↦ ?_⟩
  have hdiv := (hc.tendsto_contProfileMixingTime_div hd_anti hε.1 hε.2).div ht' one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hc.eventually_pos, ht'_pos] with n htn ht'n
  change (contProfileMixingTime (d n) ε / t n) / (t' n / t n) =
    contProfileMixingTime (d n) ε / t' n
  field_simp [htn.ne', ht'n.ne']

/-- **Intrinsic threshold scale equivalence**: for eventually antitone $[0, 1]$-valued profiles and
any $\varepsilon_0 \in (0, 1)$, $(d_n)$ exhibits cut-off at some scale if and only if it exhibits
cut-off at $t_n = \tau_{\mathrm{cont}}(d_n, \varepsilon_0)$. -/
theorem hasContinuousCutoff_contProfileMixingTime_iff {d : ℕ → ℝ → ℝ} {ε₀ : ℝ}
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1)
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ t, HasContinuousCutoff d t) ↔
      HasContinuousCutoff d (fun n ↦ contProfileMixingTime (d n) ε₀) :=
  ⟨fun ⟨_, hc⟩ ↦ hc.congr_scale hd_anti hd_mem
    (hc.tendsto_contProfileMixingTime_div hd_anti hε₀.1 hε₀.2),
    fun hc ↦ ⟨_, hc⟩⟩

/-- **Scale-free mixing-time ratio characterization of continuous-time cut-off**: for eventually
antitone $[0, 1]$-valued profiles, $(d_n)$ exhibits continuous-time cut-off at some scale if and
only if $\tau_{\mathrm{cont}}(d_n, 1 - \varepsilon) / \tau_{\mathrm{cont}}(d_n, \varepsilon) \to 1$
for every $\varepsilon \in (0, 1)$. -/
theorem exists_hasContinuousCutoff_iff {d : ℕ → ℝ → ℝ}
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1) :
    (∃ t, HasContinuousCutoff d t) ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ contProfileMixingTime (d n) (1 - ε) / contProfileMixingTime (d n) ε)
          atTop (𝓝 1) := by
  refine ⟨fun ⟨t, hc⟩ ε hε ↦ ?_, fun hratio ↦ ?_⟩
  · have h1 : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
    have hdiv := (hc.tendsto_contProfileMixingTime_div hd_anti h1.1 h1.2).div
      (hc.tendsto_contProfileMixingTime_div hd_anti hε.1 hε.2) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hc.eventually_pos] with n htn
    exact div_div_div_cancel_right₀ htn.ne' _ _
  · refine ⟨fun n ↦ contProfileMixingTime (d n) (1 / 2),
      (hasContinuousCutoff_iff_tendsto_contProfileMixingTime_div hd_anti hd_mem).mpr ⟨?_, ?_⟩⟩
    · have hquarter := (hratio (1 / 4) ⟨by norm_num, by norm_num⟩).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hquarter] with n hn
      have h14_pos : 0 < contProfileMixingTime (d n) (1 / 4) := by
        rcases (contProfileMixingTime_nonneg (d n) (1 / 4)).eq_or_lt with h0 | hpos
        · rw [← h0, div_zero] at hn; linarith
        · exact hpos
      have h34_pos : 0 < contProfileMixingTime (d n) (1 - 1 / 4) :=
        (by positivity : 0 < (1 / 2 : ℝ) * contProfileMixingTime (d n) (1 / 4)).trans
          ((lt_div_iff₀ h14_pos).mp hn)
      obtain ⟨s, hs0, hds⟩ := nonempty_of_contProfileMixingTime_pos h14_pos
      exact h34_pos.trans_le (contProfileMixingTime_antitone_eps (by norm_num)
        ⟨s, hs0, hds.trans (by norm_num)⟩)
    · intro ε hε
      set δ : ℝ := min ε (min (1 - ε) (1 / 4))
      have hδ_pos : 0 < δ := lt_min hε.1 (lt_min (sub_pos.mpr hε.2) (by norm_num))
      have hδ_le_q : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, hδ_le_q.trans_lt (by norm_num)⟩
      have hlo_lim := hratio δ hδ_mem
      have hhi_lim : Tendsto
          (fun n ↦ contProfileMixingTime (d n) δ / contProfileMixingTime (d n) (1 - δ))
          atTop (𝓝 1) := by
        have hinv := hlo_lim.inv₀ one_ne_zero
        rw [inv_one] at hinv
        exact hinv.congr fun n ↦ inv_div _ _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [hlo_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
          n hn
        have hδ_tpos : 0 < contProfileMixingTime (d n) δ := by
          rcases (contProfileMixingTime_nonneg (d n) δ).eq_or_lt with h0 | hpos
          · rw [← h0, div_zero] at hn; linarith
          · exact hpos
        obtain ⟨s, hs0, hds⟩ := nonempty_of_contProfileMixingTime_pos hδ_tpos
        have hε_le : contProfileMixingTime (d n) (1 - δ) ≤ contProfileMixingTime (d n) ε :=
          contProfileMixingTime_antitone_eps
            (by linarith [(min_le_right ε (min (1 - ε) (1 / 4))).trans (min_le_left _ _)])
            ⟨s, hs0, hds.trans (min_le_left _ _)⟩
        have hhalf_le : contProfileMixingTime (d n) (1 / 2) ≤ contProfileMixingTime (d n) δ :=
          contProfileMixingTime_antitone_eps (hδ_le_q.trans (by norm_num)) ⟨s, hs0, hds⟩
        have h1δ_pos : 0 < contProfileMixingTime (d n) (1 - δ) :=
          (by positivity : 0 < (1 / 2 : ℝ) * contProfileMixingTime (d n) δ).trans
            ((lt_div_iff₀ hδ_tpos).mp hn)
        have hhalf_pos : 0 < contProfileMixingTime (d n) (1 / 2) := h1δ_pos.trans_le
          (contProfileMixingTime_antitone_eps (by linarith)
            ⟨s, hs0, hds.trans (hδ_le_q.trans (by norm_num))⟩)
        exact (div_le_div_of_nonneg_right hε_le hδ_tpos.le).trans
          (div_le_div_of_nonneg_left (h1δ_pos.trans_le hε_le).le hhalf_pos hhalf_le)
      · filter_upwards [hlo_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
          n hn
        have hδ_tpos : 0 < contProfileMixingTime (d n) δ := by
          rcases (contProfileMixingTime_nonneg (d n) δ).eq_or_lt with h0 | hpos
          · rw [← h0, div_zero] at hn; linarith
          · exact hpos
        obtain ⟨s, hs0, hds⟩ := nonempty_of_contProfileMixingTime_pos hδ_tpos
        have hε_le : contProfileMixingTime (d n) ε ≤ contProfileMixingTime (d n) δ :=
          contProfileMixingTime_antitone_eps (min_le_left _ _) ⟨s, hs0, hds⟩
        have hhalf_ge : contProfileMixingTime (d n) (1 - δ) ≤ contProfileMixingTime (d n) (1 / 2) :=
          contProfileMixingTime_antitone_eps (by linarith)
            ⟨s, hs0, hds.trans (hδ_le_q.trans (by norm_num))⟩
        have h1δ_pos : 0 < contProfileMixingTime (d n) (1 - δ) :=
          (by positivity : 0 < (1 / 2 : ℝ) * contProfileMixingTime (d n) δ).trans
            ((lt_div_iff₀ hδ_tpos).mp hn)
        exact (div_le_div_of_nonneg_right hε_le (h1δ_pos.trans_le hhalf_ge).le).trans
          (div_le_div_of_nonneg_left hδ_tpos.le h1δ_pos hhalf_ge)

/-- **Two-sided window criterion for continuous-time cut-off**: if $0 < t_n$ eventually,
$w_n / t_n \to 0$, and for every $\varepsilon \in (0, 1)$ there exists $C \ge 0$ such that
$|\tau_{\mathrm{cont}}(d_n, \varepsilon) - t_n| \le C w_n$ eventually, then
`HasContinuousCutoff d t` holds. -/
theorem hasContinuousCutoff_of_abs_sub_le {d : ℕ → ℝ → ℝ} {t w : ℕ → ℝ}
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1)
    (ht : ∀ᶠ n in atTop, 0 < t n) (hwt : Tendsto (fun n ↦ w n / t n) atTop (𝓝 0))
    (hwin : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ᶠ n in atTop,
      |contProfileMixingTime (d n) ε - t n| ≤ C * w n) :
    HasContinuousCutoff d t := by
  rw [hasContinuousCutoff_iff_tendsto_contProfileMixingTime_div hd_anti hd_mem]
  refine ⟨ht, fun ε hε ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := hwin ε hε
  have hCw : Tendsto (fun n ↦ C * (w n / t n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hwt.const_mul C
  have habs : Tendsto (fun n ↦ |contProfileMixingTime (d n) ε / t n - 1|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCw
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [ht, hC] with n htn hn
    rw [show contProfileMixingTime (d n) ε / t n - 1 =
        (contProfileMixingTime (d n) ε - t n) / t n by field_simp [htn.ne'],
      abs_div, abs_of_pos htn, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn htn.le
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- **Intrinsic one-sided mixing-window criterion at an arbitrary threshold**: for profiles $d_n$
that are eventually antitone and continuous on $[0, \infty)$ with values in $[0, 1]$, attain every
threshold $\varepsilon > 0$, and satisfy $d_n(0) \to 1$, if $\varepsilon_0 \in (0, 1)$,
$w_n / \tau_{\mathrm{cont}}(d_n, \varepsilon_0) \to 0$, and for every $\varepsilon \in (0, 1)$
there exists $C \ge 0$ with $\tau_{\mathrm{cont}}(d_n, \varepsilon) -
\tau_{\mathrm{cont}}(d_n, 1 - \varepsilon) \le C w_n$ eventually, then $(d_n)$ exhibits cut-off at
$t_n = \tau_{\mathrm{cont}}(d_n, \varepsilon_0)$. -/
theorem hasContinuousCutoff_of_window_of_mem_Ioo {d : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {ε₀ : ℝ}
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_cont : ∀ᶠ n in atTop, ContinuousOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1)
    (hd_att : ∀ᶠ n in atTop, ∀ ε, 0 < ε → ∃ s, 0 ≤ s ∧ d n s ≤ ε)
    (hd0 : Tendsto (fun n ↦ d n 0) atTop (𝓝 1))
    (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hwt : Tendsto (fun n ↦ w n / contProfileMixingTime (d n) ε₀) atTop (𝓝 0))
    (hwin : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ᶠ n in atTop,
      contProfileMixingTime (d n) ε - contProfileMixingTime (d n) (1 - ε) ≤ C * w n) :
    HasContinuousCutoff d (fun n ↦ contProfileMixingTime (d n) ε₀) := by
  rw [← hasContinuousCutoff_contProfileMixingTime_iff hd_anti hd_mem hε₀,
    exists_hasContinuousCutoff_iff hd_anti hd_mem]
  intro ε hε
  set δ : ℝ := min (min ε (1 - ε)) (min ε₀ (1 - ε₀))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hε.1 (sub_pos.mpr hε.2)) (lt_min hε₀.1 (sub_pos.mpr hε₀.2))
  have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_1ε : δ ≤ 1 - ε := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_ε₀ : δ ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, hδ_le_ε₀.trans_lt hε₀.2⟩
  obtain ⟨C, _, hC⟩ := hwin δ hδ_mem
  have hCw : Tendsto (fun n ↦ C * (w n / contProfileMixingTime (d n) ε₀)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hwt.const_mul C
  have h2Cw : Tendsto (fun n ↦ 2 * (C * (w n / contProfileMixingTime (d n) ε₀)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hCw.const_mul 2
  have habs : Tendsto
      (fun n ↦ |contProfileMixingTime (d n) (1 - ε) / contProfileMixingTime (d n) ε - 1|)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2Cw
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hd_cont, hd_att, hd0.eventually (Ioi_mem_nhds hε₀.2),
      hC, hCw.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hcont hatt hd0_gt hCn hCw_lt
    have hτε₀_pos : 0 < contProfileMixingTime (d n) ε₀ :=
      contProfileMixingTime_pos hcont (hatt ε₀ hε₀.1) hd0_gt
    have hε₀_le_δ : contProfileMixingTime (d n) ε₀ ≤ contProfileMixingTime (d n) δ :=
      contProfileMixingTime_antitone_eps hδ_le_ε₀ (hatt δ hδ_pos)
    have h1δ_le_ε : contProfileMixingTime (d n) (1 - δ) ≤ contProfileMixingTime (d n) ε :=
      contProfileMixingTime_antitone_eps (by linarith) (hatt ε hε.1)
    have hε_le_δ : contProfileMixingTime (d n) ε ≤ contProfileMixingTime (d n) δ :=
      contProfileMixingTime_antitone_eps hδ_le_ε (hatt δ hδ_pos)
    have h1δ_le_1ε : contProfileMixingTime (d n) (1 - δ) ≤ contProfileMixingTime (d n) (1 - ε) :=
      contProfileMixingTime_antitone_eps (by linarith) (hatt (1 - ε) (sub_pos.mpr hε.2))
    have h1ε_le_δ : contProfileMixingTime (d n) (1 - ε) ≤ contProfileMixingTime (d n) δ :=
      contProfileMixingTime_antitone_eps hδ_le_1ε (hatt δ hδ_pos)
    have hCw_half : C * w n < (1 / 2) * contProfileMixingTime (d n) ε₀ := by
      have h1 := (div_lt_iff₀ hτε₀_pos).mp (by rwa [← mul_div_assoc] at hCw_lt)
      linarith
    have hε_ge_half : (1 / 2) * contProfileMixingTime (d n) ε₀ ≤
        contProfileMixingTime (d n) ε := by linarith
    have hε_pos : 0 < contProfileMixingTime (d n) ε :=
      lt_of_lt_of_le (by positivity) hε_ge_half
    have hdiff_le : |contProfileMixingTime (d n) (1 - ε) - contProfileMixingTime (d n) ε| ≤
        C * w n := (abs_le.mpr ⟨by linarith, by linarith⟩).trans hCn
    have hCw_nn : 0 ≤ C * w n := (abs_nonneg _).trans hdiff_le
    rw [show contProfileMixingTime (d n) (1 - ε) / contProfileMixingTime (d n) ε - 1 =
        (contProfileMixingTime (d n) (1 - ε) - contProfileMixingTime (d n) ε) /
          contProfileMixingTime (d n) ε by field_simp [hε_pos.ne'],
      abs_div, abs_of_pos hε_pos]
    calc |contProfileMixingTime (d n) (1 - ε) - contProfileMixingTime (d n) ε| /
          contProfileMixingTime (d n) ε
        ≤ (C * w n) / ((1 / 2) * contProfileMixingTime (d n) ε₀) :=
          (div_le_div_of_nonneg_right hdiff_le hε_pos.le).trans
            (div_le_div_of_nonneg_left hCw_nn (by positivity) hε_ge_half)
      _ = 2 * (C * (w n / contProfileMixingTime (d n) ε₀)) := by
          field_simp [hτε₀_pos.ne']
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- **Intrinsic one-sided mixing-window criterion for continuous-time cut-off**: for profiles $d_n$
that are eventually antitone and continuous on $[0, \infty)$ with values in $[0, 1]$, attain every
threshold $\varepsilon > 0$, and satisfy $d_n(0) \to 1$, if
$w_n / \tau_{\mathrm{cont}}(d_n, 1 / 4) \to 0$ and for every $\varepsilon \in (0, 1)$ there exists
$C \ge 0$ with $\tau_{\mathrm{cont}}(d_n, \varepsilon) -
\tau_{\mathrm{cont}}(d_n, 1 - \varepsilon) \le C w_n$ eventually, then $(d_n)$ exhibits cut-off at
$t_n = \tau_{\mathrm{cont}}(d_n, 1 / 4)$. -/
theorem hasContinuousCutoff_of_window {d : ℕ → ℝ → ℝ} {w : ℕ → ℝ}
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_cont : ∀ᶠ n in atTop, ContinuousOn (d n) (Set.Ici 0))
    (hd_mem : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d n s ∈ Set.Icc 0 1)
    (hd_att : ∀ᶠ n in atTop, ∀ ε, 0 < ε → ∃ s, 0 ≤ s ∧ d n s ≤ ε)
    (hd0 : Tendsto (fun n ↦ d n 0) atTop (𝓝 1))
    (hwt : Tendsto (fun n ↦ w n / contProfileMixingTime (d n) (1 / 4)) atTop (𝓝 0))
    (hwin : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ᶠ n in atTop,
      contProfileMixingTime (d n) ε - contProfileMixingTime (d n) (1 - ε) ≤ C * w n) :
    HasContinuousCutoff d (fun n ↦ contProfileMixingTime (d n) (1 / 4)) :=
  hasContinuousCutoff_of_window_of_mem_Ioo hd_anti hd_cont hd_mem hd_att hd0
    ⟨by norm_num, by norm_num⟩ hwt hwin

end ContinuousCutoff

/-! ### Continuous-Time Peres Product Condition Necessity -/

section ContinuousPeresProduct

private lemma tendsto_mul_atTop_of_exp_lower_bound {d : ℕ → ℝ → ℝ} {t γ : ℕ → ℝ} {c₀ : ℝ}
    (ht : ∀ᶠ n in atTop, 0 < t n)
    (hup : Tendsto (fun n ↦ d n ((1 + 1) * t n)) atTop (𝓝 0))
    (hc₀ : 0 < c₀) (hbound : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → c₀ * Real.exp (-γ n * s) ≤ d n s) :
    Tendsto (fun n ↦ γ n * t n) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (hbound.and
    (hup.eventually (Iio_mem_nhds (show 0 < c₀ * Real.exp (-2 * B) by positivity)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htn, hbd, hdn⟩ := hN n hn
  have hlt : c₀ * Real.exp (-γ n * ((1 + 1) * t n)) < c₀ * Real.exp (-2 * B) :=
    (hbd ((1 + 1) * t n) (by positivity)).trans_lt hdn
  have hexp := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hlt hc₀.le)
  linarith

/-- **Continuous-time Peres product condition at the cut-off scale**: if `HasContinuousCutoff d t`
holds and eventually $c_0 e^{-\gamma_n s} \le d_n(s)$ for all $s \ge 0$ ($c_0 > 0$), then
$\gamma_n t_n \to \infty$. -/
theorem HasContinuousCutoff.tendsto_mul_atTop {d : ℕ → ℝ → ℝ} {t γ : ℕ → ℝ} {c₀ : ℝ}
    (hc : HasContinuousCutoff d t) (hc₀ : 0 < c₀)
    (hbound : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → c₀ * Real.exp (-γ n * s) ≤ d n s) :
    Tendsto (fun n ↦ γ n * t n) atTop atTop :=
  tendsto_mul_atTop_of_exp_lower_bound hc.eventually_pos (hc.tendsto_upper zero_lt_one) hc₀ hbound

/-- **Continuous-time Peres product condition at the mixing time**: if eventually antitone profiles
$d_n$ satisfy `HasContinuousCutoff d t` and eventually $c_0 e^{-\gamma_n s} \le d_n(s)$ for all
$s \ge 0$ ($c_0 > 0$), then $\gamma_n \tau_{\mathrm{cont}}(d_n, \varepsilon) \to \infty$ for every
$\varepsilon \in (0, 1)$. -/
theorem HasContinuousCutoff.tendsto_mul_contProfileMixingTime_atTop {d : ℕ → ℝ → ℝ} {t γ : ℕ → ℝ}
    {c₀ ε : ℝ} (hc : HasContinuousCutoff d t)
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0)) (hc₀ : 0 < c₀)
    (hbound : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → c₀ * Real.exp (-γ n * s) ≤ d n s)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ γ n * contProfileMixingTime (d n) ε) atTop atTop := by
  refine (Tendsto.pos_mul_atTop zero_lt_one (hc.tendsto_contProfileMixingTime_div hd_anti hε0 hε1)
    (hc.tendsto_mul_atTop hc₀ hbound)).congr' ?_
  filter_upwards [hc.eventually_pos] with n htn
  field_simp [htn.ne']

end ContinuousPeresProduct

/-! ### Unbounded-Profile Continuous Cut-off and Metric Transfer -/

section UnboundedCutoffAndTransfer

/-- **Unbounded-profile continuous-time cut-off** at scale $t_n$: eventually $0 < t_n$,
$d_n((1 + \varepsilon) t_n) \to 0$ for all $\varepsilon > 0$, and
$d_n((1 - \varepsilon) t_n) \to +\infty$ for all $\varepsilon \in (0, 1)$. -/
@[expose] def HasUnboundedContinuousCutoff (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < t n) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop atTop)

/-- Unfolding formula for `ProbabilityTheory.HasUnboundedContinuousCutoff`. -/
theorem hasUnboundedContinuousCutoff_def (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ) :
    HasUnboundedContinuousCutoff d t =
      ((∀ᶠ n in atTop, 0 < t n) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop atTop)) := rfl

/-- Defining characterization of `ProbabilityTheory.HasUnboundedContinuousCutoff`. -/
theorem hasUnboundedContinuousCutoff_iff {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ} :
    HasUnboundedContinuousCutoff d t ↔
      (∀ᶠ n in atTop, 0 < t n) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop atTop) := Iff.rfl

/-- Under `HasUnboundedContinuousCutoff d t`, the cut-off scale is eventually strictly positive. -/
theorem HasUnboundedContinuousCutoff.eventually_pos {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (h : HasUnboundedContinuousCutoff d t) : ∀ᶠ n in atTop, 0 < t n := h.1

/-- Under `HasUnboundedContinuousCutoff d t`, $d_n((1 + \varepsilon) t_n) \to 0$ for
$\varepsilon > 0$. -/
theorem HasUnboundedContinuousCutoff.tendsto_upper {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (h : HasUnboundedContinuousCutoff d t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ d n ((1 + ε) * t n)) atTop (𝓝 0) := h.2.1 ε hε

/-- Under `HasUnboundedContinuousCutoff d t`, $d_n((1 - \varepsilon) t_n) \to +\infty$ for
$\varepsilon \in (0, 1)$. -/
theorem HasUnboundedContinuousCutoff.tendsto_lower {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (h : HasUnboundedContinuousCutoff d t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ d n ((1 - ε) * t n)) atTop atTop := h.2.2 ε hε0 hε1

/-- **Peres product condition for unbounded cut-off**: if `HasUnboundedContinuousCutoff d t` holds
and eventually $c_0 e^{-\gamma_n s} \le d_n(s)$ for all $s \ge 0$ ($c_0 > 0$), then
$\gamma_n t_n \to \infty$. -/
theorem HasUnboundedContinuousCutoff.tendsto_mul_atTop {d : ℕ → ℝ → ℝ} {t γ : ℕ → ℝ} {c₀ : ℝ}
    (hc : HasUnboundedContinuousCutoff d t) (hc₀ : 0 < c₀)
    (hbound : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → c₀ * Real.exp (-γ n * s) ≤ d n s) :
    Tendsto (fun n ↦ γ n * t n) atTop atTop :=
  tendsto_mul_atTop_of_exp_lower_bound hc.eventually_pos (hc.tendsto_upper zero_lt_one) hc₀ hbound

/-- **Mixing-time convergence under unbounded continuous-time cut-off**: if
`HasUnboundedContinuousCutoff d t` holds and $d_n$ is eventually antitone on $[0, \infty)$, then
$\tau_{\mathrm{cont}}(d_n, \varepsilon) / t_n \to 1$ for every $\varepsilon > 0$. -/
theorem HasUnboundedContinuousCutoff.tendsto_contProfileMixingTime_div {d : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (hc : HasUnboundedContinuousCutoff d t)
    (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ contProfileMixingTime (d n) ε / t n) atTop (𝓝 1) :=
  tendsto_contProfileMixingTime_div_of_bounds hc.eventually_pos hd_anti
    (fun _ hη0 _ ↦ (hc.tendsto_upper hη0).eventually (Iio_mem_nhds hε))
    (fun _ hη0 hη1 ↦ (hc.tendsto_lower hη0 hη1).eventually (eventually_gt_atTop ε))

/-- **Mixing-time equivalence for unbounded continuous-time cut-off**: for profiles $d_n$ that are
eventually antitone and nonnegative on $[0, \infty)$, `HasUnboundedContinuousCutoff d t` holds if
and only if $0 < t_n$ eventually and $\tau_{\mathrm{cont}}(d_n, \varepsilon) / t_n \to 1$ for every
$\varepsilon > 0$. -/
theorem hasUnboundedContinuousCutoff_iff_tendsto_contProfileMixingTime_div {d : ℕ → ℝ → ℝ}
    {t : ℕ → ℝ} (hd_anti : ∀ᶠ n in atTop, AntitoneOn (d n) (Set.Ici 0))
    (hd_nn : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → 0 ≤ d n s) :
    HasUnboundedContinuousCutoff d t ↔
      (∀ᶠ n in atTop, 0 < t n) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ contProfileMixingTime (d n) ε / t n) atTop (𝓝 1) := by
  refine ⟨fun hc ↦ ⟨hc.eventually_pos,
    fun _ hε ↦ hc.tendsto_contProfileMixingTime_div hd_anti hε⟩, ?_⟩
  rintro ⟨ht, hmix⟩
  refine ⟨ht, fun ε hε ↦ tendsto_upper_of_tendsto_contProfileMixingTime_div ht hd_anti hd_nn
    (fun δ hδ ↦ hmix δ hδ.1) hε, fun ε hε0 hε1 ↦ Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.and ((hmix M hM_pos).eventually (Ioi_mem_nhds (sub_lt_self 1 hε0))))
  refine ⟨N, fun n hn ↦ (le_max_left B 1).trans ?_⟩
  obtain ⟨htn, hgt⟩ := hN n hn
  have hs_nn : 0 ≤ (1 - ε) * t n := mul_nonneg (sub_nonneg.mpr hε1.le) htn.le
  exact (lt_of_lt_contProfileMixingTime hs_nn ((lt_div_iff₀ htn).mp hgt)).le

/-- **$[0, 1]$-domination metric transfer**: if `HasContinuousCutoff d₁ t` holds, eventually
$d_{1,n}(s) \le d_{2,n}(s) \le 1$ for all $s \ge 0$, and $d_{2,n}((1 + \varepsilon) t_n) \to 0$ for
every $\varepsilon > 0$, then `HasContinuousCutoff d₂ t` holds. -/
theorem HasContinuousCutoff.of_le_of_tendsto_upper {d₁ d₂ : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    (hc₁ : HasContinuousCutoff d₁ t)
    (hdom : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d₁ n s ≤ d₂ n s ∧ d₂ n s ≤ 1)
    (hup₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d₂ n ((1 + ε) * t n)) atTop (𝓝 0)) :
    HasContinuousCutoff d₂ t := by
  refine ⟨hc₁.eventually_pos, hup₂, fun ε hε0 hε1 ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hc₁.tendsto_lower hε0 hε1) tendsto_const_nhds
    ?_ ?_
  · filter_upwards [hc₁.eventually_pos, hdom] with n htn hdn
    exact (hdn ((1 - ε) * t n) (mul_nonneg (sub_nonneg.mpr hε1.le) htn.le)).1
  · filter_upwards [hc₁.eventually_pos, hdom] with n htn hdn
    exact (hdn ((1 - ε) * t n) (mul_nonneg (sub_nonneg.mpr hε1.le) htn.le)).2

/-- **Unbounded blow-up metric transfer (left-neighborhood form)**: if $0 < t_n$ eventually,
$d_{1,n}((1 - \varepsilon) t_n) \to 1^-$ for every $\varepsilon \in (0, 1)$,
$\varphi(x) \to +\infty$ as $x \to 1^-$,
eventually $d_{1,n}(s) < 1 \implies \varphi(d_{1,n}(s)) \le d_{2,n}(s)$ for all $s \ge 0$, and
$d_{2,n}((1 + \varepsilon) t_n) \to 0$ for every $\varepsilon > 0$, then
`HasUnboundedContinuousCutoff d₂ t` holds. -/
theorem hasUnboundedContinuousCutoff_of_tendsto_nhdsWithin {d₁ d₂ : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    {φ : ℝ → ℝ} (ht : ∀ᶠ n in atTop, 0 < t n)
    (hlo₁ : ∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ d₁ n ((1 - ε) * t n)) atTop (𝓝[<] 1))
    (hφ : Tendsto φ (𝓝[<] 1) atTop)
    (hcomp : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d₁ n s < 1 → φ (d₁ n s) ≤ d₂ n s)
    (hup₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d₂ n ((1 + ε) * t n)) atTop (𝓝 0)) :
    HasUnboundedContinuousCutoff d₂ t := by
  refine ⟨ht, hup₂, fun ε hε0 hε1 ↦ ?_⟩
  have hlt₁ : ∀ᶠ n in atTop, d₁ n ((1 - ε) * t n) < 1 :=
    (tendsto_nhdsWithin_iff.mp (hlo₁ ε hε0 hε1)).2
  refine Filter.tendsto_atTop_mono' atTop ?_ (hφ.comp (hlo₁ ε hε0 hε1))
  filter_upwards [ht, hcomp, hlt₁] with n htn hc hn
  exact hc ((1 - ε) * t n) (mul_nonneg (sub_nonneg.mpr hε1.le) htn.le) hn

/-- **Unbounded blow-up metric transfer from `HasContinuousCutoff`**: if `HasContinuousCutoff d₁ t`
holds with eventually $d_{1,n}(s) < 1$ for all $s > 0$, $\varphi(x) \to +\infty$ as $x \to 1^-$,
eventually $d_{1,n}(s) < 1 \implies \varphi(d_{1,n}(s)) \le d_{2,n}(s)$ for all $s \ge 0$, and
$d_{2,n}((1 + \varepsilon) t_n) \to 0$ for every $\varepsilon > 0$, then
`HasUnboundedContinuousCutoff d₂ t` holds. -/
theorem HasContinuousCutoff.hasUnboundedContinuousCutoff_of_lt_one {d₁ d₂ : ℕ → ℝ → ℝ} {t : ℕ → ℝ}
    {φ : ℝ → ℝ} (hc₁ : HasContinuousCutoff d₁ t)
    (hlt₁ : ∀ᶠ n in atTop, ∀ s, 0 < s → d₁ n s < 1)
    (hφ : Tendsto φ (𝓝[<] 1) atTop)
    (hcomp : ∀ᶠ n in atTop, ∀ s, 0 ≤ s → d₁ n s < 1 → φ (d₁ n s) ≤ d₂ n s)
    (hup₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ d₂ n ((1 + ε) * t n)) atTop (𝓝 0)) :
    HasUnboundedContinuousCutoff d₂ t := by
  refine hasUnboundedContinuousCutoff_of_tendsto_nhdsWithin hc₁.eventually_pos
    (fun ε hε0 hε1 ↦ tendsto_nhdsWithin_iff.mpr ⟨hc₁.tendsto_lower hε0 hε1, ?_⟩) hφ hcomp hup₂
  filter_upwards [hc₁.eventually_pos, hlt₁] with n htn hlt
  exact hlt ((1 - ε) * t n) (mul_pos (sub_pos.mpr hε1) htn)

end UnboundedCutoffAndTransfer

/-! ### Canonical Continuous-Time Cut-off and Non-Cut-off Witnesses -/

section Witnesses

/-- **Logistic bounded cut-off witness**: $d_n(t) = (1 + e^{n(t - 1)})^{-1}$ exhibits
scale-invariant continuous-time cut-off at constant unit scale $t_n = 1$. -/
theorem hasContinuousCutoff_logistic :
    HasContinuousCutoff (fun n t ↦ 1 / (1 + Real.exp ((n : ℝ) * (t - 1)))) (fun _ ↦ 1) := by
  refine ⟨Eventually.of_forall fun _ ↦ zero_lt_one, fun ε hε ↦ ?_, fun ε hε0 _ ↦ ?_⟩
  · have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hε
    have hexp : Tendsto (fun n : ℕ ↦ 1 + Real.exp ((n : ℝ) * ε)) atTop atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp hlin)
    refine hexp.inv_tendsto_atTop.congr fun n ↦ ?_
    dsimp only [Pi.inv_apply]
    rw [mul_one, add_sub_cancel_left, one_div]
  · have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hε0
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ε))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hden : Tendsto (fun n : ℕ ↦ 1 + Real.exp (-((n : ℝ) * ε))) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hexp0
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (1 + Real.exp (-((n : ℝ) * ε)))) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      rw [div_one] at h
      exact h
    exact hinv.congr fun n ↦ by
      dsimp only
      rw [show (n : ℝ) * ((1 - ε) * 1 - 1) = -((n : ℝ) * ε) by ring]

/-- Nontrivial positive witness: there exist antitone continuous-time profiles exhibiting
`HasContinuousCutoff`. -/
theorem exists_hasContinuousCutoff :
    ∃ (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ n, AntitoneOn (d n) (Set.Ici 0)) ∧ HasContinuousCutoff d t :=
  ⟨fun n t ↦ 1 / (1 + Real.exp ((n : ℝ) * (t - 1))), fun _ ↦ 1, fun n a _ b _ hab ↦ by
    have hexp : Real.exp ((n : ℝ) * (a - 1)) ≤ Real.exp ((n : ℝ) * (b - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hab 1) (Nat.cast_nonneg n))
    exact one_div_le_one_div_of_le (by positivity) (by linarith),
    hasContinuousCutoff_logistic⟩

/-- **Exponential unbounded cut-off witness**: $d_n(t) = e^{-n(t - 1)}$ exhibits unbounded
continuous-time cut-off at constant unit scale $t_n = 1$. -/
theorem hasUnboundedContinuousCutoff_exp :
    HasUnboundedContinuousCutoff (fun n t ↦ Real.exp (-(n : ℝ) * (t - 1))) (fun _ ↦ 1) := by
  refine ⟨Eventually.of_forall fun _ ↦ zero_lt_one, fun ε hε ↦ ?_, fun ε hε0 _ ↦ ?_⟩
  · have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hε
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun n ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring
  · have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hε0
    exact (Real.tendsto_exp_atTop.comp hlin).congr fun n ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring

/-- Nontrivial positive witness: there exist antitone continuous-time profiles exhibiting
`HasUnboundedContinuousCutoff`. -/
theorem exists_hasUnboundedContinuousCutoff :
    ∃ (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ),
      (∀ n, AntitoneOn (d n) (Set.Ici 0)) ∧ HasUnboundedContinuousCutoff d t :=
  ⟨fun n t ↦ Real.exp (-(n : ℝ) * (t - 1)), fun _ ↦ 1, fun n a _ b _ hab ↦
    Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]),
    hasUnboundedContinuousCutoff_exp⟩

/-- Exact mixing time for the pure exponential profile $t \mapsto e^{-t}$: for
$\varepsilon \in (0, 1]$, $\tau_{\mathrm{cont}}(t \mapsto e^{-t}, \varepsilon) = -\log \varepsilon$.
-/
theorem contProfileMixingTime_exp_neg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    contProfileMixingTime (fun t ↦ Real.exp (-t)) ε = -Real.log ε := by
  have hlog_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
  have hatt : Real.exp (-(-Real.log ε)) ≤ ε := by rw [neg_neg, Real.exp_log hε0]
  refine le_antisymm (contProfileMixingTime_le_of_le hlog_nn hatt) ?_
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hle := apply_contProfileMixingTime_le hcont ⟨-Real.log ε, hlog_nn, hatt⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  linarith

/-- **Pure exponential-decay non-cut-off witness**: $d_n(t) = e^{-t}$ does not exhibit
`HasContinuousCutoff` at any scale $t_n$. -/
theorem not_exists_hasContinuousCutoff_exp_neg :
    ¬ ∃ t, HasContinuousCutoff (fun _ t ↦ Real.exp (-t)) t := by
  have hanti : ∀ᶠ _ : ℕ in atTop, AntitoneOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) :=
    Eventually.of_forall fun _ _ _ _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab)
  have hmem : ∀ᶠ _ : ℕ in atTop, ∀ s, 0 ≤ s → Real.exp (-s) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ s hs ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  rw [exists_hasContinuousCutoff_iff hanti hmem]
  intro hratio
  have hlim := hratio (1 / 3) ⟨by norm_num, by norm_num⟩
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    contProfileMixingTime_exp_neg (by norm_num) (by norm_num),
    contProfileMixingTime_exp_neg (by norm_num) (by norm_num), tendsto_const_nhds_iff] at hlim
  have hden_ne : -Real.log (1 / 3) ≠ 0 :=
    (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))).ne'
  have hlog_eq : Real.log (2 / 3) = Real.log (1 / 3) := by
    have h1 := (div_eq_one_iff_eq hden_ne).mp hlim
    linarith
  have heq : (2 / 3 : ℝ) = 1 / 3 :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) hlog_eq
  norm_num at heq

/-- Nontrivial negative witness: there exist antitone $[0, 1]$-valued continuous-time profiles
exhibiting no `HasContinuousCutoff`. -/
theorem exists_not_exists_hasContinuousCutoff :
    ∃ d : ℕ → ℝ → ℝ, (∀ n, AntitoneOn (d n) (Set.Ici 0)) ∧ ¬ ∃ t, HasContinuousCutoff d t :=
  ⟨fun _ t ↦ Real.exp (-t), fun _ _ _ _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab),
    not_exists_hasContinuousCutoff_exp_neg⟩

/-- **Unbounded non-cut-off witness**: $d_n(t) = e^{-t}$ does not exhibit
`HasUnboundedContinuousCutoff` at any scale $t_n$. -/
theorem not_exists_hasUnboundedContinuousCutoff_exp_neg :
    ¬ ∃ t, HasUnboundedContinuousCutoff (fun _ t ↦ Real.exp (-t)) t := by
  rintro ⟨t, hc⟩
  obtain ⟨n, htn, hgt⟩ := (hc.eventually_pos.and
    ((hc.tendsto_lower (ε := 1 / 2) (by norm_num) (by norm_num)).eventually
      (eventually_gt_atTop (1 : ℝ)))).exists
  have hle : Real.exp (-((1 - (1 / 2 : ℝ)) * t n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith

/-- Nontrivial negative witness: there exist antitone continuous-time profiles exhibiting no
`HasUnboundedContinuousCutoff`. -/
theorem exists_not_exists_hasUnboundedContinuousCutoff :
    ∃ d : ℕ → ℝ → ℝ,
      (∀ n, AntitoneOn (d n) (Set.Ici 0)) ∧ ¬ ∃ t, HasUnboundedContinuousCutoff d t :=
  ⟨fun _ t ↦ Real.exp (-t), fun _ _ _ _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg hab),
    not_exists_hasUnboundedContinuousCutoff_exp_neg⟩

end Witnesses

end ProbabilityTheory
