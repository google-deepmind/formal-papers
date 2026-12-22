module

public import PaperLib.Dynamics.Complex.GreenFunction
public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Dynamics.Complex.Multiplier.Invariance
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
import TauCeti.Analysis.Complex.Conformal.GlobalBranch
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Periodic-Point Multipliers of Post-Critically Finite Complex Polynomials

This module proves the periodic-point multiplier dichotomy for post-critically finite complex
polynomials of degree at least $2$ (J. Milnor, *Dynamics in One Complex Variable*, 3rd ed.,
Princeton University Press, 2006, Corollary 14.5 / Theorem 19.6) under standard Lean axioms: every
$m$-periodic point $z_0 \in \mathbb{C}$ ($m \ge 1$) of a post-critically finite polynomial
$P \in \mathbb{C}[X]$ with $\mathrm{natDegree}(P) \ge 2$ is either superattracting or repelling.

## Main declarations

- `Polynomial.mem_criticalPoints_polyIterate_iff`,
  `Polynomial.postCriticalSet_polyIterate_subset`, `Polynomial.IsPostcriticallyFinite.polyIterate`
- `Polynomial.exists_analyticOnNhd_comp_eval_eq`, `Polynomial.exists_analyticOnNhd_rightInvOn`,
  `Polynomial.IsPostcriticallyFinite.exists_analyticOnNhd_iterate_inv`
- `Polynomial.IsPostcriticallyFinite.one_lt_norm_fixedPtMultiplier_of_ne_zero`,
  `Polynomial.IsPostcriticallyFinite.isSuperattractingFixedPt_or_isRepellingFixedPt`,
  `Polynomial.IsPostcriticallyFinite.one_lt_norm_periodicMultiplier_of_ne_zero`,
  `Polynomial.IsPostcriticallyFinite.isSuperattractingPeriodicPt_or_isRepellingPeriodicPt`,
  `Polynomial.IsPostcriticallyFinite.not_isIndifferentPeriodicPt`,
  `Polynomial.IsPostcriticallyFinite.not_isParabolicPeriodicPt`,
  `Polynomial.IsPostcriticallyFinite.isSuperattractingPeriodicPt_of_isAttractingPeriodicPt`
- `Polynomial.isPostcriticallyFinite_X_sq_sub_two`, `Polynomial.isRepellingFixedPt_X_sq_sub_two`,
  `Polynomial.not_isPostcriticallyFinite_half_smul_X_add_X_sq`,
  `Polynomial.exists_isPostcriticallyFinite_periodicPt_witnesses`

## References

* Van Tu Le, *Fixed points of Koch's maps*, arXiv:2110.09340 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace Polynomial

section IteratePostCriticalSet

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, an element $c \in R$ lies in $\mathrm{Crit}(P^{[m]})$ iff
$P^{[j]}(c) \in \mathrm{Crit}(P)$ for some $0 \le j < m$. -/
theorem mem_criticalPoints_polyIterate_iff (P : R[X]) (m : ℕ) (c : R) :
    c ∈ (P.polyIterate m).criticalPoints ↔ ∃ j < m, P.eval^[j] c ∈ P.criticalPoints := by
  rw [mem_criticalPoints, eval_derivative_polyIterate, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, mem_criticalPoints]

/-- Over an integral domain $R$, the post-critical set of $P^{[m]}$ is contained in $P_P$. -/
theorem postCriticalSet_polyIterate_subset (P : R[X]) (m : ℕ) :
    (P.polyIterate m).postCriticalSet ⊆ P.postCriticalSet := by
  intro z hz; obtain ⟨n, hn, c, hc, rfl⟩ := mem_postCriticalSet.mp hz
  obtain ⟨j, hjm, hjc⟩ := (mem_criticalPoints_polyIterate_iff P m c).mp hc
  have heval : (P.polyIterate m).eval = P.eval^[m] := _root_.funext fun x ↦ eval_polyIterate P m x
  have hle : j < m * n := lt_of_lt_of_le hjm (Nat.le_mul_of_pos_right m hn)
  rw [heval, ← Function.iterate_mul]
  refine mem_postCriticalSet.mpr ⟨m * n - j, by omega, P.eval^[j] c, hjc, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle.le]

/-- Over an integral domain $R$, every polynomial iterate of a post-critically finite polynomial
is post-critically finite. -/
theorem IsPostcriticallyFinite.polyIterate {P : R[X]} (hP : P.IsPostcriticallyFinite) (m : ℕ) :
    (P.polyIterate m).IsPostcriticallyFinite :=
  isPostcriticallyFinite_iff.mpr ((isPostcriticallyFinite_iff.mp hP).subset
    (postCriticalSet_polyIterate_subset P m))

end IteratePostCriticalSet

section GlobalAnalyticInverseBranches

open Filter Metric Set Topology

private lemma analyticAt_eval_complex (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ P.eval z :=
  (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) z trivial

private lemma isCompact_setOf_norm_eval_sub_le {P : ℂ[X]} (hd : 1 ≤ P.natDegree) (w₀ : ℂ) :
    IsCompact {u : ℂ | ‖P.eval u - w₀‖ ≤ 1} := by
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mp
    ((tendsto_atTop.mp (P.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hd)
      tendsto_norm_cobounded_atTop)) (‖w₀‖ + 2))
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := max R 0)).subset fun u (hu : ‖_‖ ≤ 1) ↦ ?_)
  rw [mem_closedBall, dist_zero_right]; by_contra hlt
  have hRu : R ≤ ‖u‖ := (le_max_left R 0).trans (le_of_not_ge hlt)
  have hge : ‖w₀‖ + 2 ≤ ‖P.eval u‖ := hR (by simpa [mem_ball, dist_zero_right, not_lt] using hRu)
  linarith [norm_le_insert' (P.eval u) w₀]

private lemma exists_local_poly_branch {P : ℂ[X]} {U : Set ℂ} (hUo : IsOpen U) {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ U) {sStar uStar : ℂ} (hs : sStar ∈ U) (heval : P.eval uStar = φ sStar)
    (hderiv : P.derivative.eval uStar ≠ 0) :
    ∃ (rs ru : ℝ) (G : ℂ → ℂ), 0 < rs ∧ 0 < ru ∧ ball sStar rs ⊆ U ∧
      AnalyticOnNhd ℂ G (ball sStar rs) ∧ G sStar = uStar ∧
      (∀ s ∈ ball sStar rs, P.eval (G s) = φ s) ∧
      ∀ s ∈ ball sStar rs, ∀ z ∈ ball uStar ru, P.eval z = φ s → z = G s := by
  let F : ℂ × ℂ → ℂ := fun p ↦ P.eval p.2 - φ p.1
  have hF_an : AnalyticAt ℂ F (sStar, uStar) :=
    ((analyticAt_eval_complex P uStar).comp_of_eq analyticAt_snd rfl).sub
      ((hφ sStar hs).comp_of_eq analyticAt_fst rfl)
  have hF_deriv : _root_.deriv (fun z ↦ F (sStar, z)) uStar ≠ 0 := by
    rwa [show _root_.deriv (fun z ↦ P.eval z - φ sStar) uStar = P.derivative.eval uStar by
      rw [deriv_sub_const, Polynomial.deriv]]
  obtain ⟨G, hG_an, hG_pt, hG_eq, hG_uniq⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff (sub_eq_zero.mpr heval) hF_deriv
  obtain ⟨r₁, hr₁, hG_ball⟩ := hG_an.exists_ball_analyticOnNhd
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hG_uniq
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_iff⟩ := hG_uniq
  obtain ⟨rs, hrs, hrs_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (ball_mem_nhds sStar hr₁)
    (Filter.inter_mem (hUo.mem_nhds hs) (Filter.inter_mem hG_eq hp₁)))
  obtain ⟨ru, hru, hru_p₂⟩ := Metric.mem_nhds_iff.mp hp₂
  exact ⟨rs, ru, G, hrs, hru, fun s hs' ↦ (hrs_sub hs').2.1,
    hG_ball.mono fun s hs' ↦ (hrs_sub hs').1, hG_pt,
    fun s hs' ↦ sub_eq_zero.mp (hrs_sub hs').2.2.1,
    fun s hs' z hz hPz ↦ ((hp_iff (hrs_sub hs').2.2.2 (hru_p₂ hz)).mp (sub_eq_zero.mpr hPz)).symm⟩

private lemma eventuallyEq_comp_eval_along {P : ℂ[X]} {c : unitInterval → ℂ} {U : Set ℂ}
    (hcU : ∀ t, c t ∈ U) {φ h₀ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ U)
    (heq₀ : ∀ᶠ s in 𝓝 (c 0), P.eval (h₀ s) = φ s) {T : unitInterval} {f : unitInterval → ℂ → ℂ}
    (hf : TauCeti.IsAnalyticContinuationAlong f c (Iic T)) (hf0 : f 0 =ᶠ[𝓝 (c 0)] h₀)
    {t : unitInterval} (ht : t ∈ Iic T) : (fun s ↦ P.eval (f t s)) =ᶠ[𝓝 (c t)] φ :=
  ({ continuousOn := hf.continuousOn
     analyticAt := fun u hu ↦ (analyticAt_eval_complex P _).comp (hf.analyticAt u hu)
     locallyEq := fun u hu ↦ (hf.locallyEq u hu).mono fun _ hv ↦ hv.fun_comp P.eval } :
    TauCeti.IsAnalyticContinuationAlong (fun u s ↦ P.eval (f u s)) c (Iic T)).eventuallyEq
    (TauCeti.IsAnalyticContinuationAlong.const hf.continuousOn fun u _ ↦ hφ (c u) (hcU u))
    isPreconnected_Iic (unitInterval.nonneg T) ht ((hf0.fun_comp P.eval).trans heq₀)

private lemma step_continuation_Iic {c : unitInterval → ℂ} (hc : Continuous c) {h₀ G : ℂ → ℂ}
    {sStar : ℂ} {rs : ℝ} (hG : AnalyticOnNhd ℂ G (ball sStar rs)) {t₁ t₂ : unitInterval}
    (ht₁₂ : t₁ ≤ t₂) {f₁ : unitInterval → ℂ → ℂ}
    (hf₁ : TauCeti.IsAnalyticContinuationAlong f₁ c (Iic t₁)) (hf₁0 : f₁ 0 =ᶠ[𝓝 (c 0)] h₀)
    (hc_ball : ∀ t ∈ Icc t₁ t₂, c t ∈ ball sStar rs) (h_agree : f₁ t₁ =ᶠ[𝓝 (c t₁)] G) :
    ∃ f₂ : unitInterval → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong f₂ c (Iic t₂) ∧ f₂ 0 =ᶠ[𝓝 (c 0)] h₀ := by
  classical
  let f₂ : unitInterval → ℂ → ℂ := fun t ↦ if t ≤ t₁ then f₁ t else G
  have hleft : TauCeti.IsAnalyticContinuationAlong f₂ c (Iic t₁) :=
    hf₁.congr fun t (ht : t ≤ t₁) ↦ by
      simp only [f₂, ite_eq_left_iff.mpr fun h ↦ absurd ht h, Filter.EventuallyEq.rfl]
  have hright : TauCeti.IsAnalyticContinuationAlong f₂ c (Icc t₁ t₂) :=
    (TauCeti.IsAnalyticContinuationAlong.of_differentiableOn isOpen_ball hG.differentiableOn
      hc.continuousOn hc_ball).congr fun t ht ↦ by
      by_cases hle : t ≤ t₁
      · obtain rfl := le_antisymm hle ht.1
        simpa only [f₂, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] using h_agree
      · simp only [f₂, ite_eq_right_iff.mpr fun h ↦ absurd h hle, Filter.EventuallyEq.rfl]
  have hunion : Iic t₁ ∪ Icc t₁ t₂ = Iic t₂ := Subset.antisymm
    (fun _ h ↦ h.elim (fun h1 ↦ h1.trans ht₁₂) And.right)
    fun t h ↦ (le_total t t₁).imp id fun h1 ↦ ⟨h1, h⟩
  refine ⟨f₂, hunion ▸ hleft.union hright isClosed_Iic isClosed_Icc, ?_⟩
  have h0_le : (0 : unitInterval) ≤ t₁ := unitInterval.nonneg t₁
  simpa only [f₂, ite_eq_left_iff.mpr fun h ↦ absurd h0_le h] using hf₁0

private lemma dist_Icc_lt {a b t x : unitInterval} {δ : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b)
    (hab : dist a b < δ) : dist t x < δ := by
  have hab' : |(a : ℝ) - (b : ℝ)| < δ := hab
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; rw [abs_lt] at hab'
  exact ⟨by linarith [show (a : ℝ) ≤ t from ht.1, show (x : ℝ) ≤ b from hx.2],
    by linarith [show (t : ℝ) ≤ b from ht.2, show (a : ℝ) ≤ x from hx.1]⟩

/-- **Global analytic lifting along an unramified complex polynomial**: if $\deg(P) \ge 1$,
$U \subseteq \mathbb{C}$ is open and simply connected with $s_0 \in U$, and $\varphi$ is analytic
on $U$ avoiding all critical values of $P$, then any analytic germ $h_0$ at $s_0$ with
$P(h_0(s)) = \varphi(s)$ near $s_0$ extends to $H$ analytic on $U$ with $P \circ H = \varphi$. -/
theorem exists_analyticOnNhd_comp_eval_eq {P : ℂ[X]} (hd : 1 ≤ P.natDegree) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) {s₀ : ℂ} (hs₀ : s₀ ∈ U) {φ h₀ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ U)
    (hunram : ∀ s ∈ U, ∀ u : ℂ, P.eval u = φ s → P.derivative.eval u ≠ 0)
    (hh₀ : AnalyticAt ℂ h₀ s₀) (heq₀ : ∀ᶠ s in 𝓝 s₀, P.eval (h₀ s) = φ s) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H U ∧ H =ᶠ[𝓝 s₀] h₀ ∧ ∀ s ∈ U, P.eval (H s) = φ s := by
  have h_inside : TauCeti.ContinuesInside h₀ U s₀ := by
    refine TauCeti.ContinuesInside.of_forall fun c hc hcU hc0 ↦ ?_
    have heq_c0 : ∀ᶠ s in 𝓝 (c 0), P.eval (h₀ s) = φ s := hc0.symm ▸ heq₀
    let S : Set unitInterval := {T | ∃ f : unitInterval → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong f c (Iic T) ∧ f 0 =ᶠ[𝓝 (c 0)] h₀}
    have hS_down : ∀ {t₁ t₂ : unitInterval}, t₁ ≤ t₂ → t₂ ∈ S → t₁ ∈ S :=
      fun hle ⟨f, hf, hf0⟩ ↦ ⟨f, hf.mono (Iic_subset_Iic.mpr hle), hf0⟩
    have h0S : (0 : unitInterval) ∈ S := by
      have hIic0 : Iic (0 : unitInterval) = {0} := Subset.antisymm
        (fun t ht ↦ mem_singleton_iff.mpr (le_antisymm ht (unitInterval.nonneg t)))
        (singleton_subset_iff.mpr le_rfl)
      refine ⟨fun _ ↦ h₀, ?_, Filter.EventuallyEq.rfl⟩; rw [hIic0]
      exact { continuousOn := hc.continuousOn
              analyticAt := fun t ht ↦ by rw [mem_singleton_iff.mp ht, hc0]; exact hh₀
              locallyEq := fun _ _ ↦ Eventually.of_forall fun _ ↦ Filter.EventuallyEq.rfl }
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun T ⟨f, hf, hf0⟩ ↦ by
      have hP_ev := eventuallyEq_comp_eval_along hcU hφ heq_c0 hf hf0 (le_rfl : T ∈ Iic T)
      obtain ⟨rs, ru, G, hrs, hru, _, hG_an, _, _, hG_uniq⟩ := exists_local_poly_branch hUo hφ
        (hcU T) hP_ev.eq_of_nhds (hunram (c T) (hcU T) _ hP_ev.eq_of_nhds)
      have h_agree : f T =ᶠ[𝓝 (c T)] G := by
        filter_upwards [ball_mem_nhds (c T) hrs, (hf.analyticAt T
          le_rfl).continuousAt.tendsto.eventually (ball_mem_nhds _ hru), hP_ev] with s hsb hsu hse
        exact hG_uniq s hsb (f T s) hsu hse
      obtain ⟨δ, hδ, hc_δ⟩ := Metric.continuousAt_iff.mp hc.continuousAt rs hrs
      exact ⟨δ, hδ, fun T' hT' ↦ (le_total T' T).elim (fun hle ↦ hS_down hle ⟨f, hf, hf0⟩)
        fun hle ↦ step_continuation_Iic hc hG_an hle hf hf0
          (fun t ht ↦ hc_δ (dist_Icc_lt ht ⟨le_rfl, hle⟩ (dist_comm T T' ▸ hT'))) h_agree⟩
    have hS_closed : IsClosed S := closure_subset_iff_isClosed.mp fun T hT_cl ↦ by
      by_cases hTS : T ∈ S; · exact hTS
      obtain ⟨t_seq, ht_S, ht_lim⟩ := mem_closure_iff_seq_limit.mp hT_cl
      have ht_lt : ∀ k, t_seq k < T := fun k ↦ lt_of_le_of_ne
        (not_lt.mp fun hlt ↦ hTS (hS_down hlt.le (ht_S k))) fun heq ↦ hTS (heq ▸ ht_S k)
      choose f_seq hf_seq hf0_seq using ht_S
      let u_seq : ℕ → ℂ := fun k ↦ f_seq k (t_seq k) (c (t_seq k))
      have hu_eval : ∀ k, P.eval (u_seq k) = φ (c (t_seq k)) := fun k ↦
        (eventuallyEq_comp_eval_along hcU hφ heq_c0 (hf_seq k) (hf0_seq k) le_rfl).eq_of_nhds
      have hφ_lim : Tendsto (fun k ↦ φ (c (t_seq k))) atTop (𝓝 (φ (c T))) :=
        ((hφ (c T) (hcU T)).continuousAt.tendsto.comp (hc.tendsto T)).comp ht_lim
      have hu_mem : ∀ᶠ k in atTop, u_seq k ∈ {u : ℂ | ‖P.eval u - φ (c T)‖ ≤ 1} := by
        filter_upwards [(Metric.tendsto_nhds.mp hφ_lim) 1 zero_lt_one] with k hk
        show ‖P.eval (u_seq k) - φ (c T)‖ ≤ 1; rw [hu_eval k, ← dist_eq_norm]; exact hk.le
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_mem
      obtain ⟨uStar, -, σ, hσ_mono, hu_sub⟩ :=
        (isCompact_setOf_norm_eval_sub_le hd (φ (c T))).tendsto_subseq
          (x := fun k ↦ u_seq (k + N₀)) fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hidx_lim : Tendsto (fun j ↦ σ j + N₀) atTop atTop :=
        (hσ_mono.add_const N₀).tendsto_atTop
      have huStar_eval : P.eval uStar = φ (c T) := tendsto_nhds_unique
        ((P.continuous.tendsto uStar).comp hu_sub)
        (by simpa only [Function.comp_def, hu_eval] using hφ_lim.comp hidx_lim)
      obtain ⟨rs, ru, G, hrs, hru, _, hG_an, _, _, hG_uniq⟩ := exists_local_poly_branch hUo hφ
        (hcU T) huStar_eval (hunram (c T) (hcU T) uStar huStar_eval)
      obtain ⟨δ, hδ, hc_δ⟩ := Metric.continuousAt_iff.mp hc.continuousAt rs hrs
      obtain ⟨j, hj_δ, hj_u⟩ := (((Metric.tendsto_nhds.mp (ht_lim.comp hidx_lim)) δ hδ).and
        (hu_sub.eventually (ball_mem_nhds uStar hru))).exists
      let k := σ j + N₀
      have hc_Icc : ∀ t ∈ Icc (t_seq k) T, c t ∈ ball (c T) rs :=
        fun t ht ↦ hc_δ (dist_Icc_lt ht ⟨(ht_lt k).le, le_rfl⟩ hj_δ)
      have h_agree : f_seq k (t_seq k) =ᶠ[𝓝 (c (t_seq k))] G := by
        filter_upwards [isOpen_ball.eventually_mem (hc_Icc (t_seq k) ⟨le_rfl, (ht_lt k).le⟩),
          ((hf_seq k).analyticAt (t_seq k) le_rfl).continuousAt.tendsto.eventually
            (isOpen_ball.eventually_mem hj_u),
          eventuallyEq_comp_eval_along hcU hφ heq_c0 (hf_seq k) (hf0_seq k) le_rfl]
          with s hsb hsu hse
        exact hG_uniq s hsb _ hsu hse
      exact step_continuation_Iic hc hG_an (ht_lt k).le (hf_seq k) (hf0_seq k) hc_Icc h_agree
    obtain ⟨f, hf, hf0⟩ : (1 : unitInterval) ∈ S :=
      (IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0S⟩) ▸ mem_univ 1
    exact TauCeti.continuesAlong_iff_exists.mpr
      ⟨f, (eq_univ_of_forall unitInterval.le_one : Iic (1 : unitInterval) = univ) ▸ hf, hf0⟩
  obtain ⟨H, hH_an, hH_eq⟩ := TauCeti.ContinuesInside.exists_analyticOnNhd hUo hUc hs₀ h_inside
  exact ⟨H, hH_an, hH_eq, AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun s hs ↦ (analyticAt_eval_complex P (H s)).comp (hH_an s hs)) hφ
    hUc.isPathConnected.isConnected.isPreconnected hs₀ ((hH_eq.fun_comp P.eval).trans heq₀)⟩

/-- **Global analytic right inverse of an unramified complex polynomial**: if $\deg(P) \ge 1$,
$U \subseteq \mathbb{C}$ is open, simply connected, and avoids all critical values of $P$, and
$P(u_0) = s_0 \in U$, then some analytic $\psi$ on $U$ has $\psi(s_0) = u_0$ and
$P \circ \psi = \mathrm{id}$ on $U$. -/
theorem exists_analyticOnNhd_rightInvOn {P : ℂ[X]} (hd : 1 ≤ P.natDegree) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hunram : ∀ w ∈ U, ∀ u : ℂ, P.eval u = w → P.derivative.eval u ≠ 0) {s₀ u₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hu₀ : P.eval u₀ = s₀) :
    ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ U ∧ ψ s₀ = u₀ ∧ ∀ w ∈ U, P.eval (ψ w) = w := by
  have hid_an : AnalyticOnNhd ℂ id U := fun _ _ ↦ analyticAt_id
  obtain ⟨rs, _, h₀, hrs, _, _, hh₀_an, hh₀_pt, hh₀_eq, _⟩ :=
    exists_local_poly_branch hUo hid_an hs₀ hu₀ (hunram s₀ hs₀ u₀ hu₀)
  obtain ⟨ψ, hψ_an, hψ_eq, hψ_inv⟩ := exists_analyticOnNhd_comp_eval_eq hd hUo hUc hs₀ hid_an
    hunram (hh₀_an s₀ (mem_ball_self hrs)) (eventually_of_mem (ball_mem_nhds s₀ hrs) hh₀_eq)
  exact ⟨ψ, hψ_an, hψ_eq.eq_of_nhds.trans hh₀_pt, hψ_inv⟩

private lemma deriv_iterate_eval_fixedPt (Q : ℂ[X]) {z₀ : ℂ} (hz₀ : Function.IsFixedPt Q.eval z₀)
    (n : ℕ) : _root_.deriv (Q.eval^[n]) z₀ = (_root_.deriv Q.eval z₀) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ' Q.eval n, deriv_comp z₀ (Q.differentiable _)
      ((Q.differentiable.iterate n) z₀), hz₀.iterate n, ih, pow_succ']

private lemma int_periodic_of_add_period {H : ℂ → ℂ} {L : Set ℂ} {τ : ℂ}
    (hτ_mem : ∀ s, s + τ ∈ L ↔ s ∈ L) (hper : ∀ s ∈ L, H (s + τ) = H s) (k : ℤ) :
    ∀ {s : ℂ}, s ∈ L → H (s + (k : ℂ) * τ) = H s := by
  induction k using Int.induction_on with
  | zero => intro _ _; simp
  | succ i ih =>
    intro s hs; rw [show s + (((i : ℤ) + 1 : ℤ) : ℂ) * τ = (s + τ) + (((i : ℕ) : ℤ) : ℂ) * τ by
      push_cast; ring, ih ((hτ_mem s).mpr hs), hper s hs]
  | pred i ih =>
    intro s hs; have hs' : s - τ ∈ L := (hτ_mem (s - τ)).mp (by simpa using hs)
    rw [show s + ((-(i : ℤ) - 1 : ℤ) : ℂ) * τ = (s - τ) + ((-(i : ℕ) : ℤ) : ℂ) * τ by
      push_cast; ring, ih hs', ← hper (s - τ) hs', sub_add_cancel]

private lemma norm_inv_branch_le {Q : ℂ[X]} (hd : 2 ≤ Q.natDegree) {c w u : ℂ} {δ : ℝ} {n : ℕ}
    (hw : w ∈ ball c δ) (hinv : Q.eval^[n] u = w) : ‖u‖ ≤ max Q.escapeRadius (‖c‖ + δ) := by
  by_contra hgt; replace hgt : max Q.escapeRadius (‖c‖ + δ) < ‖u‖ := not_le.mp hgt
  have hpow := two_pow_mul_norm_le_norm_iterate_eval hd ((le_max_left _ _).trans hgt.le) n
  rw [hinv] at hpow
  have h1 : ‖u‖ ≤ 2 ^ n * ‖u‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have hw' : ‖w - c‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
  linarith [norm_le_insert' w c, (le_max_right Q.escapeRadius (‖c‖ + δ)).trans_lt hgt]

private lemma log_sub_re_lt_log {w z₀ : ℂ} {r : ℝ} (hw : w ∈ ball z₀ r) (hwz : w ≠ z₀) :
    (Complex.log (w - z₀)).re < Real.log r :=
  (Complex.log_re _) ▸ Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwz))
    (by simpa [mem_ball, dist_eq_norm] using hw)

private lemma analyticAt_log_branch_ne {z₀ w₁ : ℂ} {δ : ℝ} {H : ℂ → ℂ}
    (hH_an : AnalyticOnNhd ℂ H {s : ℂ | s.re < Real.log δ})
    (hH_per : ∀ s ∈ {s : ℂ | s.re < Real.log δ}, H (s + 2 * (Real.pi : ℂ) * Complex.I) = H s)
    (hw₁ : w₁ ∈ ball z₀ δ) (hw₁z : w₁ ≠ z₀) :
    AnalyticAt ℂ (fun w ↦ if w = z₀ then z₀ else H (Complex.log (w - z₀))) w₁ := by
  classical
  have hw₁_ne : w₁ - z₀ ≠ 0 := sub_ne_zero.mpr hw₁z
  have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
    fun z hz ↦ (Complex.differentiableAt_log hz).differentiableWithinAt
  let ψ : ℂ → ℂ := fun w ↦ Complex.log ((w - z₀) / (w₁ - z₀)) + Complex.log (w₁ - z₀)
  have h1_slit : (w₁ - z₀) / (w₁ - z₀) ∈ Complex.slitPlane :=
    (div_self hw₁_ne).symm ▸ Complex.one_mem_slitPlane
  have hdiv_an : AnalyticAt ℂ (fun w : ℂ ↦ (w - z₀) / (w₁ - z₀)) w₁ := by
    have hmul : AnalyticAt ℂ (fun w : ℂ ↦ (w - z₀) * (w₁ - z₀)⁻¹) w₁ :=
      ((analyticAt_id (𝕜 := ℂ) (z := w₁)).sub analyticAt_const).mul analyticAt_const
    simpa only [div_eq_mul_inv] using hmul
  have hψ_an : AnalyticAt ℂ ψ w₁ :=
    (((hlog_diff.analyticOnNhd Complex.isOpen_slitPlane) _ h1_slit).comp_of_eq hdiv_an rfl).add
      analyticAt_const
  have hexp_ψ : ∀ w, (w - z₀) / (w₁ - z₀) ∈ Complex.slitPlane → Complex.exp (ψ w) = w - z₀ :=
    fun w hslit ↦ by simp only [ψ, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero hslit), Complex.exp_log hw₁_ne,
      div_mul_cancel₀ _ hw₁_ne]
  have hψ_Lδ : ∀ w ∈ ball z₀ δ, (w - z₀) / (w₁ - z₀) ∈ Complex.slitPlane →
      (ψ w).re < Real.log δ := fun w hw hslit ↦ by
    have hw_ne : w - z₀ ≠ 0 := fun h0 ↦ Complex.exp_ne_zero (ψ w) ((hexp_ψ w hslit).trans h0)
    rw [show (ψ w).re = Real.log ‖w - z₀‖ by
      rw [← hexp_ψ w hslit, Complex.norm_exp, Real.log_exp], ← Complex.log_re]
    exact log_sub_re_lt_log hw (sub_ne_zero.mp hw_ne)
  refine ((hH_an (ψ w₁) (hψ_Lδ w₁ hw₁ h1_slit)).comp_of_eq hψ_an rfl).congr ?_
  filter_upwards [isOpen_ball.eventually_mem hw₁, (Complex.isOpen_slitPlane.preimage
    ((continuous_id.sub continuous_const).div_const (w₁ - z₀))).eventually_mem h1_slit]
    with w hw hslit
  have hw_ne : w - z₀ ≠ 0 := fun h0 ↦ Complex.exp_ne_zero (ψ w) ((hexp_ψ w hslit).trans h0)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((Complex.exp_log hw_ne).trans (hexp_ψ w hslit).symm)
  simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (sub_ne_zero.mp hw_ne), hk]
  exact (int_periodic_of_add_period (L := {s : ℂ | s.re < Real.log δ})
    (fun s ↦ by simp [mem_ofPred_eq]) hH_per k (hψ_Lδ w hw hslit)).symm

/-- **Uniform analytic inverse branches at a post-critically finite fixed point**: for
post-critically finite $Q \in \mathbb{C}[X]$ ($\deg(Q) \ge 2$) fixing $z_0$ with $\lambda =
Q'(z_0) \ne 0$, some $\delta > 0$ admits analytic $g_n$ on $B(z_0, \delta)$ ($n \ge 1$) with
$Q^{[n]} \circ g_n = \mathrm{id}$, $g_n(z_0) = z_0$, $g_n'(z_0) = \lambda^{-n}$, and uniform
norm bound. -/
theorem IsPostcriticallyFinite.exists_analyticOnNhd_iterate_inv {Q : ℂ[X]} (hd : 2 ≤ Q.natDegree)
    (hQ : Q.IsPostcriticallyFinite) {z₀ : ℂ} (hz₀ : Function.IsFixedPt Q.eval z₀)
    (hlam : _root_.deriv Q.eval z₀ ≠ 0) :
    ∃ (δ : ℝ) (g : ℕ → ℂ → ℂ), 0 < δ ∧ ∀ n ≥ 1,
      AnalyticOnNhd ℂ (g n) (ball z₀ δ) ∧ (∀ w ∈ ball z₀ δ, Q.eval^[n] (g n w) = w) ∧
      g n z₀ = z₀ ∧ _root_.deriv (g n) z₀ = (_root_.deriv Q.eval z₀)⁻¹ ^ n ∧
      ∀ w ∈ ball z₀ δ, ‖g n w‖ ≤ max Q.escapeRadius (‖z₀‖ + δ) := by
  classical
  obtain ⟨δ, hδ, hδ_avoid⟩ := Metric.isOpen_iff.mp
    ((isPostcriticallyFinite_iff.mp hQ).sdiff (t := {z₀})).isClosed.isOpen_compl z₀
    fun h ↦ h.2 (mem_singleton z₀)
  have hstep_n : ∀ n ≥ 1, ∃ gn : ℂ → ℂ,
      AnalyticOnNhd ℂ gn (ball z₀ δ) ∧ (∀ w ∈ ball z₀ δ, Q.eval^[n] (gn w) = w) ∧
      gn z₀ = z₀ ∧ _root_.deriv gn z₀ = (_root_.deriv Q.eval z₀)⁻¹ ^ n ∧
      ∀ w ∈ ball z₀ δ, ‖gn w‖ ≤ max Q.escapeRadius (‖z₀‖ + δ) := fun n _ ↦ by
    let Pn : ℂ[X] := Q.polyIterate n
    have hPn_eval : Pn.eval = Q.eval^[n] := _root_.funext fun x ↦ eval_polyIterate Q n x
    have hPn_deg : 1 ≤ Pn.natDegree :=
      (natDegree_polyIterate Q n).symm ▸ Nat.one_le_pow n Q.natDegree (by omega)
    have hPn_deriv_z0 : Pn.derivative.eval z₀ ≠ 0 := by
      rw [← Polynomial.deriv, hPn_eval, deriv_iterate_eval_fixedPt Q hz₀ n]
      exact pow_ne_zero n hlam
    obtain ⟨r₀, _, g₀, hr₀, _, _, hg₀_an, hg₀_z0, hg₀_inv, _⟩ := exists_local_poly_branch
      isOpen_univ (fun _ _ ↦ analyticAt_id) trivial
      ((eval_polyIterate Q n z₀).trans (hz₀.iterate n)) hPn_deriv_z0
    let ε : ℝ := min r₀ δ; have hε : 0 < ε := lt_min hr₀ hδ
    have hg₀_an_ε : AnalyticOnNhd ℂ g₀ (ball z₀ ε) :=
      hg₀_an.mono (ball_subset_ball (min_le_left _ _))
    have hg₀_inv_ε : ∀ w ∈ ball z₀ ε, Pn.eval (g₀ w) = w :=
      fun w hw ↦ hg₀_inv w (ball_subset_ball (min_le_left _ _) hw)
    let Lδ : Set ℂ := {s : ℂ | s.re < Real.log δ}; let Lε : Set ℂ := {s : ℂ | s.re < Real.log ε}
    have hLε_open : IsOpen Lε := isOpen_lt Complex.continuous_re continuous_const
    have hLδ_conv : Convex ℝ Lδ := (convex_Iio (Real.log δ)).linear_preimage Complex.reLm
    let s₀ : ℂ := ((Real.log (ε / 2) : ℝ) : ℂ)
    have hs₀_ε : s₀ ∈ Lε := by
      change s₀.re < Real.log ε; rw [Complex.ofReal_re]
      exact Real.log_lt_log (half_pos hε) (half_lt_self hε)
    have hLε_sub : Lε ⊆ Lδ := fun s (hs : s.re < Real.log ε) ↦
      hs.trans_le (Real.log_le_log hε (min_le_right r₀ δ))
    let φ : ℂ → ℂ := fun s ↦ z₀ + Complex.exp s
    have hφ_an : AnalyticOnNhd ℂ φ Lδ := fun s _ ↦ analyticAt_const.add
      ((Complex.differentiable_exp.differentiableOn.analyticOnNhd isOpen_univ) s trivial)
    have hφ_ball : ∀ {r : ℝ}, 0 < r → ∀ s : ℂ, s.re < Real.log r → φ s ∈ ball z₀ r :=
      fun hr s hs ↦ by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, ← Real.exp_log hr]
        exact Real.exp_lt_exp.mpr hs
    let h₀ : ℂ → ℂ := fun s ↦ g₀ (φ s)
    have hh₀_an : AnalyticOnNhd ℂ h₀ Lε :=
      fun s hs ↦ (hg₀_an_ε (φ s) (hφ_ball hε s hs)).comp (hφ_an s (hLε_sub hs))
    obtain ⟨H, hH_an, hH_eq0, hH_inv⟩ := exists_analyticOnNhd_comp_eval_eq hPn_deg
      (isOpen_lt Complex.continuous_re continuous_const)
      (hLδ_conv.isSimplyConnected ⟨s₀, hLε_sub hs₀_ε⟩) (hLε_sub hs₀_ε) hφ_an
      (fun s hs u hu hcrit ↦ hδ_avoid (hφ_ball hδ s hs) ⟨postCriticalSet_polyIterate_subset Q n
        (image_criticalPoints_subset_postCriticalSet Pn ⟨u, hcrit, hu⟩),
        by simp [φ, Complex.exp_ne_zero]⟩)
      (hh₀_an s₀ hs₀_ε) (eventually_of_mem (hLε_open.mem_nhds hs₀_ε) fun s hs ↦
        hg₀_inv_ε (φ s) (hφ_ball hε s hs))
    have hH_on_Lε : EqOn H h₀ Lε := (hH_an.mono hLε_sub).eqOn_of_preconnected_of_eventuallyEq
      hh₀_an ((convex_Iio (Real.log ε)).linear_preimage Complex.reLm).isPreconnected hs₀_ε hH_eq0
    let τ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    have hH_per : ∀ s ∈ Lδ, H (s + τ) = H s := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun s hs ↦
        (hH_an (s + τ) (by simpa [Lδ, τ, mem_ofPred_eq] using hs)).comp_of_eq
          ((analyticAt_id (𝕜 := ℂ) (z := s)).add analyticAt_const) rfl)
        hH_an hLδ_conv.isPreconnected (hLε_sub hs₀_ε) ?_
      filter_upwards [hLε_open.mem_nhds hs₀_ε] with s hs
      rw [hH_on_Lε (by simpa [Lε, τ, mem_ofPred_eq] using hs), hH_on_Lε hs]
      simp only [h₀, φ, Complex.exp_add, τ, Complex.exp_two_pi_mul_I, mul_one]
    let gn : ℂ → ℂ := fun w ↦ if w = z₀ then z₀ else H (Complex.log (w - z₀))
    have hgn_z0 : gn z₀ = z₀ := by simp [gn]
    have hgn_on_ε : EqOn gn g₀ (ball z₀ ε) := fun w hw ↦ by
      by_cases hwz : w = z₀; · rw [hwz, hgn_z0, hg₀_z0]
      simp only [gn, ite_eq_right_iff.mpr fun h ↦ absurd h hwz,
        hH_on_Lε (log_sub_re_lt_log hw hwz), h₀, φ, Complex.exp_log (sub_ne_zero.mpr hwz),
        add_sub_cancel]
    have hgn_an : AnalyticOnNhd ℂ gn (ball z₀ δ) := fun w₁ hw₁ ↦ by
      by_cases hw₁z : w₁ = z₀
      · exact hw₁z ▸ (hg₀_an_ε z₀ (mem_ball_self hε)).congr
          (eventuallyEq_of_mem (ball_mem_nhds z₀ hε) hgn_on_ε).symm
      · exact analyticAt_log_branch_ne hH_an hH_per hw₁ hw₁z
    have hgn_inv : ∀ w ∈ ball z₀ δ, Q.eval^[n] (gn w) = w := fun w hw ↦ by
      by_cases hwz : w = z₀; · rw [hwz, hgn_z0, hz₀.iterate n]
      rw [← hPn_eval]; simp only [gn, ite_eq_right_iff.mpr fun h ↦ absurd h hwz]
      exact (hH_inv _ (log_sub_re_lt_log hw hwz)).trans
        (by simp [φ, Complex.exp_log (sub_ne_zero.mpr hwz)])
    have hgn_deriv_z0 : _root_.deriv gn z₀ = (_root_.deriv Q.eval z₀)⁻¹ ^ n := by
      have hd_comp : _root_.deriv (Pn.eval ∘ gn) z₀ = 1 := by
        have hev : (Pn.eval ∘ gn) =ᶠ[𝓝 z₀] id := eventually_of_mem (ball_mem_nhds z₀ hε)
          fun w hw ↦ by simp only [Function.comp_apply, hgn_on_ε hw, hg₀_inv_ε w hw, id_eq]
        rw [hev.deriv_eq, deriv_id]
      rw [deriv_comp z₀ (Pn.differentiable _) (hgn_an z₀ (mem_ball_self hδ)).differentiableAt,
        hgn_z0, hPn_eval, deriv_iterate_eval_fixedPt Q hz₀ n] at hd_comp
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hd_comp
    exact ⟨gn, hgn_an, hgn_inv, hgn_z0, hgn_deriv_z0,
      fun w hw ↦ norm_inv_branch_le hd hw (hgn_inv w hw)⟩
  choose g hg using fun n : {n : ℕ // 1 ≤ n} ↦ hstep_n n.val n.property
  refine ⟨δ, fun n ↦ if hn : 1 ≤ n then g ⟨n, hn⟩ else id, hδ, fun n hn ↦ ?_⟩
  simp only [hn, ↓reduceDIte]; exact hg ⟨n, hn⟩
end GlobalAnalyticInverseBranches
section MultiplierDichotomy
open Filter Metric Set Topology
private lemma exists_subseq_tendstoLocallyUniformlyOn_of_norm_le {U : Set ℂ} (hUo : IsOpen U)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U) {C : ℝ}
    (hbdd : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) g atTop U := by
  have hnorm : Dynamics.IsNormalFamilyOn (Set.range F) U := by
    rw [Dynamics.isNormalFamilyOn_iff_isLocallyBoundedOn hUo]
    · exact TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := C)
        fun ⟨_, n, rfl⟩ z hz ↦ hbdd n z hz
    · rintro _ ⟨n, rfl⟩; exact hF n
  exact hnorm F fun n ↦ ⟨n, rfl⟩

private lemma false_of_tendstoLocallyUniformlyOn_rightInv_frontier {Q : ℂ[X]}
    (hd : 2 ≤ Q.natDegree) {c : ℂ} (hc : c ∈ frontier Q.filledJuliaSet) {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℕ → ℂ → ℂ} (hψ : ∀ l, DifferentiableOn ℂ (ψ l) (ball c δ)) {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn ψ g atTop (ball c δ)) (hgc : g c = c)
    (hgc' : _root_.deriv g c ≠ 0) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hinv : ∀ l, ∀ w ∈ ball c δ, Q.eval^[q l] (ψ l w) = w) : False := by
  have hg_an : AnalyticOnNhd ℂ g (ball c δ) :=
    (hconv.differentiableOn (Eventually.of_forall hψ) isOpen_ball).analyticOnNhd isOpen_ball
  have himg_nhds : g '' ball c (δ / 2) ∈ 𝓝 c := by
    have hmem : g '' ball c (δ / 2) ∈ Filter.map g (𝓝 c) :=
      Filter.image_mem_map (ball_mem_nhds c (half_pos hδ))
    rwa [(hg_an c (mem_ball_self hδ)).hasStrictDerivAt.map_nhds_eq hgc', hgc] at hmem
  obtain ⟨rStar, hrStar, hr_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  obtain ⟨v, hv_ball, hv_notK⟩ :=
    not_subset.mp fun hsub ↦ hc.2 (interior_maximal hsub isOpen_ball (mem_ball_self hrStar))
  obtain ⟨z₁, hz₁_half, hz₁_eq⟩ := hr_sub hv_ball
  have hg_nc : ¬ ∀ z ∈ ball c δ, g z = v := fun hall ↦
    hgc' ((eventuallyEq_of_mem (ball_mem_nhds c hδ) hall).deriv_eq.trans (deriv_const c v))
  obtain ⟨rad, hrad, hrad_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₁ hz₁_half
  have hev_hur :=
    TauCeti.hurwitz_eventually_exists_eq isOpen_ball (convex_ball c δ).isPreconnected
      (Eventually.of_forall hψ) hconv
      (ball_subset_ball (half_le_self hδ.le) hz₁_half) hz₁_eq hg_nc hrad
  have hesc_lim : Tendsto (fun l ↦ ‖Q.eval^[q l] v‖) atTop atTop :=
    ((mem_escapingSet_iff_tendsto_norm_atTop hd).mp (mem_escapingSet_iff.mpr hv_notK)).comp hq
  obtain ⟨l, ⟨w, hw_rad, hw_eq⟩, hl_big⟩ :=
    (hev_hur.and ((tendsto_atTop.mp hesc_lim) (‖c‖ + δ))).exists
  have hw_half : w ∈ ball c (δ / 2) := hrad_sub hw_rad.2
  rw [← hw_eq, hinv l w (ball_subset_ball (half_le_self hδ.le) hw_half)] at hl_big
  have hw_norm : ‖w - c‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hw_half
  linarith [norm_le_insert' w c]

private lemma infinite_frontier_of_isOpen_isBounded {U : Set ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) : (frontier U).Infinite := by
  obtain ⟨z₀, hz₀⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  let ε : ℝ := r / 2; have hε : 0 < ε := half_pos hr
  obtain ⟨R, hR⟩ := hUb.subset_closedBall z₀
  have hcl_sub : closure U ⊆ closedBall z₀ R := closure_minimal hR isClosed_closedBall
  let T : ℝ := max R 0 + 1; have hT_pos : 0 < T := by positivity
  let γ : ℝ → ℝ → ℂ := fun y t ↦ z₀ + (t : ℂ) + (y : ℂ) * Complex.I
  have hexists : ∀ k : ℕ, ∃ t ∈ Icc 0 T, γ (ε / (k + 2 : ℝ)) t ∈ frontier U := fun k ↦ by
    let y : ℝ := ε / (k + 2 : ℝ); have hy_pos : 0 < y := div_pos hε (by positivity)
    have h0_U : γ y 0 ∈ U := hball <| by
      rw [mem_ball, dist_eq_norm, show γ y 0 - z₀ = (y : ℂ) * Complex.I by simp [γ], norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hy_pos.le]
      exact (div_lt_self hε (by linarith)).trans (half_lt_self hr)
    have hT_not_cl : γ y T ∉ closure U := fun hmem ↦ by
      have hdist : ‖γ y T - z₀‖ ≤ R := by simpa [dist_eq_norm] using hcl_sub hmem
      have hre : (γ y T - z₀).re = T := by simp [γ]
      have hle1 : T ≤ ‖γ y T - z₀‖ := (le_abs_self T).trans
        (by simpa only [hre] using Complex.abs_re_le_norm (γ y T - z₀))
      linarith [le_max_left R 0]
    by_contra hno; push Not at hno
    have hγ_cont : Continuous (γ y) :=
      (continuous_const.add Complex.continuous_ofReal).add continuous_const
    have hcov : Icc 0 T ⊆ γ y ⁻¹' U ∪ γ y ⁻¹' (closure U)ᶜ := fun t ht ↦
      (em (γ y t ∈ U)).imp id fun htU htcl ↦ hno t ht ⟨htcl, hUo.interior_eq.symm ▸ htU⟩
    exact hT_not_cl (subset_closure (isPreconnected_Icc.subset_left_of_subset_union
      (hUo.preimage hγ_cont) (isClosed_closure.isOpen_compl.preimage hγ_cont)
      (disjoint_left.mpr fun _ hxU hxcl ↦ hxcl (subset_closure hxU)) hcov
      ⟨0, ⟨le_rfl, hT_pos.le⟩, h0_U⟩ ⟨hT_pos.le, le_rfl⟩))
  choose t _ ht_fr using hexists
  have hanti : StrictAnti (fun k : ℕ ↦ ε / (k + 2 : ℝ)) := strictAnti_nat_of_succ_lt fun k ↦
    div_lt_div_of_pos_left hε (by positivity) (by push_cast; linarith)
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ γ (ε / (k + 2 : ℝ)) (t k)) (fun k₁ k₂ heq ↦ ?_) ht_fr
  have him := congr_arg Complex.im heq
  simp only [γ, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
  exact hanti.injective (by linarith)

private lemma tendstoLocallyUniformlyOn_comp_tendsto {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (hconv : TendstoLocallyUniformlyOn F g atTop U) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) g atTop U :=
  fun u hu x hx ↦ let ⟨t, ht, hev⟩ := hconv u hu x hx; ⟨t, ht, hφ.eventually hev⟩

private lemma tendsto_comp_of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hconv : TendstoLocallyUniformlyOn F g atTop U) (hg_cont : ContinuousOn g U)
    {u : ℕ → ℂ} {w : ℂ} (hw : w ∈ U) (hu_lim : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun k ↦ F k (u k)) atTop (𝓝 (g w)) := by
  have h_nhds : Tendsto u atTop (𝓝[U] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_lim.eventually (hUo.mem_nhds hw)⟩
  have hd : Tendsto (fun k ↦ dist (g (u k)) (F k (u k))) atTop (𝓝 0) :=
    (tendsto_uniformity_iff_dist_tendsto_zero.mp
      ((tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hconv) w hw)).comp
      (tendsto_id.prodMk h_nhds)
  have hg_lim : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g w)) := (hg_cont w hw).tendsto.comp h_nhds
  rw [Metric.tendsto_nhds] at hg_lim hd ⊢; intro ε hε
  filter_upwards [hg_lim (ε / 2) (half_pos hε), hd (ε / 2) (half_pos hε)] with k hk1 hk2
  have hk2' : dist (g (u k)) (F k (u k)) < ε / 2 := by simpa using hk2
  linarith [dist_triangle_left (F k (u k)) (g w) (g (u k))]

private lemma fatouComponent_subset_filledJuliaSet {Q : ℂ[X]} (hd : 2 ≤ Q.natDegree) {z₀ : ℂ}
    (hz₀ : Function.IsFixedPt Q.eval z₀) (hz₀F : z₀ ∈ Dynamics.fatouSet Q.eval) :
    connectedComponentIn (Dynamics.fatouSet Q.eval) z₀ ⊆ Q.filledJuliaSet := by
  let U : Set ℂ := connectedComponentIn (Dynamics.fatouSet Q.eval) z₀
  have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀F
  have hz₀_K : z₀ ∈ Q.filledJuliaSet := (mem_filledJuliaSet_iff_forall_norm_iterate_le hd).mpr
    fun n ↦ by rw [hz₀.iterate n]; by_contra hgt
               have hmul := two_mul_norm_le_norm_eval hd (not_le.mp hgt).le
               rw [hz₀.eq] at hmul; linarith [two_lt_escapeRadius Q]
  have hU_fatou : U ⊆ interior Q.filledJuliaSet ∪ Q.escapingSet :=
    (connectedComponentIn_subset _ _).trans (fatouSet_eval_eq hd).subset
  exact (isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
    (isOpen_escapingSet hd) ((disjoint_filledJuliaSet_escapingSet Q).mono_left interior_subset)
    hU_fatou ⟨z₀, hz₀U, (hU_fatou hz₀U).resolve_right fun hesc ↦
      (mem_escapingSet_iff.mp hesc) hz₀_K⟩).trans interior_subset

private lemma exists_subseq_tendstoLocallyUniformlyOn_id {Q : ℂ[X]} (hd : 2 ≤ Q.natDegree)
    {U : Set ℂ} (hUo : IsOpen U) (hU_pre : IsPreconnected U) (hU_K : U ⊆ Q.filledJuliaSet)
    {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : Function.IsFixedPt Q.eval z₀)
    (hnorm1 : ‖_root_.deriv Q.eval z₀‖ = 1) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      TendstoLocallyUniformlyOn (fun j ↦ Q.eval^[p j]) id atTop U := by
  have hbdd_U : ∀ n, ∀ z ∈ U, ‖Q.eval^[n] z‖ ≤ Q.escapeRadius := fun n _ hz ↦
    (mem_filledJuliaSet_iff_forall_norm_iterate_le hd).mp (hU_K hz) n
  obtain ⟨φ, h, hφ_mono, hh_diff, hh_conv⟩ := exists_subseq_tendstoLocallyUniformlyOn_of_norm_le
    hUo (fun n ↦ (Q.differentiable.iterate n).differentiableOn) hbdd_U
  have hh_deriv_ne : _root_.deriv h z₀ ≠ 0 := by
    have hd_lim := ((hh_conv.deriv (Eventually.of_forall fun k ↦
      (Q.differentiable.iterate (φ k)).differentiableOn) hUo).tendsto_at hz₀U).norm
    rw [show (fun k ↦ ‖(_root_.deriv ∘ fun k ↦ Q.eval^[φ k]) k z₀‖) = fun _ ↦ (1 : ℝ) by
      ext k; simp only [Function.comp_apply, deriv_iterate_eval_fixedPt Q hz₀ (φ k), norm_pow,
        hnorm1, one_pow]] at hd_lim
    exact norm_ne_zero_iff.mp ((tendsto_nhds_unique hd_lim tendsto_const_nhds).symm ▸ one_ne_zero)
  have hsq_mono : StrictMono (fun k : ℕ ↦ k * (k + 1)) :=
    strictMono_nat_of_lt_succ fun k ↦ by nlinarith
  let n_seq : ℕ → ℕ := fun k ↦ φ (k * (k + 1))
  have hn_mono : StrictMono n_seq := hφ_mono.comp hsq_mono
  have hn_conv : TendstoLocallyUniformlyOn (fun k ↦ Q.eval^[n_seq k]) h atTop U :=
    tendstoLocallyUniformlyOn_comp_tendsto hh_conv hsq_mono.tendsto_atTop
  let m_seq : ℕ → ℕ := fun k ↦ n_seq (k + 1) - n_seq k
  have hm_ge : ∀ k : ℕ, k + 1 ≤ m_seq k := fun k ↦ Nat.le_sub_of_add_le
    ((Nat.add_le_add_right (Nat.le_mul_of_pos_left (k + 1) (by decide)) _).trans
      ((hφ_mono.add_le_nat (2 * (k + 1)) (k * (k + 1))).trans_eq (congr_arg φ (by ring))))
  obtain ⟨σ, ξ, hσ_mono, hξ_diff, hξ_conv⟩ := exists_subseq_tendstoLocallyUniformlyOn_of_norm_le
    hUo (fun k ↦ (Q.differentiable.iterate (m_seq k)).differentiableOn)
    fun k z hz ↦ hbdd_U (m_seq k) z hz
  let p : ℕ → ℕ := fun j ↦ m_seq (σ j)
  have hp_top : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_succ _).trans (hm_ge (σ j))) hσ_mono.tendsto_atTop
  have hξ_an : AnalyticOnNhd ℂ ξ U := hξ_diff.analyticOnNhd hUo
  have hξ_z0 : ξ z₀ = z₀ := by
    have hlim := hξ_conv.tendsto_at hz₀U
    rw [show (fun j ↦ Q.eval^[p j] z₀) = fun _ ↦ z₀ from _root_.funext fun j ↦ hz₀.iterate (p j)]
      at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hξ_nhds : Tendsto ξ (𝓝 z₀) (𝓝 z₀) := by
    simpa only [hξ_z0] using (hξ_an z₀ hz₀U).continuousAt.tendsto
  have hleft_inv :=
    ((hh_diff.analyticOnNhd hUo z₀ hz₀U).hasStrictDerivAt).eventually_left_inverse hh_deriv_ne
  have hev_id : ξ =ᶠ[𝓝 z₀] id := by
    filter_upwards [hUo.mem_nhds hz₀U, hξ_nhds.eventually (hUo.mem_nhds hz₀U), hleft_inv,
      hξ_nhds.eventually hleft_inv] with z hzU hξzU hLz hLξz
    have hrhs : Tendsto (fun j ↦ Q.eval^[n_seq (σ j)] (Q.eval^[p j] z)) atTop (𝓝 (h (ξ z))) :=
      tendsto_comp_of_tendstoLocallyUniformlyOn hUo
        (tendstoLocallyUniformlyOn_comp_tendsto hn_conv hσ_mono.tendsto_atTop)
        hh_diff.continuousOn hξzU (hξ_conv.tendsto_at hzU)
    have hσ1_mono : StrictMono (fun j ↦ σ j + 1) :=
      fun _ _ hab ↦ Nat.add_lt_add_right (hσ_mono hab) 1
    have hlhs : Tendsto (fun j ↦ Q.eval^[n_seq (σ j + 1)] z) atTop (𝓝 (h z)) :=
      (tendstoLocallyUniformlyOn_comp_tendsto hn_conv hσ1_mono.tendsto_atTop).tendsto_at hzU
    rw [show (fun j ↦ Q.eval^[n_seq (σ j)] (Q.eval^[p j] z)) = fun j ↦ Q.eval^[n_seq (σ j + 1)] z
      by ext j; rw [← Function.iterate_add_apply,
        Nat.add_sub_of_le (hn_mono (Nat.lt_succ_self (σ j))).le]] at hrhs
    rw [← hLξz, tendsto_nhds_unique hrhs hlhs, hLz]; rfl
  exact ⟨p, hp_top, hξ_conv.congr_right (hξ_an.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ ↦ analyticAt_id) hU_pre hz₀U hev_id)⟩

private lemma not_norm_deriv_eq_one_fatouSet {Q : ℂ[X]} (hd : 2 ≤ Q.natDegree)
    (hQ : Q.IsPostcriticallyFinite) {z₀ : ℂ} (hz₀ : Function.IsFixedPt Q.eval z₀)
    (hnorm1 : ‖_root_.deriv Q.eval z₀‖ = 1) (hz₀F : z₀ ∈ Dynamics.fatouSet Q.eval) : False := by
  let U : Set ℂ := connectedComponentIn (Dynamics.fatouSet Q.eval) z₀
  have hUo : IsOpen U := (Dynamics.isOpen_fatouSet Q.eval).connectedComponentIn
  have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀F
  have hU_pre : IsPreconnected U := isPreconnected_connectedComponentIn
  have hU_K : U ⊆ Q.filledJuliaSet := fatouComponent_subset_filledJuliaSet hd hz₀ hz₀F
  obtain ⟨p, hp_top, hp_conv_id⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_id hd hUo hU_pre hU_K hz₀U hz₀ hnorm1
  obtain ⟨b, hb_fr, hb_notP⟩ := ((infinite_frontier_of_isOpen_isBounded hUo
    ((isBounded_filledJuliaSet hd).subset hU_K) ⟨z₀, hz₀U⟩).sdiff
    (isPostcriticallyFinite_iff.mp hQ)).nonempty
  have hb_notF : b ∉ Dynamics.fatouSet Q.eval := fun hbF ↦ by
    obtain ⟨rb, hrb, hrb_F⟩ := Metric.isOpen_iff.mp (Dynamics.isOpen_fatouSet Q.eval) b hbF
    obtain ⟨x, hx_U, hx_dist⟩ := Metric.mem_closure_iff.mp hb_fr.1 rb hrb
    have hconn_eq : connectedComponentIn (Dynamics.fatouSet Q.eval) x = U :=
      (connectedComponentIn_eq hx_U).symm
    have hball_sub : ball b rb ⊆ U := hconn_eq ▸
      (convex_ball b rb).isPreconnected.subset_connectedComponentIn
        (by simpa [mem_ball, dist_comm] using hx_dist) hrb_F
    exact hb_fr.2 (by rw [hUo.interior_eq]; exact hball_sub (mem_ball_self hrb))
  have hb_frK : b ∈ frontier Q.filledJuliaSet := by
    rwa [← juliaSet_eval_eq_frontier_filledJuliaSet hd, Dynamics.mem_juliaSet_iff]
  obtain ⟨δ', hδ', hδ'_avoid⟩ :=
    Metric.isOpen_iff.mp (isPostcriticallyFinite_iff.mp hQ).isClosed.isOpen_compl b hb_notP
  obtain ⟨w₁, hw₁_U, hw₁_dist⟩ := Metric.mem_closure_iff.mp hb_fr.1 δ' hδ'
  have hw₁_δ' : w₁ ∈ ball b δ' := by simpa [mem_ball, dist_comm] using hw₁_dist
  have hid_nc : ¬ ∀ z ∈ U, (id : ℂ → ℂ) z = w₁ := fun hall ↦ one_ne_zero
    ((deriv_id w₁).symm.trans ((eventuallyEq_of_mem (hUo.mem_nhds hw₁_U) hall).deriv_eq.trans
      (deriv_const w₁ w₁)))
  have hex_hurwitz : ∀ m : ℕ, ∃ j ≥ m,
      ∃ u ∈ U ∩ ball w₁ (1 / (m + 1 : ℝ)), Q.eval^[p j] u = w₁ := fun m ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (TauCeti.hurwitz_eventually_exists_eq hUo hU_pre
      (Eventually.of_forall fun j ↦ (Q.differentiable.iterate (p j)).differentiableOn)
      hp_conv_id hw₁_U rfl hid_nc (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)))
    exact ⟨max M m, le_max_right M m, by simpa only [id_eq] using hM (max M m) (le_max_left M m)⟩
  choose κ hκ_ge u_seq hu_mem hu_eval using hex_hurwitz
  have hκ_top : Tendsto κ atTop atTop := tendsto_atTop_mono hκ_ge tendsto_id
  have hu_lim : Tendsto u_seq atTop (𝓝 w₁) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε; refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hdist : dist (u_seq m) w₁ < 1 / (m + 1 : ℝ) := (hu_mem m).2
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < M + 1)
      (by exact_mod_cast Nat.add_le_add_right hm 1 : (M + 1 : ℝ) ≤ m + 1)]
  have hbranch : ∀ m : ℕ, ∃ ψm : ℂ → ℂ, AnalyticOnNhd ℂ ψm (ball b δ') ∧ ψm w₁ = u_seq m ∧
      ∀ w ∈ ball b δ', Q.eval^[p (κ m)] (ψm w) = w := fun m ↦ by
    let Pm : ℂ[X] := Q.polyIterate (p (κ m))
    have hPm_eval : Pm.eval = Q.eval^[p (κ m)] := _root_.funext fun x ↦ eval_polyIterate Q _ x
    have hPm_deg : 1 ≤ Pm.natDegree :=
      (natDegree_polyIterate Q _).symm ▸ Nat.one_le_pow _ Q.natDegree (by omega)
    obtain ⟨ψm, hψm_an, hψm_w1, hψm_inv⟩ := exists_analyticOnNhd_rightInvOn hPm_deg isOpen_ball
      ((convex_ball b δ').isSimplyConnected ⟨b, mem_ball_self hδ'⟩)
      (fun w hw u hu hcrit ↦ hδ'_avoid hw (postCriticalSet_polyIterate_subset Q _
        (image_criticalPoints_subset_postCriticalSet Pm ⟨u, hcrit, hu⟩)))
      hw₁_δ' ((eval_polyIterate Q _ _).trans (hu_eval m))
    exact ⟨ψm, hψm_an, hψm_w1, fun w hw ↦ hPm_eval ▸ hψm_inv w hw⟩
  choose ψ hψ_an hψ_w1 hψ_inv using hbranch
  obtain ⟨τ, ψInf, hτ_mono, hψInf_diff, hψ_conv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_norm_le isOpen_ball
      (fun m ↦ (hψ_an m).differentiableOn) fun m w hw ↦ norm_inv_branch_le hd hw (hψ_inv m w hw)
  have hψInf_an : AnalyticOnNhd ℂ ψInf (ball b δ') := hψInf_diff.analyticOnNhd isOpen_ball
  have hψInf_w1 : ψInf w₁ = w₁ := tendsto_nhds_unique (hψ_conv.tendsto_at hw₁_δ')
    (by simpa only [Function.comp_def, hψ_w1] using hu_lim.comp hτ_mono.tendsto_atTop)
  have hψInf_nhds : Tendsto ψInf (𝓝 w₁) (𝓝 w₁) := by
    simpa only [hψInf_w1] using (hψInf_an w₁ hw₁_δ').continuousAt.tendsto
  have hsub_top : Tendsto (fun l ↦ κ (τ l)) atTop atTop := hκ_top.comp hτ_mono.tendsto_atTop
  have hev_w1 : ψInf =ᶠ[𝓝 w₁] id := by
    filter_upwards [isOpen_ball.mem_nhds hw₁_δ', hψInf_nhds.eventually (hUo.mem_nhds hw₁_U)]
      with w hw_δ' hw_ψU
    have hconst_w : Tendsto (fun l : ℕ ↦ Q.eval^[p (κ (τ l))] (ψ (τ l) w)) atTop (𝓝 w) := by
      simpa only [hψ_inv _ w hw_δ'] using (tendsto_const_nhds (x := w))
    exact tendsto_nhds_unique (tendsto_comp_of_tendstoLocallyUniformlyOn hUo
      (tendstoLocallyUniformlyOn_comp_tendsto hp_conv_id hsub_top) continuousOn_id hw_ψU
      (hψ_conv.tendsto_at hw_δ')) hconst_w
  exact false_of_tendstoLocallyUniformlyOn_rightInv_frontier hd hb_frK hδ'
    (fun l ↦ (hψ_an (τ l)).differentiableOn)
    (hψ_conv.congr_right (hψInf_an.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_id)
      (convex_ball b δ').isPreconnected hw₁_δ' hev_w1))
    rfl (by rw [deriv_id]; exact one_ne_zero) (hp_top.comp hsub_top)
    fun l w hw ↦ hψ_inv (τ l) w hw

/-- **Fixed-point multiplier lower bound**: if $P \in \mathbb{C}[X]$ ($\deg(P) \ge 2$) is
post-critically finite and $P(z_0) = z_0$ with $\mu(P, z_0) \ne 0$, then
$1 < \lVert \mu(P, z_0) \rVert$. -/
theorem IsPostcriticallyFinite.one_lt_norm_fixedPtMultiplier_of_ne_zero {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hP : P.IsPostcriticallyFinite) {z₀ : ℂ}
    (hz₀ : Function.IsFixedPt P.eval z₀) (hμ : Dynamics.fixedPtMultiplier P.eval z₀ ≠ 0) :
    1 < ‖Dynamics.fixedPtMultiplier P.eval z₀‖ := by
  rw [Dynamics.fixedPtMultiplier_apply] at hμ ⊢
  by_contra hle; replace hle : ‖_root_.deriv P.eval z₀‖ ≤ 1 := not_lt.mp hle
  obtain ⟨δ, g, hδ, hg⟩ := hP.exists_analyticOnNhd_iterate_inv hd hz₀ hμ
  obtain ⟨φ, gInf, hφ_mono, _, hg_conv⟩ := exists_subseq_tendstoLocallyUniformlyOn_of_norm_le
    isOpen_ball (fun n ↦ (hg (n + 1) (Nat.succ_pos n)).1.differentiableOn)
    fun n w hw ↦ (hg (n + 1) (Nat.succ_pos n)).2.2.2.2 w hw
  have hd_lim : Tendsto (fun k ↦ ‖_root_.deriv P.eval z₀‖⁻¹ ^ (φ k + 1)) atTop
      (𝓝 ‖_root_.deriv gInf z₀‖) :=
    ((hg_conv.deriv (Eventually.of_forall fun k ↦
      (hg (φ k + 1) (Nat.succ_pos _)).1.differentiableOn)
      isOpen_ball).tendsto_at (mem_ball_self hδ)).norm.congr fun k ↦ by
      simp only [Function.comp_apply, (hg (φ k + 1) (Nat.succ_pos _)).2.2.2.1, norm_pow, norm_inv]
  rcases lt_or_eq_of_le hle with hlt1 | heq1
  · exact not_tendsto_nhds_of_tendsto_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (norm_pos_iff.mpr hμ)).mpr hlt1)).comp
        (hφ_mono.add_const 1).tendsto_atTop) _ hd_lim
  · by_cases hz₀F : z₀ ∈ Dynamics.fatouSet P.eval
    · exact not_norm_deriv_eq_one_fatouSet hd hP hz₀ heq1 hz₀F
    · have hz₀_frK : z₀ ∈ frontier P.filledJuliaSet := by
        rwa [← juliaSet_eval_eq_frontier_filledJuliaSet hd, Dynamics.mem_juliaSet_iff]
      have hgInf_z0 : gInf z₀ = z₀ := tendsto_nhds_unique (hg_conv.tendsto_at (mem_ball_self hδ))
        (by simpa only [(hg _ (Nat.succ_pos _)).2.2.1] using (tendsto_const_nhds (x := z₀)))
      have hgInf_deriv_ne : _root_.deriv gInf z₀ ≠ 0 := by
        rw [show (fun k ↦ ‖_root_.deriv P.eval z₀‖⁻¹ ^ (φ k + 1)) = fun _ ↦ (1 : ℝ) by
          ext k; rw [heq1, inv_one, one_pow]] at hd_lim
        exact norm_ne_zero_iff.mp
          ((tendsto_nhds_unique hd_lim tendsto_const_nhds).symm ▸ one_ne_zero)
      exact false_of_tendstoLocallyUniformlyOn_rightInv_frontier hd hz₀_frK hδ
        (fun k ↦ (hg (φ k + 1) (Nat.succ_pos _)).1.differentiableOn) hg_conv hgInf_z0
        hgInf_deriv_ne (hφ_mono.add_const 1).tendsto_atTop
        fun k w hw ↦ (hg (φ k + 1) (Nat.succ_pos _)).2.1 w hw

/-- **Fixed-point dichotomy**: every fixed point of a post-critically finite $P \in \mathbb{C}[X]$
with $\mathrm{natDegree}(P) \ge 2$ is either superattracting or repelling. -/
theorem IsPostcriticallyFinite.isSuperattractingFixedPt_or_isRepellingFixedPt {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hP : P.IsPostcriticallyFinite) {z₀ : ℂ}
    (hz₀ : Function.IsFixedPt P.eval z₀) :
    Dynamics.IsSuperattractingFixedPt P.eval z₀ ∨ Dynamics.IsRepellingFixedPt P.eval z₀ :=
  (eq_or_ne (_root_.deriv P.eval z₀) 0).imp (fun h0 ↦ ⟨hz₀, P.differentiable z₀, h0⟩)
    fun hne ↦ ⟨hz₀, P.differentiable z₀, hP.one_lt_norm_fixedPtMultiplier_of_ne_zero hd hz₀ hne⟩

/-- **Periodic-point multiplier lower bound**: if $P \in \mathbb{C}[X]$ is post-critically finite
with $\mathrm{natDegree}(P) \ge 2$, $m \ge 1$, and $P^{[m]}(z_0) = z_0$ has $\mu_m(P, z_0) \ne 0$,
then $1 < \lVert \mu_m(P, z_0) \rVert$. -/
theorem IsPostcriticallyFinite.one_lt_norm_periodicMultiplier_of_ne_zero {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hP : P.IsPostcriticallyFinite) {m : ℕ} (hm : 1 ≤ m) {z₀ : ℂ}
    (hz₀ : Function.IsPeriodicPt P.eval m z₀)
    (hμ : Dynamics.periodicMultiplier P.eval m z₀ ≠ 0) :
    1 < ‖Dynamics.periodicMultiplier P.eval m z₀‖ := by
  let Q : ℂ[X] := P.polyIterate m
  have hQ_eval : Q.eval = P.eval^[m] := _root_.funext fun x ↦ eval_polyIterate P m x
  have hQ_deg : 2 ≤ Q.natDegree := (natDegree_polyIterate P m).symm ▸ (pow_one 2).symm.le.trans
    ((Nat.pow_le_pow_right (by decide) hm).trans (Nat.pow_le_pow_left hd m))
  have hμ_eq :
      Dynamics.periodicMultiplier P.eval m z₀ = Dynamics.fixedPtMultiplier Q.eval z₀ := by
    rw [Dynamics.periodicMultiplier_def, Dynamics.fixedPtMultiplier_apply, hQ_eval]
  rw [hμ_eq] at hμ ⊢
  exact (hP.polyIterate m).one_lt_norm_fixedPtMultiplier_of_ne_zero hQ_deg
    ((eval_polyIterate P m z₀).trans hz₀) hμ

/-- **Periodic-point dichotomy**: every $m$-periodic point ($m \ge 1$) of a post-critically finite
$P \in \mathbb{C}[X]$ ($\deg(P) \ge 2$) is either superattracting or repelling. -/
theorem IsPostcriticallyFinite.isSuperattractingPeriodicPt_or_isRepellingPeriodicPt {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hP : P.IsPostcriticallyFinite) {m : ℕ} (hm : 1 ≤ m) {z₀ : ℂ}
    (hz₀ : Function.IsPeriodicPt P.eval m z₀) :
    Dynamics.IsSuperattractingPeriodicPt P.eval m z₀ ∨
      Dynamics.IsRepellingPeriodicPt P.eval m z₀ :=
  (eq_or_ne (Dynamics.periodicMultiplier P.eval m z₀) 0).imp
    (fun h0 ↦ ⟨hm, hz₀, (P.differentiable.iterate m) z₀, h0⟩)
    fun hne ↦ ⟨hm, hz₀, (P.differentiable.iterate m) z₀,
      hP.one_lt_norm_periodicMultiplier_of_ne_zero hd hm hz₀ hne⟩

/-- A post-critically finite $P \in \mathbb{C}[X]$ of degree $\ge 2$ has no indifferent cycles. -/
theorem IsPostcriticallyFinite.not_isIndifferentPeriodicPt {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hP : P.IsPostcriticallyFinite) {m : ℕ} {z₀ : ℂ} :
    ¬ Dynamics.IsIndifferentPeriodicPt P.eval m z₀ := fun ⟨hm, hind⟩ ↦
  (hP.isSuperattractingPeriodicPt_or_isRepellingPeriodicPt hd hm hind.1).elim
    (fun ⟨_, hsup⟩ ↦ hsup.isAttractingFixedPt.not_isIndifferentFixedPt hind)
    fun ⟨_, hrep⟩ ↦ hind.not_isRepellingFixedPt hrep

/-- A post-critically finite $P \in \mathbb{C}[X]$ of degree $\ge 2$ has no parabolic cycles. -/
theorem IsPostcriticallyFinite.not_isParabolicPeriodicPt {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hP : P.IsPostcriticallyFinite) {m : ℕ} {z₀ : ℂ} :
    ¬ Dynamics.IsParabolicPeriodicPt P.eval m z₀ :=
  fun hpar ↦ hP.not_isIndifferentPeriodicPt hd hpar.isIndifferentPeriodicPt

/-- Every attracting cycle of a post-critically finite $P \in \mathbb{C}[X]$ ($\deg \ge 2$) is
superattracting. -/
theorem IsPostcriticallyFinite.isSuperattractingPeriodicPt_of_isAttractingPeriodicPt {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hP : P.IsPostcriticallyFinite) {m : ℕ} {z₀ : ℂ}
    (hatt : Dynamics.IsAttractingPeriodicPt P.eval m z₀) :
    Dynamics.IsSuperattractingPeriodicPt P.eval m z₀ :=
  (hP.isSuperattractingPeriodicPt_or_isRepellingPeriodicPt hd hatt.1 hatt.2.1).resolve_right
    fun hrep ↦ hatt.2.not_isRepellingFixedPt hrep.2
end MultiplierDichotomy
section Witnesses
/-- Over any integral domain $R$ of characteristic zero, $X^2 - C(2) \in R[X]$ is post-critically
finite, with critical orbit $\{-2, 2\}$. -/
theorem isPostcriticallyFinite_X_sq_sub_two {R : Type*} [CommRing R] [IsDomain R] [CharZero R] :
    IsPostcriticallyFinite (X ^ 2 - C (2 : R)) := by
  let P : R[X] := X ^ 2 - C (2 : R)
  have hcrit : P.criticalPoints = {0} := by
    rw [show P = X ^ 2 + C (-2 : R) by simp [P, sub_eq_add_neg], criticalPoints_X_sq_add_C]
  have hiter : ∀ n ≥ 1, P.eval^[n] (0 : R) = -2 ∨ P.eval^[n] (0 : R) = 2 := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | _
      · left; simp [P]
      · rw [Function.iterate_succ_apply']
        rcases ih (by omega) with h | h <;> { right; rw [h]; simp [P]; norm_num }
  refine isPostcriticallyFinite_iff.mpr
    (((Set.finite_singleton (2 : R)).insert (-2 : R)).subset fun z hz ↦ ?_)
  obtain ⟨n, hn, c, hc, rfl⟩ := mem_postCriticalSet.mp hz
  rw [hcrit, Set.mem_singleton_iff] at hc; subst hc
  exact (hiter n hn).elim (fun h ↦ Set.mem_insert_iff.mpr (Or.inl h))
    fun h ↦ Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h))

/-- The Chebyshev polynomial $X^2 - C(2) \in \mathbb{C}[X]$ fixes $2 \in \mathbb{C}$ as a
repelling fixed point with multiplier $4$. -/
theorem isRepellingFixedPt_X_sq_sub_two :
    Dynamics.IsRepellingFixedPt (X ^ 2 - C (2 : ℂ)).eval (2 : ℂ) :=
  ⟨by change (X ^ 2 - C (2 : ℂ)).eval 2 = 2; simp; norm_num,
    (X ^ 2 - C (2 : ℂ)).differentiable 2, by rw [Polynomial.deriv]; simp; norm_num⟩

private lemma natDegree_half_smul_X_add_X_sq :
    ((1 / 2 : ℂ) • (X : ℂ[X]) + X ^ 2).natDegree = 2 := by
  rw [show ((1 / 2 : ℂ) • (X : ℂ[X]) + X ^ 2) = X ^ 2 + C (1 / 2 : ℂ) * X by
    simp [smul_eq_C_mul, add_comm],
    natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by simp))]
  simp

/-- The quadratic polynomial $(1 / 2) X + X^2 \in \mathbb{C}[X]$ fixes $0 \in \mathbb{C}$ with
attracting non-zero multiplier $1 / 2$, and is therefore not post-critically finite. -/
theorem not_isPostcriticallyFinite_half_smul_X_add_X_sq :
    ¬ IsPostcriticallyFinite ((1 / 2 : ℂ) • (X : ℂ[X]) + X ^ 2) := fun hP ↦ by
  let P : ℂ[X] := (1 / 2 : ℂ) • (X : ℂ[X]) + X ^ 2
  have hfix : Function.IsFixedPt P.eval 0 := by change P.eval 0 = 0; simp [P]
  have hderiv : _root_.deriv P.eval 0 = (1 / 2 : ℂ) := by rw [Polynomial.deriv]; simp [P]
  rcases hP.isSuperattractingFixedPt_or_isRepellingFixedPt natDegree_half_smul_X_add_X_sq.ge hfix
    with ⟨_, _, h0⟩ | ⟨_, _, h1⟩ <;> [rw [hderiv] at h0; rw [hderiv] at h1] <;> norm_num at *

/-- Concrete non-vacuity and sharpness witnesses for the post-critically finite periodic-point
multiplier dichotomy on $X^2$, $X^2 - C(2)$, $(1/2) X + X^2$, and $C(i) X$. -/
theorem exists_isPostcriticallyFinite_periodicPt_witnesses :
    (∃ P : ℂ[X], 2 ≤ P.natDegree ∧ P.IsPostcriticallyFinite ∧
      Dynamics.IsSuperattractingPeriodicPt P.eval 1 0) ∧
    (∃ P : ℂ[X], 2 ≤ P.natDegree ∧ P.IsPostcriticallyFinite ∧
      Dynamics.IsRepellingPeriodicPt P.eval 1 2) ∧
    (∃ P : ℂ[X], 2 ≤ P.natDegree ∧ ¬ P.IsPostcriticallyFinite ∧
      Dynamics.IsAttractingPeriodicPt P.eval 1 0 ∧
      ¬ Dynamics.IsSuperattractingPeriodicPt P.eval 1 0) ∧
    (∃ P : ℂ[X], P.natDegree = 1 ∧ P.IsPostcriticallyFinite ∧
      Dynamics.IsIndifferentPeriodicPt P.eval 1 0) := by
  refine ⟨⟨X ^ 2, by simp, isPostcriticallyFinite_X_pow le_rfl, ?_⟩,
    ⟨X ^ 2 - C 2, by rw [sub_eq_add_neg, ← map_neg, natDegree_add_C, natDegree_X_pow],
      isPostcriticallyFinite_X_sq_sub_two,
      Dynamics.isRepellingPeriodicPt_one_iff.mpr isRepellingFixedPt_X_sq_sub_two⟩,
    ⟨(1 / 2 : ℂ) • (X : ℂ[X]) + X ^ 2, natDegree_half_smul_X_add_X_sq.ge,
      not_isPostcriticallyFinite_half_smul_X_add_X_sq, ?_, ?_⟩,
    ⟨C Complex.I * X, natDegree_C_mul_X Complex.I Complex.I_ne_zero, ?_, ?_⟩⟩
  · exact Dynamics.isSuperattractingPeriodicPt_one_iff.mpr
      ⟨by simp [Function.IsFixedPt], (X ^ 2 : ℂ[X]).differentiable 0,
        by rw [Polynomial.deriv]; simp⟩
  · exact Dynamics.isAttractingPeriodicPt_one_iff.mpr
      ⟨by simp [Function.IsFixedPt], ((1 / 2 : ℂ) • (X : ℂ[X]) + X ^ 2).differentiable 0,
        by rw [Polynomial.deriv]; simp; norm_num⟩
  · rw [Dynamics.isSuperattractingPeriodicPt_one_iff]
    rintro ⟨_, _, h0⟩; rw [Polynomial.deriv] at h0; simp at h0
  · refine isPostcriticallyFinite_iff.mpr (Set.Finite.subset Set.finite_empty fun z hz ↦ ?_)
    obtain ⟨_, _, c, hc, rfl⟩ := mem_postCriticalSet.mp hz
    rw [mem_criticalPoints] at hc; simp [Complex.I_ne_zero] at hc
  · exact Dynamics.isIndifferentPeriodicPt_one_iff.mpr
      ⟨by simp [Function.IsFixedPt], (C Complex.I * X).differentiable 0,
        by rw [Polynomial.deriv]; simp⟩
end Witnesses
end Polynomial
