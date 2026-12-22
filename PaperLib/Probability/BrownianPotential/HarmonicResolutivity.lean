module

public import PaperLib.Probability.BrownianPotential.ControlledConvergence
public import PaperLib.Probability.BrownianPotential.HarmonicMeasure
public import TauCeti.Analysis.PDE.Perron.Barrier

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.PDE.Harnack.Convergence
import TauCeti.Analysis.PDE.Harnack.PoissonKernel

/-!
# Port–Stone Harmonicity and Controlled Resolutivity of Brownian Harmonic Measure

This module proves Port–Stone harmonicity and classical boundary attainment of the stochastic
Dirichlet operator $H_D f$ on bounded open subsets $D \subseteq \mathbb{R}^d$, Harnack
integrability propagation across connected bounded regular domains, and Cornea–Beznea controlled
resolutivity $H_D f \xrightarrow{H_D g} f$ with uniqueness for $\omega_D^{x_0}$-integrable Borel
boundary data, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.eqOn_brownianHarmonicOp_of_harmonicOnNhd_continuousOn_closure`: exhaustion
  representation for classical harmonic functions.
* `ProbabilityTheory.harmonicOnNhd_brownianHarmonicOp_of_continuousOn`,
  `ProbabilityTheory.tendsto_brownianHarmonicOp_nhdsWithin_of_continuousOn`: Port–Stone
  harmonicity and classical boundary attainment for continuous boundary data on regular domains.
* `ProbabilityTheory.harmonicOnNhd_brownianHarmonicOp_of_bdd`,
  `ProbabilityTheory.integrable_brownianHarmonicMeasure_of_isConnected`,
  `ProbabilityTheory.harmonicOnNhd_brownianHarmonicOp_of_integrable`: bounded and integrable
  Borel harmonicity and Harnack integrability propagation.
* `ProbabilityTheory.exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp`,
  `ProbabilityTheory.isResolutiveControlled_of_integrable_brownianHarmonicMeasure`,
  `ProbabilityTheory.eqOn_brownianHarmonicOp_of_tendstoControlled`: Cornea–Beznea controlled
  resolutivity and uniqueness.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 4. Port–Stone and Beznea Harmonicity and Controlled Resolutivity -/
/-- Exhaustion representation: on a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), if $u$
is harmonic on $D$, continuous on $\overline{D}$, and agrees with $f$ on $\partial D$, then $H_D f
= u$ on $D$. -/
theorem eqOn_brownianHarmonicOp_of_harmonicOnNhd_continuousOn_closure {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HarmonicOnNhd u D)
    (huc : ContinuousOn u (closure D)) (huf : EqOn u f (frontier D)) :
    EqOn (brownianHarmonicOp d D f) u D := by
  classical
  intro x hxD
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := (closure D).piecewise u 0
  have hu₀_meas : Measurable u₀ :=
    huc.measurable_piecewise continuousOn_const isClosed_closure.measurableSet
  obtain ⟨Cu, hCu⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn huc
  have hCu_nn : 0 ≤ Cu := (norm_nonneg (u x)).trans (hCu x (subset_closure hxD))
  have hu₀_bound (z : EuclideanSpace ℝ (Fin d)) : ‖u₀ z‖ ≤ Cu := by
    dsimp only [u₀]
    by_cases hz : z ∈ closure D
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]; exact hCu z hz
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]; simpa using hCu_nn
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := canonExh D
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp ((iUnion_canonExh hD).symm ▸ hxD)
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun i ↦
    subset_closure.trans (canonExh_closure_subset D i)
  have hstep_i (i : ℕ) (hi : i₀ ≤ i) :
      ∫ ω, u₀ (stablePathEval d 2 (stableExitTime d 2 (U i) ω).toReal ω)
        ∂(stablePathMeasure d 2 x) = u x := by
    have hu₀_harm : HarmonicOnNhd u₀ (closure (U i)) := fun y hy ↦ by
      have hyU1 : y ∈ U (i + 1) := canonExh_closure_subset D i hy
      refine (harmonicAt_congr_nhds ?_).mpr (hu y (canonExh_subset hD (i + 1) hyU1))
      filter_upwards [(canonExh_isOpen D (i + 1)).mem_nhds hyU1] with z hz
      exact Set.piecewise_eq_of_mem _ _ _ (subset_closure (canonExh_subset hD (i + 1) hz))
    rw [← brownianHarmonicOp_eq_integral_of_isBounded hd (canonExh_isOpen D i)
      (canonExh_isBounded D i) hu₀_meas x,
      brownianHarmonicOp_eq_self_of_harmonicOnNhd_closure hd (canonExh_isOpen D i)
        (canonExh_isBounded D i) (hU_mono hi hi₀) hu₀_harm]
    exact Set.piecewise_eq_of_mem _ _ _ (subset_closure hxD)
  have hae_sup := stableExitTime_exhaustion_ae zero_lt_two le_rfl hD U (canonExh_isOpen D)
    (canonExh_closure_subset D) (canonExh_subset hD) (iUnion_canonExh hD) x
  have hae_mono : ∀ᵐ ω ∂(stablePathMeasure d 2 x), Monotone (fun i ↦ stableExitTime d 2 (U i) ω) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      by_cases hij : i ≤ j
      · filter_upwards [stableExitTime_ae_mono zero_lt_two le_rfl (canonExh_isOpen D i)
          (canonExh_isOpen D j) (hU_mono hij) x] with ω hω _ using hω
      · exact Eventually.of_forall fun _ h ↦ absurd h hij
  have hae_fr_i : ∀ᵐ ω ∂(stablePathMeasure d 2 x), ∀ i ≥ i₀,
      stablePathEval d 2 (stableExitTime d 2 (U i) ω).toReal ω ∈ closure D := by
    rw [ae_all_iff]; intro i
    by_cases hi : i₀ ≤ i
    · filter_upwards [stableExitTime_lt_top_ae hd zero_lt_two le_rfl (canonExh_isOpen D i)
        (canonExh_isBounded D i) x,
        stableExitTime_ae_eval_mem_frontier (canonExh_isOpen D i) (hU_mono hi hi₀)]
        with ω hlt hfr _
      exact closure_mono (canonExh_subset hD i) (frontier_subset_closure (hfr hlt))
    · exact Eventually.of_forall fun _ h ↦ absurd h hi
  have hlim_int : Tendsto (fun i : ℕ ↦
      ∫ ω, u₀ (stablePathEval d 2 (stableExitTime d 2 (U i) ω).toReal ω)
        ∂(stablePathMeasure d 2 x)) atTop
      (𝓝 (∫ ω, u₀ (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω)
        ∂(stablePathMeasure d 2 x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cu) (fun i ↦
        (hu₀_meas.comp (measurable_stablePathEval_stableExitTime d 2 (U i))).aestronglyMeasurable)
      (integrable_const Cu) (fun _ ↦ Eventually.of_forall fun _ ↦ hu₀_bound _) ?_
    filter_upwards [hae_sup, hae_mono, hae_fr_i,
      stableExitTime_lt_top_ae hd zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eval_mem_frontier hD hxD] with ω hsup hmono hcl_i hltD hfrD
    have ht_lim := (ENNReal.continuousAt_toReal hltD.ne).tendsto.comp
      (hsup ▸ tendsto_atTop_iSup hmono)
    have hX_lim := ((continuousOn_stablePathEval_two d ω _ ENNReal.toReal_nonneg).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg))
    have hu_lim := ((huc _ (frontier_subset_closure (hfrD hltD))).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hX_lim
        (eventually_atTop.mpr ⟨i₀, hcl_i⟩))
    dsimp only [u₀]; rw [Set.piecewise_eq_of_mem _ _ _ (frontier_subset_closure (hfrD hltD))]
    exact hu_lim.congr' ((eventually_ge_atTop i₀).mono fun i hi ↦
      (Set.piecewise_eq_of_mem _ _ _ (hcl_i i hi)).symm)
  have hu₀_eq_ux : brownianHarmonicOp d D u₀ x = u x := by
    rw [brownianHarmonicOp_eq_integral_of_isBounded hd hD hbdd hu₀_meas x]
    exact tendsto_nhds_unique hlim_int (tendsto_atTop_of_eventually_const hstep_i)
  rw [← hu₀_eq_ux]; refine brownianHarmonicOp_congr_frontier hD hxD fun y hy ↦ ?_
  dsimp only [u₀]; rw [Set.piecewise_eq_of_mem _ _ _ (frontier_subset_closure hy)]
  exact (huf hy).symm

/-- **Port–Stone harmonicity for continuous boundary data** on bounded regular open sets. -/
theorem harmonicOnNhd_brownianHarmonicOp_of_continuousOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D)) :
    HarmonicOnNhd (brownianHarmonicOp d D f) D := by
  obtain ⟨u, hu, huc, huf⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hD hbdd hreg hf
  have heq := eqOn_brownianHarmonicOp_of_harmonicOnNhd_continuousOn_closure hd hD hbdd hu huc huf
  exact fun x hxD ↦ (harmonicAt_congr_nhds
    (Filter.mem_of_superset (hD.mem_nhds hxD) fun _ hy ↦ heq hy)).mpr (hu x hxD)

/-- **Classical Dirichlet boundary attainment for continuous boundary data** on bounded regular
open sets. -/
theorem tendsto_brownianHarmonicOp_nhdsWithin_of_continuousOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier D) :
    Tendsto (brownianHarmonicOp d D f) (𝓝[D] y) (𝓝 (f y)) := by
  obtain ⟨u, hu, huc, huf⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hD hbdd hreg hf
  have heq := eqOn_brownianHarmonicOp_of_harmonicOnNhd_continuousOn_closure hd hD hbdd hu huc huf
  have hulim : Tendsto u (𝓝[D] y) (𝓝 (f y)) := by
    rw [← huf hy]
    exact ((huc y (frontier_subset_closure hy)).tendsto).mono_left
      (nhdsWithin_mono y subset_closure)
  exact hulim.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun _ hx ↦ (heq hx).symm)

/-- **Harnack equicontinuity convergence for uniformly bounded harmonic sequences**: if $(u_n)$ is
harmonic and uniformly bounded by $M$ on an open set $D \subseteq \mathbb{R}^d$, and $u_n \to u$
pointwise on $D$, then $u$ is harmonic on $D$. -/
theorem harmonicOnNhd_of_tendsto_atTop_of_bdd {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hharm : ∀ n, HarmonicOnNhd (u_seq n) D) {M : ℝ}
    (hbdd : ∀ n, ∀ x ∈ D, |u_seq n x| ≤ M)
    (hlim : ∀ x ∈ D, Tendsto (fun n ↦ u_seq n x) atTop (𝓝 (u x))) : HarmonicOnNhd u D := by
  refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn (p := atTop) hD (.of_forall hharm) ?_
  rw [hD.tendstoLocallyUniformlyOn_iff_forall_tendsto]; intro c hc
  obtain ⟨R, hR, hballD⟩ := Metric.isOpen_iff.mp hD c hc
  have hmod (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hrR : r < R) (y : EuclideanSpace ℝ (Fin d))
      (hy : y ∈ closedBall c r) :
      |u_seq n y - u_seq n c| ≤ (((R + r) / (R - r)) ^ d - 1) * (2 * M) := by
    have hc_mem : c ∈ closedBall c r := mem_closedBall_self hr0
    have hp := (hharm n).add (harmonicOnNhd_const M) |>.mono hballD
    have hn := (hharm n).neg.add (harmonicOnNhd_const M) |>.mono hballD
    have h1 := hp.le_add_div_sub_pow_mul_of_nonneg
      (fun z hz ↦ by dsimp only [Pi.add_apply]; linarith [(abs_le.mp (hbdd n z (hballD hz))).1])
      hrR hy hc_mem
    have h2 := hn.le_add_div_sub_pow_mul_of_nonneg (fun z hz ↦ by
        dsimp only [Pi.add_apply, Pi.neg_apply]; linarith [(abs_le.mp (hbdd n z (hballD hz))).2])
      hrR hy hc_mem
    rw [finrank_euclideanSpace_fin] at h1 h2
    have hge1 : 1 ≤ ((R + r) / (R - r)) ^ d :=
      one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))
    have hm1 := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hbdd n c hc)).1] : -u_seq n c + M ≤ 2 * M) (sub_nonneg.mpr hge1)
    have hm2 := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hbdd n c hc)).2] : u_seq n c + M ≤ 2 * M) (sub_nonneg.mpr hge1)
    dsimp only [Pi.add_apply, Pi.neg_apply] at h1 h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmod_u (r : ℝ) (hr0 : 0 ≤ r) (hrR : r < R) (y : EuclideanSpace ℝ (Fin d))
      (hy : y ∈ closedBall c r) : |u y - u c| ≤ (((R + r) / (R - r)) ^ d - 1) * (2 * M) :=
    le_of_tendsto' (((hlim y (hballD (closedBall_subset_ball hrR hy))).sub (hlim c hc)).abs)
      fun n ↦ hmod n r hr0 hrR y hy
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]; intro ε hε
  have hcont0 : ContinuousAt (fun r : ℝ ↦ (((R + r) / (R - r)) ^ d - 1) * (2 * M)) 0 :=
    ((((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by simp [hR.ne'])).pow d).sub
      continuousAt_const).mul continuousAt_const
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont0.tendsto.eventually
    (Iio_mem_nhds (by simp [div_self hR.ne']; linarith : _ < ε / 3)))
  let r : ℝ := min (δ / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hR)
  have hr_lt_R : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hr_small : (((R + r) / (R - r)) ^ d - 1) * (2 * M) < ε / 3 :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
           exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have hc_ev : ∀ᶠ n in atTop, |u_seq n c - u c| < ε / 3 :=
    (Metric.tendsto_nhds.mp (hlim c hc) (ε / 3) (by positivity)).mono fun _ hn ↦ by
      rwa [Real.dist_eq] at hn
  rw [eventually_prod_iff]
  refine ⟨_, hc_ev, (· ∈ ball c r), isOpen_ball.mem_nhds (mem_ball_self hr_pos),
    fun {n} hn {y} hy ↦ ?_⟩
  have h1 := hmod n r hr_pos.le hr_lt_R y (ball_subset_closedBall hy)
  have h2 := hmod_u r hr_pos.le hr_lt_R y (ball_subset_closedBall hy)
  change dist (u y) (u_seq n y) < ε; rw [Real.dist_eq]
  have ht1 := abs_sub_le (u y) (u c) (u_seq n y)
  have ht2 := abs_sub_le (u c) (u_seq n c) (u_seq n y)
  rw [abs_sub_comm (u c) (u_seq n c), abs_sub_comm (u_seq n c) (u_seq n y)] at ht2; linarith

private lemma posPart_sub_negPart {α : Type*} (f : α → ℝ) (z : α) :
    max (f z) 0 - max (-f z) 0 = f z := by
  rcases le_total 0 (f z) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma integrable_posPart {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (hint : Integrable f μ) : Integrable (fun z ↦ max (f z) 0) μ :=
  hint.norm.mono' (hf.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _))

private def eapproxReal {α : Type*} [MeasurableSpace α] (q : α → ℝ) (n : ℕ) : SimpleFunc α ℝ :=
  (SimpleFunc.eapprox (fun z ↦ ENNReal.ofReal (q z)) n).map ENNReal.toReal

private lemma eapproxReal_spec {α : Type*} [MeasurableSpace α] {q : α → ℝ}
    (hqm : Measurable q) (hq0 : ∀ z, 0 ≤ q z) :
    (∀ n z, 0 ≤ eapproxReal q n z) ∧ (∀ n z, eapproxReal q n z ≤ q z) ∧
    (∀ z, Monotone (fun n ↦ eapproxReal q n z)) ∧
    ∀ z, Tendsto (fun n ↦ eapproxReal q n z) atTop (𝓝 (q z)) := by
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun n z ↦ ?_,
    fun z _ m hnm ↦ ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top _ m z).ne
      (SimpleFunc.monotone_eapprox _ hnm z), fun z ↦ ?_⟩
  · have hle : SimpleFunc.eapprox (fun w ↦ ENNReal.ofReal (q w)) n z ≤ ENNReal.ofReal (q z) :=
      (le_iSup (fun k ↦ (SimpleFunc.eapprox (fun w ↦ ENNReal.ofReal (q w)) k : α → ℝ≥0∞) z)
        n).trans_eq (SimpleFunc.iSup_eapprox_apply hqm.ennreal_ofReal z)
    simpa [eapproxReal, ENNReal.toReal_ofReal (hq0 z)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  · simpa [eapproxReal, ENNReal.toReal_ofReal (hq0 z), Function.comp_def] using
      (ENNReal.continuousAt_toReal (x := ENNReal.ofReal (q z)) ENNReal.ofReal_ne_top).tendsto.comp
        (SimpleFunc.tendsto_eapprox hqm.ennreal_ofReal z)

private lemma borel_simpleFunc_induction {d : ℕ} {P : (EuclideanSpace ℝ (Fin d) → ℝ) → Prop}
    (hcont : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → P g)
    (hlin : ∀ (α : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ),
      Measurable f₁ → Measurable f₂ → (∀ z, |f₁ z| ≤ B) → (∀ z, |f₂ z| ≤ B) →
      P f₁ → P f₂ → P (fun z ↦ f₁ z + α * f₂ z))
    (hmono1 : ∀ (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ n, Measurable (φ n)) → Measurable ψ → (∀ n z, 0 ≤ φ n z) → (∀ n z, φ n z ≤ 1) →
      (∀ z, Monotone (fun n ↦ φ n z)) → (∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (ψ z))) →
      (∀ n, P (φ n)) → P ψ) :
    (∀ {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s → P (s.indicator 1)) ∧
    ∀ φ : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ, P φ := by
  have hind_abs {s : Set (EuclideanSpace ℝ (Fin d))} (z : EuclideanSpace ℝ (Fin d)) :
      |(s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) z)| ≤ 1 :=
    abs_le.mpr ⟨(neg_nonpos.mpr (zero_le_one : (0 : ℝ) ≤ 1)).trans
      (Set.indicator_nonneg (s := s) (fun _ _ ↦ zero_le_one) z),
      Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) z⟩
  have hind : ∀ {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s → P (s.indicator 1) := by
    intro s hs
    refine MeasurableSet.induction_on_open (C := fun t _ ↦ P (t.indicator 1))
      (fun U hU ↦ ?_) (fun t ht iht ↦ ?_) (fun B hdisj hBm ih ↦ ?_) s hs
    · by_cases hU_univ : U = univ
      · rw [show U.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 1 by ext; simp [hU_univ]]
        exact hcont _ continuous_const
      · have hne : Uᶜ.Nonempty := nonempty_compl.mpr hU_univ
        let g (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := min 1 ((n : ℝ) * infDist z Uᶜ)
        have hgc (n : ℕ) : Continuous (g n) :=
          continuous_const.min (continuous_const.mul (continuous_infDist_pt Uᶜ))
        refine hmono1 g _ (fun n ↦ (hgc n).measurable)
          (measurable_const.indicator hU.measurableSet)
          (fun n z ↦ le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) infDist_nonneg))
          (fun _ _ ↦ min_le_left _ _)
          (fun z _ _ hmn ↦ min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn)
            infDist_nonneg)) (fun z ↦ ?_) (fun n ↦ hcont _ (hgc n))
        by_cases hz : z ∈ U
        · have hpos : 0 < infDist z Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp fun hzc ↦ hzc hz
          obtain ⟨N, hN⟩ := exists_nat_ge (1 / infDist z Uᶜ)
          rw [Set.indicator_of_mem hz, Pi.one_apply]
          exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
            min_eq_left ((div_le_iff₀ hpos).mp (hN.trans (Nat.cast_le.mpr hn)))
        · simp [g, hz, infDist_zero_of_mem (mem_compl hz)]
    · rw [show tᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun z ↦ (1 : ℝ) + (-1 : ℝ) * t.indicator 1 z by ext z; by_cases hz : z ∈ t <;> simp [hz]]
      exact hlin (-1) _ _ 1 measurable_const (measurable_const.indicator ht)
        (fun _ ↦ by norm_num) hind_abs (hcont _ continuous_const) iht
    · let F (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
        (B k).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
      let S (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ k ∈ Finset.range n, F k z
      have hS0 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ S n z :=
        Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
      have hS1 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : S n z ≤ 1 := by
        dsimp only [S, F]
        by_cases h : ∃ k ∈ Finset.range n, z ∈ B k
        · obtain ⟨k₀, hk₀, hzk₀⟩ := h
          rw [Finset.sum_eq_single k₀
            (fun k _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hzk₀) _)
            (fun hnot ↦ absurd hk₀ hnot), Set.indicator_of_mem hzk₀, Pi.one_apply]
        · push Not at h
          rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (h k hk) _]; exact zero_le_one
      have hSP (n : ℕ) : P (S n) := by
        induction n with
        | zero => simpa [S] using hcont _ continuous_const
        | succ n ihS =>
          rw [show S (n + 1) = fun z ↦ S n z + 1 * F n z by
            ext z; simp [S, Finset.sum_range_succ, one_mul]]
          exact hlin 1 _ _ 1 (Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hBm k))
            (measurable_const.indicator (hBm n))
            (fun z ↦ abs_le.mpr ⟨by linarith [hS0 n z], hS1 n z⟩) hind_abs ihS (ih n)
      refine hmono1 S _
        (fun n ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hBm k))
        (measurable_const.indicator (.iUnion hBm)) hS0 hS1
        (fun z _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
          fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) (fun z ↦ ?_) hSP
      dsimp only [S, F]
      by_cases hz : z ∈ ⋃ k, B k
      · obtain ⟨k₀, hzk₀⟩ := mem_iUnion.mp hz
        rw [Set.indicator_of_mem hz, Pi.one_apply]
        refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn ↦ ?_
        rw [Finset.sum_eq_single k₀
          (fun k _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hzk₀) _)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hn)) hnot),
          Set.indicator_of_mem hzk₀, Pi.one_apply]
      · rw [Set.indicator_of_notMem hz]
        exact tendsto_const_nhds.congr fun n ↦ (Finset.sum_eq_zero fun k _ ↦
          Set.indicator_of_notMem (fun hzk ↦ hz (mem_iUnion.mpr ⟨k, hzk⟩)) _).symm
  refine ⟨hind, fun φ ↦ ?_⟩
  refine SimpleFunc.induction (motive := fun ψ ↦ P ψ) (fun c {s} hs ↦ ?_) (fun f g _ hf hg ↦ ?_) φ
  · rw [show ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) =
      fun z ↦ (0 : ℝ) + c * s.indicator 1 z by
        ext z; by_cases hz : z ∈ s <;> simp [SimpleFunc.coe_piecewise, hz]]
    exact hlin c _ _ 1 measurable_const (measurable_const.indicator hs)
      (fun _ ↦ by norm_num) hind_abs (hcont _ continuous_const) (hind hs)
  · let B : ℝ := (∑ r ∈ f.range, |r|) + ∑ r ∈ g.range, |r|
    have hf0 : 0 ≤ ∑ r ∈ f.range, |r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hg0 : 0 ≤ ∑ r ∈ g.range, |r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [show ⇑(f + g) = fun z ↦ f z + 1 * g z by ext z; simp]
    exact hlin 1 f g B f.measurable g.measurable
      (fun z ↦ (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (f.mem_range_self z)).trans
        (by dsimp [B]; linarith))
      (fun z ↦ (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (g.mem_range_self z)).trans
        (by dsimp [B]; linarith)) hf hg

private lemma harmonicOnNhd_brownianHarmonicOp_simpleFunc {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w) :
    (∀ {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s →
      HarmonicOnNhd (brownianHarmonicOp d D (s.indicator 1)) D) ∧
    ∀ φ : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ, HarmonicOnNhd (brownianHarmonicOp d D φ) D :=
  borel_simpleFunc_induction
    (fun g hgc ↦ harmonicOnNhd_brownianHarmonicOp_of_continuousOn hd hD hbdd hreg hgc.continuousOn)
    (fun α f₁ f₂ B hf₁m hf₂m hf₁b hf₂b hh₁ hh₂ x hxD ↦ by
      have hi₁ := fun y ↦ Integrable.of_bound (μ := brownianHarmonicMeasure d D y)
        hf₁m.aestronglyMeasurable B
        (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf₁b z)
      have hi₂ := fun y ↦ Integrable.of_bound (μ := brownianHarmonicMeasure d D y)
        hf₂m.aestronglyMeasurable B
        (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf₂b z)
      refine (harmonicAt_congr_nhds (Filter.mem_of_superset (hD.mem_nhds hxD) fun y _ ↦ ?_)).mpr
        ((hh₁.add (hh₂.const_smul (c := α))) x hxD)
      change brownianHarmonicOp d D (f₁ + fun z ↦ α * f₂ z) y =
        brownianHarmonicOp d D f₁ y + α * brownianHarmonicOp d D f₂ y
      rw [brownianHarmonicOp_add (hi₁ y) ((hi₂ y).const_mul α), brownianHarmonicOp_const_mul])
    (fun φ ψ hφm _ hφ0 hφ1 _ hlim hh ↦ harmonicOnNhd_of_tendsto_atTop_of_bdd hD hh
        (fun n x hx ↦ abs_brownianHarmonicOp_le hD hx zero_le_one fun z _ ↦
          abs_le.mpr ⟨by linarith [hφ0 n z], hφ1 n z⟩)
        (fun x _ ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
          (fun n ↦ (hφm n).aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (hφ0 n z)]; exact hφ1 n z) (Eventually.of_forall hlim)))

/-- Harmonicity of $H_D(\mathbf{1}_s)$ for every Borel measurable set $s \subseteq \mathbb{R}^d$ on
a bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem harmonicOnNhd_brownianHarmonicOp_indicator {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    HarmonicOnNhd (brownianHarmonicOp d D (s.indicator 1)) D :=
  (harmonicOnNhd_brownianHarmonicOp_simpleFunc hd hD hbdd hreg).1 hs

/-- **Port–Stone harmonicity for bounded Borel boundary data**: on a bounded regular open set $D
\subseteq \mathbb{R}^d$ ($d \ge 1$), for every Borel measurable $f$ bounded on $\partial D$,
`brownianHarmonicOp d D f` is harmonic on $D$. -/
theorem harmonicOnNhd_brownianHarmonicOp_of_bdd {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ z ∈ frontier D, |f z| ≤ M) : HarmonicOnNhd (brownianHarmonicOp d D f) D := by
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (frontier D).indicator f z + M'
  have hqm : Measurable q := (hf.indicator isClosed_frontier.measurableSet).add measurable_const
  have hq0 (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ q z := by
    by_cases hz : z ∈ frontier D
    · simp only [q, Set.indicator_of_mem hz]
      linarith [(abs_le.mp ((hM z hz).trans (le_max_left M 0))).1]
    · simp [q, hz, hM'0]
  have hq2M (z : EuclideanSpace ℝ (Fin d)) : q z ≤ 2 * M' := by
    by_cases hz : z ∈ frontier D
    · simp only [q, Set.indicator_of_mem hz]
      linarith [(abs_le.mp ((hM z hz).trans (le_max_left M 0))).2]
    · simp [q, hz]; linarith
  obtain ⟨hφ0, hφle, -, hφlim⟩ := eapproxReal_spec hqm hq0
  have hq_harm : HarmonicOnNhd (brownianHarmonicOp d D q) D :=
    harmonicOnNhd_of_tendsto_atTop_of_bdd hD
      (fun n ↦ (harmonicOnNhd_brownianHarmonicOp_simpleFunc hd hD hbdd hreg).2 (eapproxReal q n))
      (fun n x hx ↦ abs_brownianHarmonicOp_le hD hx (by positivity) fun z _ ↦
        abs_le.mpr ⟨by linarith [hφ0 n z], (hφle n z).trans (hq2M z)⟩)
      (fun x _ ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M')
        (fun n ↦ (eapproxReal q n).measurable.aestronglyMeasurable) (integrable_const (2 * M'))
        (fun n ↦ Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hφ0 n z)]; exact (hφle n z).trans (hq2M z))
        (Eventually.of_forall hφlim))
  refine fun x hxD ↦ (harmonicAt_congr_nhds (Filter.mem_of_superset (hD.mem_nhds hxD)
    fun y hyD ↦ ?_)).mpr ((hq_harm.sub (harmonicOnNhd_const M')) x hxD)
  have hq_int := Integrable.of_bound (μ := brownianHarmonicMeasure d D y)
    hqm.aestronglyMeasurable (2 * M')
    (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hq0 z)]; exact hq2M z)
  change brownianHarmonicOp d D f y = brownianHarmonicOp d D q y - M'
  rw [← brownianHarmonicOp_const_of_isBounded hd hD hbdd M' y,
    ← brownianHarmonicOp_sub hq_int (integrable_const M')]
  exact brownianHarmonicOp_congr_frontier hD hyD fun z hz ↦ by simp [q, Set.indicator_of_mem hz]

private lemma ennreal_brownianHarmonicOp_of_lintegral_lt_top {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsPreconnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hF : Measurable F)
    (hF₀ : ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x₀) < ⊤) :
    (∀ x ∈ D, ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x) < ⊤) ∧
    (∀ x ∈ D, Integrable (fun z ↦ (F z).toReal) (brownianHarmonicMeasure d D x)) ∧
    HarmonicOnNhd (brownianHarmonicOp d D (fun z ↦ (F z).toReal)) D ∧
    ∀ x ∈ D, ENNReal.ofReal (brownianHarmonicOp d D (fun z ↦ (F z).toReal) x) =
      ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x) := by
  let fn (n : ℕ) : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ :=
    (SimpleFunc.eapprox F n).map ENNReal.toReal
  have hfn_0 (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ fn n z := ENNReal.toReal_nonneg
  have hfn_int (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fn n) (brownianHarmonicMeasure d D x) :=
    Integrable.of_bound (fn n).measurable.aestronglyMeasurable (∑ r ∈ (fn n).range, |r|)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) ((fn n).mem_range_self z))
  have hofReal (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal (fn n z) = SimpleFunc.eapprox F n z :=
    ENNReal.ofReal_toReal (SimpleFunc.eapprox_lt_top F n z).ne
  have hu_harm (n : ℕ) : HarmonicOnNhd (brownianHarmonicOp d D (fn n)) D :=
    (harmonicOnNhd_brownianHarmonicOp_simpleFunc hd hD hbdd hreg).2 (fn n)
  have hu_mono : Monotone (fun n ↦ brownianHarmonicOp d D (fn n)) := fun m n hmn x ↦
    integral_mono (hfn_int m x) (hfn_int n x) fun z ↦
      ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top F n z).ne
        (SimpleFunc.monotone_eapprox F hmn z)
  have hu_enn (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal (brownianHarmonicOp d D (fn n) x) =
        ∫⁻ z, SimpleFunc.eapprox F n z ∂(brownianHarmonicMeasure d D x) := by
    rw [brownianHarmonicOp_apply]
    simpa only [hofReal] using
      ofReal_integral_eq_lintegral_ofReal (hfn_int n x) (Eventually.of_forall (hfn_0 n))
  have hbdd₀ : BddAbove (range fun n ↦ brownianHarmonicOp d D (fn n) x₀) := by
    refine ⟨(∫⁻ z, F z ∂(brownianHarmonicMeasure d D x₀)).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle : ENNReal.ofReal (brownianHarmonicOp d D (fn n) x₀) ≤
        ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x₀) := by
      rw [hu_enn]; exact lintegral_mono fun z ↦
        (le_iSup (fun k ↦ (SimpleFunc.eapprox F k : _ → ℝ≥0∞) z) n).trans_eq
          (SimpleFunc.iSup_eapprox_apply hF z)
    have h0 : 0 ≤ brownianHarmonicOp d D (fn n) x₀ := integral_nonneg (hfn_0 n)
    have htr := ENNReal.toReal_mono hF₀.ne hle; rwa [ENNReal.toReal_ofReal h0] at htr
  have hlu := TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone hD hconn hu_harm
    (fun x _ _ _ hmn ↦ hu_mono hmn x) hx₀ hbdd₀
  have hsup_harm := TauCeti.harmonicOnNhd_iSup_of_monotone hD hconn hu_harm
    (fun x _ _ _ hmn ↦ hu_mono hmn x) hx₀ hbdd₀
  have hmain (x : EuclideanSpace ℝ (Fin d)) (hxD : x ∈ D) :
      ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x) =
        ENNReal.ofReal (⨆ n, brownianHarmonicOp d D (fn n) x) ∧
      Integrable (fun z ↦ (F z).toReal) (brownianHarmonicMeasure d D x) ∧
      brownianHarmonicOp d D (fun z ↦ (F z).toReal) x = ⨆ n, brownianHarmonicOp d D (fn n) x := by
    have htend_x := hlu.tendsto_at hxD
    have hlint_eq : ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x) =
        ENNReal.ofReal (⨆ n, brownianHarmonicOp d D (fn n) x) := by
      calc ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x)
          = ∫⁻ z, (⨆ n, SimpleFunc.eapprox F n z) ∂(brownianHarmonicMeasure d D x) := by
            simp_rw [SimpleFunc.iSup_eapprox_apply hF]
        _ = ⨆ n, ∫⁻ z, SimpleFunc.eapprox F n z ∂(brownianHarmonicMeasure d D x) :=
            lintegral_iSup (fun n ↦ (SimpleFunc.eapprox F n).measurable)
              (fun _ _ hmn z ↦ SimpleFunc.monotone_eapprox F hmn z)
        _ = ⨆ n, ENNReal.ofReal (brownianHarmonicOp d D (fn n) x) := by simp_rw [← hu_enn]
        _ = ENNReal.ofReal (⨆ n, brownianHarmonicOp d D (fn n) x) :=
            tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦
              ENNReal.ofReal_le_ofReal (hu_mono hmn x))
              ((ENNReal.continuous_ofReal.tendsto _).comp htend_x)
    have hlt_top : ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x) < ⊤ :=
      hlint_eq ▸ ENNReal.ofReal_lt_top
    have hae_ofReal : (fun z ↦ ENNReal.ofReal (F z).toReal) =ᵐ[brownianHarmonicMeasure d D x] F :=
      (ae_lt_top hF hlt_top.ne).mono fun z hz ↦ ENNReal.ofReal_toReal hz.ne
    have hint_Fx : Integrable (fun z ↦ (F z).toReal) (brownianHarmonicMeasure d D x) :=
      ⟨hF.ennreal_toReal.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).mpr
          (by rwa [lintegral_congr_ae hae_ofReal])⟩
    have hofReal_op : ENNReal.ofReal (brownianHarmonicOp d D (fun z ↦ (F z).toReal) x) =
        ENNReal.ofReal (⨆ n, brownianHarmonicOp d D (fn n) x) := by
      rw [brownianHarmonicOp_apply, ofReal_integral_eq_lintegral_ofReal hint_Fx
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), lintegral_congr_ae hae_ofReal,
        hlint_eq]
    have hop_nn : 0 ≤ brownianHarmonicOp d D (fun z ↦ (F z).toReal) x :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have hsup_nn : 0 ≤ ⨆ n, brownianHarmonicOp d D (fn n) x :=
      (integral_nonneg (hfn_0 0)).trans (le_ciSup htend_x.bddAbove_range 0)
    have htr := congrArg ENNReal.toReal hofReal_op
    rw [ENNReal.toReal_ofReal hop_nn, ENNReal.toReal_ofReal hsup_nn] at htr
    exact ⟨hlint_eq, hint_Fx, htr⟩
  exact ⟨fun x hx ↦ (hmain x hx).1 ▸ ENNReal.ofReal_lt_top, fun x hx ↦ (hmain x hx).2.1,
    fun x hxD ↦ (harmonicAt_congr_nhds
      (Filter.mem_of_superset (hD.mem_nhds hxD) fun y hyD ↦ (hmain y hyD).2.2)).mpr
      (hsup_harm x hxD),
    fun x hx ↦ by rw [(hmain x hx).2.2, (hmain x hx).1]⟩

/-- **Harnack propagation of $\omega_D^x$-integrability** on preconnected bounded regular open sets
$D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem integrable_brownianHarmonicMeasure_of_isPreconnected {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsPreconnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Integrable f (brownianHarmonicMeasure d D x) := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ‖f z‖
  have hF₀ : ∫⁻ z, F z ∂(brownianHarmonicMeasure d D x₀) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)).mp hf₀.norm.2
  have hint_norm := (ennreal_brownianHarmonicOp_of_lintegral_lt_top hd hD hbdd hconn hreg hx₀
    hf.norm.ennreal_ofReal hF₀).2.1 x hx
  rw [show (fun z ↦ (F z).toReal) = fun z ↦ ‖f z‖ by
    ext z; exact ENNReal.toReal_ofReal (norm_nonneg _)] at hint_norm
  exact hint_norm.mono' hf.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)

/-- Connected-domain specialization of `integrable_brownianHarmonicMeasure_of_isPreconnected`. -/
theorem integrable_brownianHarmonicMeasure_of_isConnected {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsConnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Integrable f (brownianHarmonicMeasure d D x) :=
  integrable_brownianHarmonicMeasure_of_isPreconnected hd hD hbdd hconn.isPreconnected hreg hf hx₀
    hf₀ hx

/-- **Harmonicity of $H_D f$ for $\omega_D^{x_0}$-integrable Borel boundary data** on preconnected
bounded regular open sets $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem harmonicOnNhd_brownianHarmonicOp_of_integrable {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsPreconnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀)) :
    HarmonicOnNhd (brownianHarmonicOp d D f) D := by
  have hharm_nn {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
      (hg_int0 : Integrable g (brownianHarmonicMeasure d D x₀)) :
      HarmonicOnNhd (brownianHarmonicOp d D g) D := by
    have hlt := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)).mp hg_int0.2
    have hh := (ennreal_brownianHarmonicOp_of_lintegral_lt_top hd hD hbdd hconn hreg hx₀
      hgm.ennreal_ofReal hlt).2.2.1
    rwa [show (fun z ↦ (ENNReal.ofReal (g z)).toReal) = g by
      ext z; exact ENNReal.toReal_ofReal (hg0 z)] at hh
  have hfp0 := integrable_posPart hf hf₀
  have hfm0 := integrable_posPart hf.neg hf₀.neg
  have hsub := (hharm_nn (hf.max measurable_const) (fun _ ↦ le_max_right _ _) hfp0).sub
    (hharm_nn (hf.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hfm0)
  refine fun x hxD ↦ (harmonicAt_congr_nhds (Filter.mem_of_superset (hD.mem_nhds hxD)
    fun y hyD ↦ ?_)).mpr (hsub x hxD)
  change _ = brownianHarmonicOp d D (fun z ↦ max (f z) 0) y -
    brownianHarmonicOp d D (fun z ↦ max ((-f) z) 0) y
  rw [← brownianHarmonicOp_sub
    (integrable_brownianHarmonicMeasure_of_isPreconnected hd hD hbdd hconn hreg
      (hf.max measurable_const) hx₀ hfp0 hyD)
    (integrable_brownianHarmonicMeasure_of_isPreconnected hd hD hbdd hconn hreg
      (hf.neg.max measurable_const) hx₀ hfm0 hyD)]
  exact brownianHarmonicOp_congr_frontier hD hyD fun z _ ↦ (posPart_sub_negPart f z).symm

private def HasBorelHarmonicControl (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
    Measurable g ∧ (∀ z, 0 ≤ g z) ∧ (∀ x ∈ D, Integrable g (brownianHarmonicMeasure d D x)) ∧
    HarmonicOnNhd (brownianHarmonicOp d D g) D ∧ (∀ x ∈ D, 0 ≤ brownianHarmonicOp d D g x) ∧
    Filter.TendstoControlled D (brownianHarmonicOp d D f) (brownianHarmonicOp d D g)
      (fun y ↦ (f y : EReal))

private lemma hasBorelHarmonicControl_of_continuousOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D)) :
    HasBorelHarmonicControl d D f :=
  ⟨0, measurable_const, fun _ ↦ le_rfl, fun _ _ ↦ integrable_zero _ _ _,
    by simp [brownianHarmonicOp_def, harmonicOnNhd_const], fun _ _ ↦ by simp,
    Filter.tendstoControlled_of_tendsto_nhdsWithin (fun _ _ ↦ by simp) fun _ hy ↦
      tendsto_brownianHarmonicOp_nhdsWithin_of_continuousOn hd hD hbdd hreg hf hy⟩

private lemma hasBorelHarmonicControl_linear_combination {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (α : ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁_int : ∀ x ∈ D, Integrable f₁ (brownianHarmonicMeasure d D x))
    (hf₂_int : ∀ x ∈ D, Integrable f₂ (brownianHarmonicMeasure d D x))
    (hc₁ : HasBorelHarmonicControl d D f₁) (hc₂ : HasBorelHarmonicControl d D f₂) :
    HasBorelHarmonicControl d D (fun z ↦ f₁ z + α * f₂ z) := by
  obtain ⟨g₁, hg₁m, hg₁0, hg₁i, hg₁h, hg₁nn, hg₁c⟩ := hc₁
  obtain ⟨g₂, hg₂m, hg₂0, hg₂i, hg₂h, hg₂nn, hg₂c⟩ := hc₂
  refine ⟨g₁ + g₂, hg₁m.add hg₂m, fun z ↦ add_nonneg (hg₁0 z) (hg₂0 z),
    fun x hx ↦ (hg₁i x hx).add (hg₂i x hx),
    fun x hx ↦ (harmonicAt_congr_nhds (Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦
      brownianHarmonicOp_add (hg₁i y hy) (hg₂i y hy))).mpr ((hg₁h.add hg₂h) x hx),
    fun x hx ↦ by
      rw [brownianHarmonicOp_add (hg₁i x hx) (hg₂i x hx)]
      exact add_nonneg (hg₁nn x hx) (hg₂nn x hx),
    (hg₁c.linear_combination hD α hg₂c).congr (fun x hx ↦ ?_)
      (fun x hx ↦ (brownianHarmonicOp_add (hg₁i x hx) (hg₂i x hx)).symm) fun _ _ ↦ rfl⟩
  change _ = brownianHarmonicOp d D (f₁ + fun z ↦ α * f₂ z) x
  rw [brownianHarmonicOp_add (hf₁_int x hx) ((hf₂_int x hx).const_mul α),
    brownianHarmonicOp_const_mul]

private def strictSubseq (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | j + 1 => max (strictSubseq N j + 1) (N (j + 1))

private lemma strictSubseq_strictMono (N : ℕ → ℕ) : StrictMono (strictSubseq N) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_succ_le (le_max_left _ _)

private lemma strictSubseq_ge (N : ℕ → ℕ) (j : ℕ) : N j ≤ strictSubseq N j := by
  cases j with | zero => exact le_rfl | succ j => exact le_max_right _ _

private lemma hasBorelHarmonicControl_of_monotone {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsPreconnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφm : ∀ n, Measurable (φ n)) (hψm : Measurable ψ)
    (hφ0 : ∀ n z, 0 ≤ φ n z) (hmono : ∀ z, Monotone (fun n ↦ φ n z))
    (hlim : ∀ z, Tendsto (fun n ↦ φ n z) atTop (𝓝 (ψ z)))
    (hψ_int0 : Integrable ψ (brownianHarmonicMeasure d D x₀))
    (hctrl : ∀ n, HasBorelHarmonicControl d D (φ n)) : HasBorelHarmonicControl d D ψ := by
  have hφ_le_ψ (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : φ n z ≤ ψ z :=
    ge_of_tendsto (hlim z) ((eventually_ge_atTop n).mono fun _ hm ↦ hmono z hm)
  have hψ_int (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      Integrable ψ (brownianHarmonicMeasure d D x) :=
    integrable_brownianHarmonicMeasure_of_isPreconnected hd hD hbdd hconn hreg hψm hx₀ hψ_int0 hx
  have hφ_int (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      Integrable (φ n) (brownianHarmonicMeasure d D x) :=
    (hψ_int x hx).mono' (hφm n).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hφ0 n z)]; exact hφ_le_ψ n z)
  have hH_lim (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      Tendsto (fun n ↦ brownianHarmonicOp d D (φ n) x) atTop (𝓝 (brownianHarmonicOp d D ψ x)) :=
    tendsto_integral_of_dominated_convergence ψ (fun n ↦ (hφm n).aestronglyMeasurable)
      (hψ_int x hx)
      (fun n ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hφ0 n z)]; exact hφ_le_ψ n z) (Eventually.of_forall hlim)
  choose gn hgn_m hgn_0 hgn_int hgn_harm hgn_nn hgn_ctrl using hctrl
  choose N hN using fun j : ℕ ↦
    Metric.tendsto_atTop.mp (hH_lim x₀ hx₀) ((1 / 2 : ℝ) ^ j) (by positivity)
  let ns := strictSubseq N
  have hns_strict : StrictMono ns := strictSubseq_strictMono N
  have hdiff_x₀ (j : ℕ) :
      brownianHarmonicOp d D ψ x₀ - brownianHarmonicOp d D (φ (ns j)) x₀ ≤ (1 / 2 : ℝ) ^ j := by
    have h := hN j (ns j) (strictSubseq_ge N j); rw [Real.dist_eq, abs_sub_comm] at h
    exact (le_abs_self _).trans h.le
  let cwt (j : ℕ) : ℝ := (2 : ℝ) ^ (j + 1) * (1 + brownianHarmonicOp d D (gn (ns j)) x₀)
  have hcwt_pos (j : ℕ) : 0 < cwt j := by have := hgn_nn (ns j) x₀ hx₀; positivity
  let term₀ (j : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ENNReal.ofReal (gn (ns j) z / cwt j)
  let term₁ (j : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ENNReal.ofReal (ψ z - φ (ns j) z)
  have ht₀_m (j : ℕ) : Measurable (term₀ j) := ((hgn_m (ns j)).div_const (cwt j)).ennreal_ofReal
  have ht₁_m (j : ℕ) : Measurable (term₁ j) := (hψm.sub (hφm (ns j))).ennreal_ofReal
  let G₀ (z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ∑' j : ℕ, term₀ j z
  let G₁ (z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ∑' j : ℕ, term₁ j z
  have hG₀_m : Measurable G₀ := Measurable.tsum ht₀_m
  have hG₁_m : Measurable G₁ := Measurable.tsum ht₁_m
  have hG₀_lt : ∫⁻ z, G₀ z ∂(brownianHarmonicMeasure d D x₀) < ⊤ := by
    dsimp only [G₀]; rw [lintegral_tsum fun j ↦ (ht₀_m j).aemeasurable]
    have hle_j (j : ℕ) : ∫⁻ z, term₀ j z ∂(brownianHarmonicMeasure d D x₀) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
      dsimp only [term₀]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hgn_int (ns j) x₀ hx₀).div_const (cwt j))
        (Eventually.of_forall fun z ↦ div_nonneg (hgn_0 (ns j) z) (hcwt_pos j).le), integral_div]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : 0 < 1 + brownianHarmonicOp d D (gn (ns j)) x₀ := by
        linarith [hgn_nn (ns j) x₀ hx₀]
      calc (∫ z, gn (ns j) z ∂brownianHarmonicMeasure d D x₀) / cwt j
          ≤ (1 + brownianHarmonicOp d D (gn (ns j)) x₀) /
              ((2 : ℝ) ^ (j + 1) * (1 + brownianHarmonicOp d D (gn (ns j)) x₀)) :=
            div_le_div_of_nonneg_right (by rw [← brownianHarmonicOp_apply]; linarith)
              (hcwt_pos j).le
        _ = 1 / (2 : ℝ) ^ (j + 1) := by have := hden.ne'; field_simp
        _ = (1 / 2 : ℝ) ^ (j + 1) := by rw [one_div_pow]
    exact lt_of_le_of_lt (tsum_le_tsum hle_j)
      (((summable_geometric_two).mul_left (1 / 2 : ℝ)).congr fun j ↦ by
        rw [pow_succ']).tsum_ofReal_lt_top
  have hsub_int (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      Integrable (fun z ↦ ψ z - φ (ns j) z) (brownianHarmonicMeasure d D x) :=
    (hψ_int x hx).sub (hφ_int (ns j) x hx)
  have hG₁_lt : ∫⁻ z, G₁ z ∂(brownianHarmonicMeasure d D x₀) < ⊤ := by
    dsimp only [G₁]; rw [lintegral_tsum fun j ↦ (ht₁_m j).aemeasurable]
    have hle_j (j : ℕ) :
        ∫⁻ z, term₁ j z ∂(brownianHarmonicMeasure d D x₀) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      dsimp only [term₁]
      rw [← ofReal_integral_eq_lintegral_ofReal (hsub_int j x₀ hx₀)
        (Eventually.of_forall fun z ↦ sub_nonneg.mpr (hφ_le_ψ (ns j) z)),
        integral_sub (hψ_int x₀ hx₀) (hφ_int (ns j) x₀ hx₀)]
      exact ENNReal.ofReal_le_ofReal (hdiff_x₀ j)
    exact lt_of_le_of_lt (tsum_le_tsum hle_j) summable_geometric_two.tsum_ofReal_lt_top
  obtain ⟨-, hg₀_int, hk₀_harm, hk₀_eq⟩ :=
    ennreal_brownianHarmonicOp_of_lintegral_lt_top hd hD hbdd hconn hreg hx₀ hG₀_m hG₀_lt
  obtain ⟨-, hg₁_int, hl_harm, hl_eq⟩ :=
    ennreal_brownianHarmonicOp_of_lintegral_lt_top hd hD hbdd hconn hreg hx₀ hG₁_m hG₁_lt
  let g₀ (z : EuclideanSpace ℝ (Fin d)) : ℝ := (G₀ z).toReal
  let g₁ (z : EuclideanSpace ℝ (Fin d)) : ℝ := (G₁ z).toReal
  let k₀ : EuclideanSpace ℝ (Fin d) → ℝ := brownianHarmonicOp d D g₀
  let l : EuclideanSpace ℝ (Fin d) → ℝ := brownianHarmonicOp d D g₁
  have hk₀_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ k₀ x :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hl_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ l x :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hctrl_k₀ (j : ℕ) : Filter.TendstoControlled D (brownianHarmonicOp d D (φ (ns j))) k₀
      (fun y ↦ (φ (ns j) y : EReal)) := by
    refine (hgn_ctrl (ns j)).mono_control hD (fun x _ ↦ hk₀_nn x) (hcwt_pos j).le le_rfl
      fun x hx ↦ ?_
    rw [add_zero]
    have hterm_le : ENNReal.ofReal (brownianHarmonicOp d D (gn (ns j)) x / cwt j) ≤
        ENNReal.ofReal (k₀ x) := by
      rw [hk₀_eq x hx]; dsimp only [G₀]; rw [lintegral_tsum fun i ↦ (ht₀_m i).aemeasurable]
      have hj_eq : ENNReal.ofReal (brownianHarmonicOp d D (gn (ns j)) x / cwt j) =
          ∫⁻ z, term₀ j z ∂(brownianHarmonicMeasure d D x) := by
        dsimp only [term₀, brownianHarmonicOp_apply]
        rw [← integral_div, ofReal_integral_eq_lintegral_ofReal
          ((hgn_int (ns j) x hx).div_const (cwt j))
          (Eventually.of_forall fun z ↦ div_nonneg (hgn_0 (ns j) z) (hcwt_pos j).le)]
      rw [hj_eq]; exact (CompleteLattice.summable (f := fun i ↦
        ∫⁻ z, term₀ i z ∂(brownianHarmonicMeasure d D x))).le_tsum j fun _ _ ↦ by positivity
    exact (div_le_iff₀ (hcwt_pos j)).mp ((ENNReal.ofReal_le_ofReal_iff (hk₀_nn x)).mp hterm_le)
      |>.trans_eq (mul_comm _ _)
  have hsum_x (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      Summable (fun j ↦ brownianHarmonicOp d D ψ x - brownianHarmonicOp d D (φ (ns j)) x) ∧
      (∑' j, (brownianHarmonicOp d D ψ x - brownianHarmonicOp d D (φ (ns j)) x)) ≤ l x := by
    let a (j : ℕ) : ℝ := brownianHarmonicOp d D ψ x - brownianHarmonicOp d D (φ (ns j)) x
    have ha_nn (j : ℕ) : 0 ≤ a j :=
      sub_nonneg.mpr (integral_mono (hφ_int (ns j) x hx) (hψ_int x hx) fun z ↦ hφ_le_ψ (ns j) z)
    have htsum_enn : (∑' j, ENNReal.ofReal (a j)) = ENNReal.ofReal (l x) := by
      rw [hl_eq x hx]; dsimp only [G₁]; rw [lintegral_tsum fun j ↦ (ht₁_m j).aemeasurable]
      refine tsum_congr fun j ↦ ?_
      dsimp only [term₁, a, brownianHarmonicOp_apply]
      rw [← integral_sub (hψ_int x hx) (hφ_int (ns j) x hx),
        ofReal_integral_eq_lintegral_ofReal (hsub_int j x hx)
          (Eventually.of_forall fun z ↦ sub_nonneg.mpr (hφ_le_ψ (ns j) z))]
    have hne_top : (∑' j, ENNReal.ofReal (a j)) ≠ ⊤ := htsum_enn ▸ ENNReal.ofReal_ne_top
    have hsumm : Summable a := by
      simpa [ENNReal.toReal_ofReal (ha_nn _)] using ENNReal.summable_toReal hne_top
    have h1 := ENNReal.tsum_toReal_eq (f := fun j ↦ ENNReal.ofReal (a j))
      (fun _ ↦ ENNReal.ofReal_ne_top)
    simp only [htsum_enn, ENNReal.toReal_ofReal (hl_nn x), ENNReal.toReal_ofReal (ha_nn _)] at h1
    exact ⟨hsumm, h1.symm.le⟩
  have htc_sum : Filter.TendstoControlled D (brownianHarmonicOp d D ψ) (k₀ + l)
      (fun y ↦ (ψ y : EReal)) :=
    Filter.tendstoControlled_of_monotone_series hD
      (hseq := fun j ↦ brownianHarmonicOp d D (φ (ns j))) (φseq := fun j ↦ φ (ns j))
      (fun x hx _ _ hij ↦ integral_mono (hφ_int _ x hx) (hφ_int _ x hx)
        fun z ↦ hmono z (hns_strict.monotone hij))
      (fun x hx ↦ (hH_lim x hx).comp hns_strict.tendsto_atTop)
      (fun y _ _ _ hij ↦ hmono y (hns_strict.monotone hij))
      (fun y _ ↦ ((EReal.continuous_coe_iff.mpr continuous_id).tendsto (ψ y)).comp
        ((hlim y).comp hns_strict.tendsto_atTop))
      hctrl_k₀ (fun x hx ↦ (hsum_x x hx).1) (fun x hx ↦ (hsum_x x hx).2)
  refine ⟨g₀ + g₁, hG₀_m.ennreal_toReal.add hG₁_m.ennreal_toReal,
    fun _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    fun x hx ↦ (hg₀_int x hx).add (hg₁_int x hx),
    fun x hx ↦ (harmonicAt_congr_nhds (Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦
      brownianHarmonicOp_add (hg₀_int y hy) (hg₁_int y hy))).mpr ((hk₀_harm.add hl_harm) x hx),
    fun x hx ↦ by
      rw [brownianHarmonicOp_add (hg₀_int x hx) (hg₁_int x hx)]
      exact add_nonneg (hk₀_nn x) (hl_nn x),
    htc_sum.congr (fun _ _ ↦ rfl)
      (fun x hx ↦ (brownianHarmonicOp_add (hg₀_int x hx) (hg₁_int x hx)).symm) fun _ _ ↦ rfl⟩

/-- **Controlled resolutivity of $H_D f$ for nonnegative $\omega_D^{x_0}$-integrable Borel data**
on preconnected bounded regular open sets $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp_of_nonneg {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsPreconnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf0 : ∀ z ∈ frontier D, 0 ≤ f z)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀)) :
    (∀ x ∈ D, Integrable f (brownianHarmonicMeasure d D x)) ∧
    HarmonicOnNhd (brownianHarmonicOp d D f) D ∧
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ x ∈ D, Integrable g (brownianHarmonicMeasure d D x)) ∧
      HarmonicOnNhd (brownianHarmonicOp d D g) D ∧ (∀ x ∈ D, 0 ≤ brownianHarmonicOp d D g x) ∧
      Filter.TendstoControlled D (brownianHarmonicOp d D f) (brownianHarmonicOp d D g)
        (fun y ↦ (f y : EReal)) := by
  have hsf_ctrl := (borel_simpleFunc_induction (P := HasBorelHarmonicControl d D)
    (fun g hgc ↦ hasBorelHarmonicControl_of_continuousOn hd hD hbdd hreg hgc.continuousOn)
    (fun α f₁ f₂ B hf₁m hf₂m hf₁b hf₂b hc₁ hc₂ ↦ hasBorelHarmonicControl_linear_combination hD α
        (fun _ _ ↦ Integrable.of_bound hf₁m.aestronglyMeasurable B
          (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf₁b z))
        (fun _ _ ↦ Integrable.of_bound hf₂m.aestronglyMeasurable B
          (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf₂b z)) hc₁ hc₂)
    (fun φ ψ hφm hψm hφ0 hφ1 hmono hlim hctrl ↦
      hasBorelHarmonicControl_of_monotone hd hD hbdd hconn hreg hx₀ hφm hψm hφ0 hmono hlim
        (Integrable.of_bound hψm.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
          have h0 := (hφ0 0 z).trans (ge_of_tendsto (hlim z)
            ((eventually_ge_atTop 0).mono fun _ hm ↦ hmono z hm))
          rw [Real.norm_of_nonneg h0]; exact le_of_tendsto' (hlim z) fun n ↦ hφ1 n z)) hctrl)).2
  let f' : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator fun z ↦ max (f z) 0
  have hf'm : Measurable f' := (hf.max measurable_const).indicator isClosed_frontier.measurableSet
  have hf'0 (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ f' z :=
    Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) z
  have hf'_eq : EqOn f' f (frontier D) := fun z hz ↦ by
    simp [f', Set.indicator_of_mem hz, max_eq_left (hf0 z hz)]
  obtain ⟨hφ0, -, hφmono, hφlim⟩ := eapproxReal_spec hf'm hf'0
  obtain ⟨g, hgm, hg0, hgi, hgh, hgnn, hgc⟩ :=
    hasBorelHarmonicControl_of_monotone hd hD hbdd hconn hreg hx₀
      (fun n ↦ (eapproxReal f' n).measurable) hf'm hφ0 hφmono hφlim
      (hf₀.congr ((ae_mem_frontier_brownianHarmonicMeasure hD hx₀).mono fun _ hz ↦
        (hf'_eq hz).symm))
      fun n ↦ hsf_ctrl (eapproxReal f' n)
  exact ⟨fun x hx ↦ integrable_brownianHarmonicMeasure_of_isPreconnected hd hD hbdd hconn hreg hf
      hx₀ hf₀ hx,
    harmonicOnNhd_brownianHarmonicOp_of_integrable hd hD hbdd hconn hreg hf hx₀ hf₀,
    g, hgm, hg0, hgi, hgh, hgnn,
    hgc.congr (fun _ hx ↦ brownianHarmonicOp_congr_frontier hD hx hf'_eq) (fun _ _ ↦ rfl)
      fun _ hy ↦ by simp [hf'_eq hy]⟩

/-- **Controlled resolutivity of $H_D f$ for signed $\omega_D^{x_0}$-integrable Borel data** on
connected bounded regular open sets $D \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsConnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀)) :
    (∀ x ∈ D, Integrable f (brownianHarmonicMeasure d D x)) ∧
    HarmonicOnNhd (brownianHarmonicOp d D f) D ∧
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ x ∈ D, Integrable g (brownianHarmonicMeasure d D x)) ∧
      HarmonicOnNhd (brownianHarmonicOp d D g) D ∧ (∀ x ∈ D, 0 ≤ brownianHarmonicOp d D g x) ∧
      Filter.TendstoControlled D (brownianHarmonicOp d D f) (brownianHarmonicOp d D g)
        (fun y ↦ (f y : EReal)) := by
  obtain ⟨hfp_int, -, gp, hgpm, hgp0, hgpi, hgph, hgpnn, hgpc⟩ :=
    exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp_of_nonneg hd hD hbdd
      hconn.isPreconnected hreg (hf.max measurable_const) (fun _ _ ↦ le_max_right _ _) hx₀
      (integrable_posPart hf hf₀)
  obtain ⟨hfm_int, -, gm, hgmm, hgm0, hgmi, hgmh, hgmnn, hgmc⟩ :=
    exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp_of_nonneg hd hD hbdd
      hconn.isPreconnected hreg (hf.neg.max measurable_const) (fun _ _ ↦ le_max_right _ _) hx₀
      (integrable_posPart hf.neg hf₀.neg)
  have hf_eq : f = fun z ↦ max (f z) 0 + (-1 : ℝ) * max ((-f) z) 0 := by
    ext z; dsimp only [Pi.neg_apply]; linarith [posPart_sub_negPart f z]
  have hctrl : HasBorelHarmonicControl d D f := by
    rw [hf_eq]
    exact hasBorelHarmonicControl_linear_combination hD (-1) hfp_int hfm_int
      ⟨gp, hgpm, hgp0, hgpi, hgph, hgpnn, hgpc⟩ ⟨gm, hgmm, hgm0, hgmi, hgmh, hgmnn, hgmc⟩
  exact ⟨fun x hx ↦ integrable_brownianHarmonicMeasure_of_isConnected hd hD hbdd hconn hreg hf hx₀
    hf₀ hx,
    harmonicOnNhd_brownianHarmonicOp_of_integrable hd hD hbdd hconn.isPreconnected hreg hf hx₀ hf₀,
    hctrl⟩

/-- Every $\omega_D^{x_0}$-integrable Borel boundary function on a connected bounded regular open
set $D \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfies `InnerProductSpace.IsResolutiveControlled`. -/
theorem isResolutiveControlled_of_integrable_brownianHarmonicMeasure {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsConnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀)) :
    InnerProductSpace.IsResolutiveControlled D (fun y ↦ (f y : EReal)) := by
  obtain ⟨-, hf_harm, g, -, -, -, hg_harm, _, htc⟩ :=
    exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp hd hD hbdd hconn hreg hf hx₀ hf₀
  exact InnerProductSpace.isResolutiveControlled_iff.mpr
    ⟨brownianHarmonicOp d D f, brownianHarmonicOp d D g, hf_harm,
      hg_harm.isSuperharmonicOn hD, htc⟩

/-- **Uniqueness of harmonic Dirichlet solutions under superharmonic-controlled convergence**: on a
connected bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 1$), if $f$ is Borel
measurable and $\omega_D^{x_0}$-integrable for some $x_0 \in D$, $h$ is harmonic on $D$, $k$ is
superharmonic on $D$, and $h \xrightarrow{k} f$, then $h = H_D f$ on $D$. -/
theorem eqOn_brownianHarmonicOp_of_tendstoControlled {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hconn : IsConnected D) (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {f h k : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ D)
    (hf₀ : Integrable f (brownianHarmonicMeasure d D x₀))
    (hh : HarmonicOnNhd h D) (hk : IsSuperharmonicOn k D)
    (htc : Filter.TendstoControlled D h k (fun y ↦ (f y : EReal))) :
    EqOn h (brownianHarmonicOp d D f) D := by
  have := nontrivial_euclideanSpace_of_one_le hd
  obtain ⟨-, hf_harm, g, -, -, -, hg_harm, _, htc_f⟩ :=
    exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp hd hD hbdd hconn hreg hf hx₀ hf₀
  exact hh.eqOn_of_tendstoControlled hD hbdd hf_harm hk (hg_harm.isSuperharmonicOn hD) htc htc_f


end ProbabilityTheory

end
