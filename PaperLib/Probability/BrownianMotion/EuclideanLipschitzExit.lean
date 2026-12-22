module

public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Probability.BrownianMotion.Vector.Basic

import PaperLib.Probability.BrownianMotion.EuclideanStayBall
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-!
# Exterior-Cone Exit Bounds and Kakutani Harmonic Representation on Lipschitz Domains

This module builds on `PaperLib.Probability.BrownianMotion.EuclideanExit` and
`PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit` to establish uniform near-boundary
exit estimates and Kakutani's harmonic representation on bounded Lipschitz domains in
`EuclideanSpace ℝ (Fin d)`:

1. **Uniform exterior closed balls for bounded Lipschitz domains**:
   for a bounded Lipschitz domain `U ⊆ EuclideanSpace ℝ (Fin d)` modelled on `E`
   (`U.IsLipschitzDomain E`), constructs uniform constants `r₀ > 0` and `θ ∈ (0, 1)` such that at
   every boundary point `b ∈ frontier U` and every scale `0 < r ≤ r₀` there exists a closed ball
   `Metric.closedBall y (θ * r) ⊆ Metric.ball b r \ U`.
2. **Scale-invariant single-scale exit probability lower bound**:
   for any `d ≥ 1` (`[NeZero d]`) and `θ ∈ (0, 1)`, produces universal constants `R > 1` and
   `p₀ ∈ (0, 1)` such that any standard `d`-dimensional Brownian motion `W` started inside
   `Metric.ball b r` hits an exterior closed ball
   `Metric.closedBall y (θ * r) ⊆ Metric.ball b r \ U` (and hence exits `U`) before exiting
   `Metric.ball b (R * r)` with probability at least `p₀`.
3. **Uniform near-boundary exit bound (Mörters–Peres Lemma 3.11)**:
   iterating the single-scale bound across concentric balls `Metric.ball b (R ^ k * δ)` via the
   multidimensional strong Markov property proves that for every bounded Lipschitz domain
   `U ⊆ EuclideanSpace ℝ (Fin d)` and `ε > 0`, there exists `δ > 0` such that whenever `x ∈ U`
   satisfies `Metric.infDist x (frontier U) < δ`, the Brownian motion started at `x` exits `U`
   before travelling distance `ε` from `x` with probability at least `1 - ε`.
4. **Kakutani harmonic representation on bounded Lipschitz domains**:
   combining interior exhaustion, harmonic optional stopping
   (`IsBrownianVector.integral_stopped_eq_of_harmonicOnNhd_closure`), strong Markov restarting, and
   the uniform near-boundary exit bound yields
   `∫ ω, h (euclideanDisplacedProcess z W ((firstExitTime ... U ω).untopD 0) ω) ∂P = h z` for every
   `h` continuous on `closure U` and harmonic on `U`.
5. **Domain-authentic `[Nontrivial]` witnesses**:
   instantiates the full exit-time, slab-symmetry, ball harmonic measure, Lipschitz exterior-ball,
   and near-boundary exit theory on the planar glued Wiener space `piGluedWienerMeasure (Fin 2)`
   and unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, together with the sharp
   infinite-exit boundary witness on `Set.univ`.

## Main declarations

* `ProbabilityTheory.exists_uniform_exterior_ball_of_isLipschitzDomain`:
  uniform exterior closed ball inside `Metric.ball b r \ U` for bounded Lipschitz domains.
* `TauCeti.Probability.IsBrownianVector.exists_one_scale_exit_probReal_ge`:
  scale-invariant single-scale Brownian exit probability lower bound.
* `TauCeti.Probability.IsBrownianVector.exists_infDist_frontier_probReal_exit_dist_ge_le`:
  uniform near-boundary exit bound (Mörters–Peres Lemma 3.11) for bounded Lipschitz domains.
* `TauCeti.Probability.IsBrownianVector.integral_stopped_firstExitTime_of_harmonicOnNhd_isLipschitz`
  — Kakutani harmonic expectation identity on bounded Lipschitz domains.
* `ProbabilityTheory.exists_nontrivial_euclideanExit_witness`,
  `ProbabilityTheory.firstExitTime_univ_piGluedWienerProcess`:
  `[Nontrivial]` planar glued Wiener witnesses.

## References

* Ahmed Bou-Rabee, Ewain Gwynne, *Random walk on sphere packings and Delaunay triangulations in
  arbitrary dimension*, arXiv:2405.11673 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Uniform Exterior Closed Balls for Bounded Lipschitz Domains -/

/-- **Uniform exterior closed ball for bounded Lipschitz domains**: if
`U ⊆ EuclideanSpace ℝ (Fin d)` is a bounded Lipschitz domain modelled on `E`, then there exist
`r₀ > 0` and `θ ∈ (0, 1)` such that for every `b ∈ frontier U` and every `0 < r ≤ r₀`, there exists
`y : EuclideanSpace ℝ (Fin d)` satisfying `Metric.closedBall y (θ * r) ⊆ Metric.ball b r \ U`. -/
theorem exists_uniform_exterior_ball_of_isLipschitzDomain {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : U.IsLipschitzDomain E) (hUb : IsBounded U) :
    ∃ r₀ > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ b ∈ frontier U, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ y : EuclideanSpace ℝ (Fin d), Metric.closedBall y (θ * r) ⊆ Metric.ball b r \ U := by
  obtain ⟨K, m, e, γ, h, ρ, hchart, hcover⟩ := hU.exists_finite_cover_of_isBounded hUb
  have hcomp : IsCompact (frontier U) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hUb.closure.subset frontier_subset_closure)
  obtain ⟨r₀, hr₀_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp
    (fun i ↦ (isOpen_normalCylinder (E := E) (h i) (ρ i)).preimage (e i).continuous) hcover
  refine ⟨r₀, hr₀_pos, 1 / (5 * ((K : ℝ) + 1)), ?_, ?_⟩
  · constructor
    · positivity
    · have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
      rw [div_lt_one (by positivity)]
      linarith
  · intro b hb r hr_pos hr_le
    obtain ⟨i, hi_sub⟩ := hleb b hb
    have hb_in : e i b ∈ normalCylinder (h i) (ρ i) :=
      hi_sub (mem_ball_self hr₀_pos)
    have hbfst : (e i b).fst = γ i (e i b).snd :=
      (hchart i).fst_apply_eq_of_mem_frontier hb hb_in
    set p : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((e i b).fst - r / 2, (e i b).snd)
    refine ⟨(e i).symm p, ?_⟩
    intro z hz
    have hθ_lt : 1 / (5 * ((K : ℝ) + 1)) < 1 / 4 := by
      have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hdist_ey : dist (e i z) p ≤ (1 / (5 * ((K : ℝ) + 1))) * r := by
      rw [mem_closedBall] at hz
      calc dist (e i z) p = dist (e i z) (e i ((e i).symm p)) := by simp
        _ = dist z ((e i).symm p) := (e i).isometry.dist_eq z ((e i).symm p)
        _ ≤ (1 / (5 * ((K : ℝ) + 1))) * r := hz
    have hdist_pb : dist p (e i b) = r / 2 := by
      rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2]
      have hfst_p : (p - e i b).fst = -(r / 2) := by
        change ((e i b).fst - r / 2) - (e i b).fst = -(r / 2); ring
      have hsnd_p : (p - e i b).snd = 0 := sub_self _
      rw [hfst_p, hsnd_p, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs,
        abs_neg, abs_of_pos (half_pos hr_pos)]
      exact Real.sqrt_sq (half_pos hr_pos).le
    have hdist_zb : dist z b < r := by
      calc dist z b = dist (e i z) (e i b) := ((e i).isometry.dist_eq z b).symm
        _ ≤ dist (e i z) p + dist p (e i b) := dist_triangle _ _ _
        _ ≤ (1 / (5 * ((K : ℝ) + 1))) * r + r / 2 := by linarith
        _ < (1 / 4) * r + r / 2 := by nlinarith
        _ < r := by linarith
    refine ⟨hdist_zb, ?_⟩
    have hz_in : e i z ∈ normalCylinder (h i) (ρ i) :=
      hi_sub (mem_ball.mpr (hdist_zb.trans_le hr_le))
    rw [(hchart i).mem_iff hz_in]
    have hnorm_ey : ‖e i z - p‖ ≤ (1 / (5 * ((K : ℝ) + 1))) * r := by
      rwa [← dist_eq_norm]
    have hfst_diff : |(e i z).fst - p.fst| ≤ (1 / (5 * ((K : ℝ) + 1))) * r := by
      have h1 : ‖(e i z - p).fst‖ ≤ ‖e i z - p‖ := WithLp.norm_fst_le (x := e i z - p)
      simpa [Real.norm_eq_abs] using h1.trans hnorm_ey
    have hsnd_diff : dist (e i z).snd (e i b).snd ≤ (1 / (5 * ((K : ℝ) + 1))) * r := by
      have h1 : ‖(e i z - p).snd‖ ≤ ‖e i z - p‖ := WithLp.norm_snd_le (x := e i z - p)
      simpa [p, dist_eq_norm] using h1.trans hnorm_ey
    have hγ_diff : |γ i (e i z).snd - γ i (e i b).snd| ≤
        (K : ℝ) * ((1 / (5 * ((K : ℝ) + 1))) * r) := by
      have hlip := (hchart i).lipschitzWith.dist_le_mul (e i z).snd (e i b).snd
      rw [Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hsnd_diff K.coe_nonneg)
    have hfst_upper : (e i z).fst ≤ (e i b).fst - r / 2 + (1 / (5 * ((K : ℝ) + 1))) * r := by
      have hp_fst : p.fst = (e i b).fst - r / 2 := rfl
      linarith [(abs_le.mp hfst_diff).2]
    have hγ_lower : (e i b).fst - (K : ℝ) * ((1 / (5 * ((K : ℝ) + 1))) * r) ≤ γ i (e i z).snd := by
      rw [hbfst]
      linarith [(abs_le.mp hγ_diff).1]
    have hcomb : ((K : ℝ) + 1) * (1 / (5 * ((K : ℝ) + 1))) = 1 / 5 := by
      have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hK1]
    have hstrict : (e i z).fst < γ i (e i z).snd := by
      have hgap : ((K : ℝ) + 1) * ((1 / (5 * ((K : ℝ) + 1))) * r) = r / 5 := by
        calc ((K : ℝ) + 1) * ((1 / (5 * ((K : ℝ) + 1))) * r)
            = (((K : ℝ) + 1) * (1 / (5 * ((K : ℝ) + 1)))) * r := by ring
          _ = (1 / 5) * r := by rw [hcomb]
          _ = r / 5 := by ring
      linarith
    exact not_lt.mpr hstrict.le

end ProbabilityTheory

namespace TauCeti.Probability

/-! ### 2. Scale-Invariant Single-Scale Exit Probability Lower Bound -/

private lemma gaussianReal_Icc_ge_density_mul_width (μ : ℝ) {a b : ℝ} (hab : a ≤ b)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc a b, |x - μ| ≤ M) :
    (b - a) * gaussianPDFReal 0 1 M ≤ (gaussianReal μ 1).real (Set.Icc a b) := by
  have hpdf_le : ∀ x ∈ Set.Icc a b, gaussianPDFReal 0 1 M ≤ gaussianPDFReal μ 1 x := by
    intro x hx
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    have hpref : (0 : ℝ) ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpref
    have h1 : |x - μ| ≤ M := hM x hx
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
    have hsq : (x - μ) ^ 2 ≤ M ^ 2 := by
      have hsq_abs : |x - μ| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs] using hsq_abs
    norm_num
    linarith
  rw [measureReal_def, gaussianReal_apply_eq_integral μ one_ne_zero (Set.Icc a b)]
  have hint_pos : 0 ≤ ∫ x in Set.Icc a b, gaussianPDFReal μ 1 x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg μ 1 x
  rw [ENNReal.toReal_ofReal hint_pos]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ gaussianPDFReal 0 1 M) (Set.Icc a b) volume := by
    refine integrableOn_const ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne
  have hpdf_int : IntegrableOn (gaussianPDFReal μ 1) (Set.Icc a b) volume :=
    (integrable_gaussianPDFReal μ 1).integrableOn
  calc (b - a) * gaussianPDFReal 0 1 M
      = ∫ _ in Set.Icc a b, gaussianPDFReal 0 1 M := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
    _ ≤ ∫ x in Set.Icc a b, gaussianPDFReal μ 1 x :=
          setIntegral_mono_on hconst_int hpdf_int measurableSet_Icc hpdf_le

/-- **Scale-invariant single-scale exit probability lower bound**: for `d ≥ 1` (`[NeZero d]`) and
`θ ∈ (0, 1)`, there exist universal constants `R > 1` and `p₀ ∈ (0, 1)` (independent of the domain,
center, scale, and probability space) such that whenever `IsBrownianVector W P`, `r > 0`,
`x ∈ Metric.ball b r`, and `Metric.closedBall y (θ * r) ⊆ Metric.ball b r \ U`, the Brownian motion
started at `x` exits `U` before exiting `Metric.ball b (R * r)` with probability at least `p₀`. -/
theorem IsBrownianVector.exists_one_scale_exit_probReal_ge (d : ℕ) [NeZero d]
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ R > (1 : ℝ), ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ}, IsBrownianVector W P →
        ∀ {U : Set (EuclideanSpace ℝ (Fin d))} {b x y : EuclideanSpace ℝ (Fin d)} {r : ℝ},
          0 < r → x ∈ Metric.ball b r →
          Metric.closedBall y (θ * r) ⊆ Metric.ball b r \ U →
          p₀ ≤ P.real {ω |
            firstExitTime (euclideanDisplacedProcess x W) U ω <
              firstExitTime (euclideanDisplacedProcess x W) (Metric.ball b (R * r)) ω} := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set δ : ℝ := θ / (2 * Real.sqrt d)
  have hδ_pos : 0 < δ := div_pos hθ.1 (mul_pos two_pos (Real.sqrt_pos.mpr hd_pos))
  set c₀ : ℝ := (2 * δ * gaussianPDFReal 0 1 (2 + δ)) ^ d
  have hbase_pos : 0 < 2 * δ * gaussianPDFReal 0 1 (2 + δ) :=
    mul_pos (mul_pos two_pos hδ_pos) (gaussianPDFReal_pos 0 1 (2 + δ) one_ne_zero)
  have hc₀_pos : 0 < c₀ := pow_pos hbase_pos d
  have hc₀_le_one : c₀ ≤ 1 := by
    have h1 : 2 * δ * gaussianPDFReal 0 1 (2 + δ) ≤ (gaussianReal 0 1).real (Set.Icc (-δ) δ) := by
      have h := gaussianReal_Icc_ge_density_mul_width 0 (a := -δ) (b := δ) (by linarith)
        (M := 2 + δ) fun u hu ↦ by
          rw [sub_zero, abs_le]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      linarith
    have h2 : (gaussianReal 0 1).real (Set.Icc (-δ) δ) ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    exact pow_le_one₀ hbase_pos.le (h1.trans h2)
  have hexp_tend : Tendsto (fun M : ℝ ↦ 4 * (d : ℝ) * Real.exp (-(M - 1) ^ 2 / (2 * (d : ℝ))))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun M : ℝ ↦ -(M - 1) ^ 2 / (2 * (d : ℝ))) atTop atBot := by
      have hsq : Tendsto (fun M : ℝ ↦ (M - 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hneg : Tendsto (fun M : ℝ ↦ -(M - 1) ^ 2) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsq
      exact hneg.atBot_div_const (by positivity)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (4 * (d : ℝ))
  obtain ⟨M, hM_ge, hM_bound⟩ :
      ∃ M : ℝ, 3 ≤ M ∧ 4 * (d : ℝ) * Real.exp (-(M - 1) ^ 2 / (2 * (d : ℝ))) ≤ c₀ / 2 := by
    have hev := (hexp_tend.eventually (eventually_le_nhds (half_pos hc₀_pos))).and
      (eventually_ge_atTop (3 : ℝ))
    obtain ⟨M, h1, h2⟩ := hev.exists
    exact ⟨M, h2, h1⟩
  refine ⟨M + 1, by linarith, c₀ / 2, ⟨half_pos hc₀_pos, by linarith⟩, ?_⟩
  intro Ω _ P W hW U b x y r hr_pos hx hy_sub
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  let W_sc : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ r⁻¹ * W i (⟨r ^ 2, sq_nonneg r⟩ * t) ω
  have hW_sc : IsBrownianVector W_sc P := by
    let c : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
    have hc : c ≠ 0 := by
      intro h
      have h' : r ^ 2 = 0 := congrArg NNReal.toReal h
      nlinarith
    have hsqrt : √(c : ℝ) = r := Real.sqrt_sq hr_pos.le
    have hsc := hW.smul hc
    rw [hsqrt] at hsc
    exact hsc
  have hxy_dist : ‖y - x‖ < 2 * r := by
    have hy_in : y ∈ Metric.ball b r :=
      (hy_sub (mem_closedBall_self (mul_nonneg hθ.1.le hr_pos.le))).1
    calc ‖y - x‖ = dist y x := (dist_eq_norm y x).symm
      _ ≤ dist y b + dist b x := dist_triangle y b x
      _ < r + r := add_lt_add (mem_ball.mp hy_in) (by rw [dist_comm]; exact mem_ball.mp hx)
      _ = 2 * r := by ring
  let target : Fin d → Set ℝ := fun i ↦
    Set.Icc (r⁻¹ * (y i - x i) - δ) (r⁻¹ * (y i - x i) + δ)
  let E₁ : Set Ω := ⋂ i : Fin d, (fun ω ↦ W_sc i 1 ω) ⁻¹' target i
  let E₂ : Set Ω := {ω | ∃ s : ℝ≥0, s ≤ 1 ∧ (M - 1) < ‖euclideanDisplacedProcess 0 W_sc s ω‖}
  have hE₁_ge : c₀ ≤ P.real E₁ := by
    have hind : iIndepFun (fun i ω ↦ W_sc i 1 ω) P :=
      hW_sc.toIsPreBrownianVector.iIndepFun.comp (fun _ f ↦ f 1) fun _ ↦ measurable_pi_apply 1
    have hprod := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := target) (fun i _ ↦ measurableSet_Icc)
    have hE₁_eq :
        E₁ = ⋂ i ∈ (Finset.univ : Finset (Fin d)), (fun ω ↦ W_sc i 1 ω) ⁻¹' target i := by
      simp [E₁]
    rw [measureReal_def, hE₁_eq, hprod, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin d,
        2 * δ * gaussianPDFReal 0 1 (2 + δ) ≤
          (P ((fun ω ↦ W_sc i 1 ω) ⁻¹' target i)).toReal := by
      intro i
      have hlaw : HasLaw (W_sc i 1) (gaussianReal 0 1) P :=
        (hW_sc.toIsPreBrownianVector.isPreBrownianReal i).hasLaw_eval 1
      have hmeas_eq : (P ((fun ω ↦ W_sc i 1 ω) ⁻¹' target i)).toReal =
          (gaussianReal 0 1).real (target i) := by
        change P.real {ω | W_sc i 1 ω ∈ target i} = (gaussianReal 0 1).real (target i)
        simpa using hlaw.measureReal_eq (p := fun u ↦ u ∈ target i) measurableSet_Icc
      rw [hmeas_eq]
      have hcoord_abs : |r⁻¹ * (y i - x i)| ≤ 2 := by
        have h1 : |y i - x i| ≤ ‖y - x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
        rw [abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_le_iff₀ hr_pos, mul_comm r 2]
        exact h1.trans hxy_dist.le
      have h := gaussianReal_Icc_ge_density_mul_width 0
        (a := r⁻¹ * (y i - x i) - δ) (b := r⁻¹ * (y i - x i) + δ) (by linarith)
        (M := 2 + δ) fun u hu ↦ by
          rw [sub_zero, abs_le]
          have hca := abs_le.mp hcoord_abs
          exact ⟨by linarith [hu.1, hca.1], by linarith [hu.2, hca.2]⟩
      linarith
    calc c₀ = ∏ _i : Fin d, (2 * δ * gaussianPDFReal 0 1 (2 + δ)) := by simp [c₀]
      _ ≤ ∏ i : Fin d, (P ((fun ω ↦ W_sc i 1 ω) ⁻¹' target i)).toReal :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) (fun i _ ↦ hterm i)
  have hE₂_le : P.real E₂ ≤ c₀ / 2 := by
    have hbound := hW_sc.probReal_exit_ball_le_four_mul_card_mul_exp (ρ := M - 1) (by linarith)
      (h := 1) one_pos
    have hbound' : P.real E₂ ≤ 4 * (d : ℝ) * Real.exp (-(M - 1) ^ 2 / (2 * (d : ℝ))) := by
      simpa [E₂, Fintype.card_fin] using hbound
    exact hbound'.trans hM_bound
  let C : Set Ω := {ω | ∀ i : Fin d, Continuous (W i · ω)}
  have hC_ae : ∀ᵐ ω ∂P, ω ∈ C := ae_all_iff.mpr hW.ae_continuous
  have hE₁C_eq : P.real (E₁ ∩ C) = P.real E₁ := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact measure_congr (by filter_upwards [hC_ae] with ω hω; simp [hω])
  have hsub : (E₁ ∩ C) \ E₂ ⊆ {ω |
      firstExitTime (euclideanDisplacedProcess x W) U ω <
        firstExitTime (euclideanDisplacedProcess x W) (Metric.ball b ((M + 1) * r)) ω} := by
    intro ω ⟨⟨hω₁, hωC⟩, hω₂⟩
    have hcont : Continuous (euclideanDisplacedProcess x W · ω) :=
      continuous_euclideanDisplacedProcess x hωC
    have hW_sc_stay : ∀ s : ℝ≥0, s ≤ 1 → ‖euclideanDisplacedProcess 0 W_sc s ω‖ ≤ M - 1 := by
      intro s hs
      by_contra hlt
      exact hω₂ ⟨s, hs, not_le.mp hlt⟩
    set t₁ : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
    have hhit_y : euclideanDisplacedProcess x W t₁ ω ∈ Metric.closedBall y (θ * r) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖euclideanDisplacedProcess x W t₁ ω - y‖ ^ 2 ≤ (θ * r) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm_le : ∀ i : Fin d,
            ‖(euclideanDisplacedProcess x W t₁ ω - y) i‖ ^ 2 ≤ (r * δ) ^ 2 := by
          intro i
          have hi : W_sc i 1 ω ∈ target i := (mem_iInter.mp hω₁) i
          have hW_eq : W i t₁ ω = r * W_sc i 1 ω := by
            change W i t₁ ω = r * (r⁻¹ * W i (t₁ * 1) ω)
            rw [mul_one, mul_inv_cancel_left₀ hr_pos.ne']
          have hdiff : |(x i + W i t₁ ω) - y i| ≤ r * δ := by
            have h1 : |W_sc i 1 ω - r⁻¹ * (y i - x i)| ≤ δ := by
              rw [abs_le]; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
            have h2 : (x i + W i t₁ ω) - y i = r * (W_sc i 1 ω - r⁻¹ * (y i - x i)) := by
              rw [hW_eq]; field_simp [hr_pos.ne']; ring
            rw [h2, abs_mul, abs_of_pos hr_pos]
            exact mul_le_mul_of_nonneg_left h1 hr_pos.le
          simpa [Real.norm_eq_abs, euclideanDisplacedProcess_apply] using
            pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        calc ∑ i : Fin d, ‖(euclideanDisplacedProcess x W t₁ ω - y) i‖ ^ 2
            ≤ ∑ _i : Fin d, (r * δ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (d : ℝ) * (r * δ) ^ 2 := by simp
          _ = (θ * r / 2) ^ 2 := by
              dsimp only [δ]
              rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
              field_simp [hd_pos.ne']
          _ ≤ (θ * r) ^ 2 := by
              have hθr : 0 < θ * r := mul_pos hθ.1 hr_pos
              nlinarith
      have hθr : 0 ≤ θ * r := mul_nonneg hθ.1.le hr_pos.le
      nlinarith [norm_nonneg (euclideanDisplacedProcess x W t₁ ω - y)]
    have hnotU : euclideanDisplacedProcess x W t₁ ω ∉ U := (hy_sub hhit_y).2
    have hτU_le : firstExitTime (euclideanDisplacedProcess x W) U ω ≤ (t₁ : WithTop ℝ≥0) :=
      firstExitTime_le_of_notMem hnotU
    have hτB_gt : (t₁ : WithTop ℝ≥0) <
        firstExitTime (euclideanDisplacedProcess x W) (Metric.ball b ((M + 1) * r)) ω := by
      rw [← not_le, firstExitTime_le_iff_of_isOpen isOpen_ball hcont]
      rintro ⟨u, hu, hu_out⟩
      set s : ℝ≥0 := ⟨(u : ℝ) / r ^ 2, div_nonneg u.coe_nonneg (sq_nonneg r)⟩
      have hs_le : s ≤ 1 := by
        change (u : ℝ) / r ^ 2 ≤ (1 : ℝ)
        rw [div_le_one (sq_pos_of_pos hr_pos)]
        exact hu
      have hts : ⟨r ^ 2, sq_nonneg r⟩ * s = u := by
        ext
        change r ^ 2 * ((u : ℝ) / r ^ 2) = (u : ℝ)
        exact mul_div_cancel₀ _ (sq_pos_of_pos hr_pos).ne'
      have hnorm_W : ‖euclideanDisplacedProcess 0 W u ω‖ =
          r * ‖euclideanDisplacedProcess 0 W_sc s ω‖ := by
        have hvec : euclideanDisplacedProcess 0 W u ω =
            r • euclideanDisplacedProcess 0 W_sc s ω := by
          ext i
          simp [W_sc, hts, mul_inv_cancel_left₀ hr_pos.ne']
        rw [hvec, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have hle_M : ‖euclideanDisplacedProcess 0 W u ω‖ ≤ (M - 1) * r := by
        rw [hnorm_W]
        have := hW_sc_stay s hs_le
        nlinarith
      have hdiff_x : dist (euclideanDisplacedProcess x W u ω) x =
          ‖euclideanDisplacedProcess 0 W u ω‖ := by
        rw [dist_eq_norm]
        congr 1
        ext i
        simp
      have hlt_B : dist (euclideanDisplacedProcess x W u ω) b < (M + 1) * r := by
        calc dist (euclideanDisplacedProcess x W u ω) b
            ≤ dist (euclideanDisplacedProcess x W u ω) x + dist x b := dist_triangle _ _ _
          _ = ‖euclideanDisplacedProcess 0 W u ω‖ + dist x b := by rw [hdiff_x]
          _ < (M - 1) * r + r := add_lt_add_of_le_of_lt hle_M (mem_ball.mp hx)
          _ < (M + 1) * r := by linarith
      exact hu_out (mem_ball.mpr hlt_B)
    exact hτU_le.trans_lt hτB_gt
  have hle_union : P.real (E₁ ∩ C) ≤ P.real ((E₁ ∩ C) \ E₂) + P.real E₂ := by
    calc P.real (E₁ ∩ C) ≤ P.real (((E₁ ∩ C) \ E₂) ∪ E₂) :=
          measureReal_mono fun ω hω ↦ by
            by_cases h : ω ∈ E₂
            · exact Or.inr h
            · exact Or.inl ⟨hω, h⟩
      _ ≤ P.real ((E₁ ∩ C) \ E₂) + P.real E₂ := measureReal_union_le _ _
  have hdiff_ge : c₀ / 2 ≤ P.real ((E₁ ∩ C) \ E₂) := by linarith [hE₁C_eq]
  exact hdiff_ge.trans (measureReal_mono hsub)

/-! ### 3. Multi-Scale Near-Boundary Exit Bound (Mörters–Peres Lemma 3.11) -/

section MultiScaleExit

/-- Canonical first-exit time of a displaced continuous path `(z, w) ↦ (t ↦ z + w t)` from `V`. -/
private def pairExitTime {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : WithTop ℝ≥0 :=
  firstExitTime (fun t (_ : Unit) ↦ p.1 + p.2 t) V ()

/-- Canonical first-exit time `pairExitTime V` is Borel measurable for open `V`. -/
private lemma measurable_pairExitTime {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) :
    Measurable (pairExitTime V) := by
  refine measurable_of_Iic fun x ↦ ?_
  cases x with
  | top =>
    have huniv : pairExitTime V ⁻¹' Set.Iic (⊤ : WithTop ℝ≥0) = Set.univ := by ext p; simp
    rw [huniv]
    exact MeasurableSet.univ
  | coe t =>
    have hset : {p : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
        pairExitTime V p ≤ (t : WithTop ℝ≥0)} =
        Prod.snd '' ({q : Set.Icc (0 : ℝ≥0) t ×
          (EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) |
          q.2.1 + q.2.2 q.1.val ∉ V}) := by
      ext p
      simp only [mem_ofPred_eq, mem_image, Prod.exists, Subtype.exists, mem_Icc, zero_le, true_and]
      have hcont_p : Continuous (fun s : ℝ≥0 ↦ p.1 + p.2 s) := continuous_const.add p.2.continuous
      rw [pairExitTime, firstExitTime_le_iff_of_isOpen hV hcont_p]
      constructor
      · rintro ⟨u, hu, hu_out⟩
        exact ⟨u, hu, p.1, p.2, hu_out, rfl⟩
      · rintro ⟨u, hu, z, w, h_out, hp_eq⟩
        subst hp_eq
        exact ⟨u, hu, h_out⟩
    rw [show pairExitTime V ⁻¹' Set.Iic (t : WithTop ℝ≥0) =
        {p | pairExitTime V p ≤ (t : WithTop ℝ≥0)} from rfl, hset]
    have : CompactSpace (Set.Icc (0 : ℝ≥0) t) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hcont_eval : Continuous (fun q : Set.Icc (0 : ℝ≥0) t ×
        (EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ q.2.1 + q.2.2 q.1.val) := by
      refine (continuous_fst.comp continuous_snd).add ?_
      exact continuous_eval.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst))
    have hclosed : IsClosed ({q : Set.Icc (0 : ℝ≥0) t ×
        (EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) |
        q.2.1 + q.2.2 q.1.val ∉ V}) := hV.isClosed_compl.preimage hcont_eval
    exact (isClosedMap_snd_of_compactSpace _ hclosed).measurableSet

/-- Path-space exit-time shift identity: if a path `X` stays in `U` strictly before `t₀`, then
`firstExitTime X U = t₀ + firstExitTime (s ↦ X (t₀ + s)) U`. -/
private lemma firstExitTime_eq_add_shift {E : Type*}
    {X : ℝ≥0 → E} {U : Set E} {t₀ : ℝ≥0}
    (hstay : ∀ u : ℝ≥0, u < t₀ → X u ∈ U) :
    firstExitTime (fun t (_ : Unit) ↦ X t) U () =
      (t₀ : WithTop ℝ≥0) + firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () := by
  apply le_antisymm
  · cases h : firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () with
    | top =>
      rw [WithTop.add_top]
      exact le_top
    | coe s₀ =>
      have hge : ∀ ε : ℝ≥0, 0 < ε →
          firstExitTime (fun t (_ : Unit) ↦ X t) U () ≤ ((t₀ + (s₀ + ε) : ℝ≥0) : WithTop ℝ≥0) := by
        intro ε hε
        have hlt : firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () <
            ((s₀ + ε : ℝ≥0) : WithTop ℝ≥0) := by
          rw [h, WithTop.coe_lt_coe]
          exact lt_add_of_pos_right s₀ hε
        have hex : ∃ u : ℝ≥0, u < s₀ + ε ∧ X (t₀ + u) ∉ U := by
          by_contra hall
          push Not at hall
          have hge_s : ((s₀ + ε : ℝ≥0) : WithTop ℝ≥0) ≤
              firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () := by
            rw [firstExitTime_apply]
            refine le_sInf ?_
            rintro _ ⟨u, rfl, hu_out⟩
            by_contra hu_lt
            exact hu_out (hall u (WithTop.coe_lt_coe.mp (not_le.mp hu_lt)))
          exact not_le_of_gt hlt hge_s
        obtain ⟨u, hu_lt, hu_out⟩ := hex
        have h1 : firstExitTime (fun t (_ : Unit) ↦ X t) U () ≤ ((t₀ + u : ℝ≥0) : WithTop ℝ≥0) :=
          firstExitTime_le_of_notMem (r := t₀ + u) (X := fun t (_ : Unit) ↦ X t) hu_out
        exact h1.trans (WithTop.coe_le_coe.mpr (add_le_add_right hu_lt.le t₀))
      by_contra hnot
      have hgt : ((t₀ + s₀ : ℝ≥0) : WithTop ℝ≥0) <
          firstExitTime (fun t (_ : Unit) ↦ X t) U () := not_le.mp hnot
      cases hX : firstExitTime (fun t (_ : Unit) ↦ X t) U () with
      | top =>
        have := hge 1 one_pos
        rw [hX] at this
        exact WithTop.not_top_le_coe _ this
      | coe r =>
        rw [hX, WithTop.coe_lt_coe] at hgt
        have hpos : (0 : ℝ≥0) < (r - (t₀ + s₀)) / 2 :=
          div_pos (tsub_pos_of_lt hgt) two_pos
        have hle := hge _ hpos
        rw [hX, WithTop.coe_le_coe] at hle
        have hlt_r : t₀ + (s₀ + (r - (t₀ + s₀)) / 2) < r := by
          have hr : (t₀ + s₀ : ℝ) < (r : ℝ) := by exact_mod_cast hgt
          have hsub : ((r - (t₀ + s₀) : ℝ≥0) : ℝ) = (r : ℝ) - ((t₀ : ℝ) + (s₀ : ℝ)) := by
            rw [NNReal.coe_sub hgt.le, NNReal.coe_add]
          change (t₀ : ℝ) + ((s₀ : ℝ) + ((r - (t₀ + s₀) : ℝ≥0) : ℝ) / 2) < (r : ℝ)
          rw [hsub]; linarith
        exact not_lt_of_ge hle hlt_r
  · cases hX : firstExitTime (fun t (_ : Unit) ↦ X t) U () with
    | top => exact le_top
    | coe r =>
      have hr_ge : t₀ ≤ r := by
        by_contra hlt
        have hlt' : r < t₀ := not_le.mp hlt
        have hinf : firstExitTime (fun t (_ : Unit) ↦ X t) U () < (t₀ : WithTop ℝ≥0) := by
          rw [hX]; exact WithTop.coe_lt_coe.mpr hlt'
        have hex : ∃ u : ℝ≥0, u < t₀ ∧ X u ∉ U := by
          by_contra hall
          push Not at hall
          have hge_t₀ : (t₀ : WithTop ℝ≥0) ≤ firstExitTime (fun t (_ : Unit) ↦ X t) U () := by
            rw [firstExitTime_apply]
            refine le_sInf ?_
            rintro _ ⟨u, rfl, hu_out⟩
            by_contra hu_lt
            exact hu_out (hall u (WithTop.coe_lt_coe.mp (not_le.mp hu_lt)))
          exact not_le_of_gt hinf hge_t₀
        obtain ⟨u, hu_lt, hu_out⟩ := hex
        exact hu_out (hstay u hu_lt)
      have hshift_le : firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () ≤
          ((r - t₀ : ℝ≥0) : WithTop ℝ≥0) := by
        by_contra hnot
        have hgt : ((r - t₀ : ℝ≥0) : WithTop ℝ≥0) <
            firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () := not_le.mp hnot
        cases hS : firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U () with
        | top =>
          have hall : ∀ u : ℝ≥0, X u ∈ U := by
            intro u
            by_cases hu : u < t₀
            · exact hstay u hu
            · have hge_u : t₀ ≤ u := not_lt.mp hu
              have hmem := mem_of_lt_firstExitTime (X := fun s (_ : Unit) ↦ X (t₀ + s)) (U := U)
                (ω := ()) (s := u - t₀) (by rw [hS]; exact WithTop.coe_lt_top _)
              simpa [add_tsub_cancel_of_le hge_u] using hmem
          have htop : firstExitTime (fun t (_ : Unit) ↦ X t) U () = ⊤ := by
            rw [firstExitTime_apply]
            have hemp : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, t = (u : WithTop ℝ≥0) ∧ X u ∉ U} = ∅ := by
              ext a; simp [hall]
            rw [hemp, sInf_empty]
          rw [hX] at htop
          exact WithTop.coe_ne_top htop
        | coe s =>
          rw [hS, WithTop.coe_lt_coe] at hgt
          have hr_lt : r < t₀ + s := by
            have := add_lt_add_right hgt t₀
            rwa [add_tsub_cancel_of_le hr_ge] at this
          have hge_ts : ((t₀ + s : ℝ≥0) : WithTop ℝ≥0) ≤
              firstExitTime (fun t (_ : Unit) ↦ X t) U () := by
            rw [firstExitTime_apply]
            refine le_sInf ?_
            rintro _ ⟨u, rfl, hu_out⟩
            by_contra hu_lt
            have hu_lt' : u < t₀ + s := WithTop.coe_lt_coe.mp (not_le.mp hu_lt)
            by_cases h1 : u < t₀
            · exact hu_out (hstay u h1)
            · have hge_u : t₀ ≤ u := not_lt.mp h1
              have hsub_lt : u - t₀ < s := by
                have : t₀ + (u - t₀) < t₀ + s := by rwa [add_tsub_cancel_of_le hge_u]
                exact lt_of_add_lt_add_left this
              have hmem := mem_of_lt_firstExitTime (X := fun s (_ : Unit) ↦ X (t₀ + s)) (U := U)
                (ω := ()) (s := u - t₀) (by rw [hS]; exact WithTop.coe_lt_coe.mpr hsub_lt)
              exact hu_out (by simpa [add_tsub_cancel_of_le hge_u] using hmem)
          rw [hX, WithTop.coe_le_coe] at hge_ts
          exact not_lt_of_ge hge_ts hr_lt
      calc (t₀ : WithTop ℝ≥0) + firstExitTime (fun s (_ : Unit) ↦ X (t₀ + s)) U ()
          ≤ (t₀ : WithTop ℝ≥0) + ((r - t₀ : ℝ≥0) : WithTop ℝ≥0) := add_le_add_right hshift_le _
        _ = ((t₀ + (r - t₀) : ℝ≥0) : WithTop ℝ≥0) := rfl
        _ = (r : WithTop ℝ≥0) := by rw [add_tsub_cancel_of_le hr_ge]

/-- Measurability of the continuous-path map `ω ↦ ⟨t ↦ euclideanDisplacedProcess 0 W t ω, ...⟩`
into `C(ℝ≥0, EuclideanSpace ℝ (Fin d))`. -/
private lemma measurable_pathContinuousMap {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hmeas : ∀ i t, Measurable (W i t))
    (hcont : ∀ i ω, Continuous (W i · ω)) :
    Measurable (fun ω ↦
      (⟨fun t ↦ euclideanDisplacedProcess 0 W t ω,
        continuous_euclideanDisplacedProcess 0 fun i ↦ hcont i ω⟩ :
        C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact measurable_euclideanDisplacedProcess 0 hmeas t

/-- Any bounded nonempty subset of `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) has nonempty frontier. -/
private lemma frontier_nonempty_of_isBounded_nonempty {d : ℕ} [NeZero d]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hUb : IsBounded U) (hne : U.Nonempty) :
    (frontier U).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
  rcases hemp with hU_emp | hU_univ
  · obtain ⟨x, hx⟩ := hne
    exact absurd hx (by simp [hU_emp])
  · have hnotb : ¬IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro hb
      obtain ⟨C, hC⟩ := hb.subset_closedBall 0
      have hi₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      let v : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i : Fin d ↦ if i = hi₀ then |C| + 1 else 0)
      have hv_norm : ‖v‖ = |C| + 1 := by
        rw [EuclideanSpace.norm_eq]
        simp only [v, Real.norm_eq_abs, apply_ite abs, abs_zero,
          apply_ite (· ^ 2), zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          sq_abs]
        exact Real.sqrt_sq (by positivity)
      have hv_le : dist v 0 ≤ C := mem_closedBall.mp (hC (mem_univ v))
      rw [dist_zero_right, hv_norm] at hv_le
      linarith [le_abs_self C]
    exact hnotb (hU_univ ▸ hUb)

/-- Shifted-process independence lifted to `C(ℝ≥0, EuclideanSpace ℝ (Fin d))`. -/
private lemma indepFun_stopped_pathContinuousMap {d : ℕ} {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W' : Fin d → ℝ≥0 → Ω → ℝ} (hW'_filt : IsFilteredIndepPreBrownian ℱ W' P)
    (hW'_cont : ∀ i ω, Continuous (W' i · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {L : Ω → α} (hL : Measurable[hτ.measurableSpace] L) :
    IndepFun L
      (fun ω ↦ (⟨fun t ↦ euclideanDisplacedProcess 0 (fun i ↦ shiftedBrownian (W' i) τ) t ω,
        continuous_euclideanDisplacedProcess 0 fun i ↦ by
          dsimp only [shiftedBrownian]
          exact ((hW'_cont i ω).comp (continuous_id.add continuous_const)).sub
            continuous_const⟩ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) P := by
  have hind_base :=
    (hW'_filt.indep_shiftedBrownian_stoppedMeasurableSpace hW'_cont hτ hτ_fin).symm
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_base ?_) hL.comap_le
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  have hcomp_t :
      ((fun f : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ f t) ∘
        fun ω ↦ (⟨fun s ↦ euclideanDisplacedProcess 0 (fun i ↦ shiftedBrownian (W' i) τ) s ω,
          continuous_euclideanDisplacedProcess 0 fun i ↦ by
            simp_rw [shiftedBrownian_apply]
            exact ((hW'_cont i ω).comp (continuous_id.add continuous_const)).sub
              continuous_const⟩ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =
      (fun g : Fin d → ℝ≥0 → ℝ ↦ WithLp.toLp 2 (fun i ↦ g i t)) ∘
        (fun ω i s ↦ shiftedBrownian (W' i) τ s ω) := by
    ext ω i; simp
  rw [hcomp_t, ← MeasurableSpace.comap_comp]
  have h_eval_meas : Measurable (fun g : Fin d → ℝ≥0 → ℝ ↦
      (WithLp.toLp 2 (fun i ↦ g i t) : EuclideanSpace ℝ (Fin d))) :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))
  exact MeasurableSpace.comap_mono h_eval_meas.comap_le

/-- **Uniform near-boundary exit bound for bounded Lipschitz domains (Mörters–Peres Lemma 3.11)**:
if `U ⊆ EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) is a bounded Lipschitz domain modelled on `E` and
`ε > 0`, then there exists `δ > 0` (depending only on `U` and `ε`) such that for every standard
`d`-dimensional Brownian motion `IsBrownianVector W P` and every `x ∈ U` with
`Metric.infDist x (frontier U) < δ`,
`P.real {ω | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess x W) U ω ∧
  ε ≤ dist (euclideanDisplacedProcess x W t ω) x} ≤ ε`. -/
theorem IsBrownianVector.exists_infDist_frontier_probReal_exit_dist_ge_le {d : ℕ} [NeZero d]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : U.IsLipschitzDomain E) (hUb : IsBounded U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Fin d → ℝ≥0 → Ω → ℝ}, IsBrownianVector W P →
      ∀ x ∈ U, Metric.infDist x (frontier U) < δ →
        P.real {ω | ∃ t : ℝ≥0,
          (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess x W) U ω ∧
            ε ≤ dist (euclideanDisplacedProcess x W t ω) x} ≤ ε := by
  obtain ⟨r₀, hr₀_pos, θ, hθ, hext⟩ := exists_uniform_exterior_ball_of_isLipschitzDomain hU hUb
  obtain ⟨R, hR_gt, p₀, hp₀, hone_scale⟩ := IsBrownianVector.exists_one_scale_exit_probReal_ge d hθ
  have h1mp_nonneg : 0 ≤ 1 - p₀ := by linarith [hp₀.2]
  have h1mp_lt_one : 1 - p₀ < 1 := by linarith [hp₀.1]
  have htend_pow : Tendsto (fun n : ℕ ↦ (1 - p₀) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1mp_nonneg h1mp_lt_one
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - p₀) ^ N ≤ ε :=
    (htend_pow.eventually (eventually_le_nhds hε)).exists
  have hR_pos : 0 < R := by linarith
  set R₁ : ℝ := 2 * R
  have hR₁_gt : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁N_pos : 0 < R₁ ^ N := pow_pos hR₁_pos N
  set δ : ℝ := min (r₀ / (2 * R₁ ^ N)) (ε / (2 * R₁ ^ N))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos hr₀_pos (mul_pos two_pos hR₁N_pos)) (div_pos hε (mul_pos two_pos hR₁N_pos))
  refine ⟨δ, hδ_pos, ?_⟩
  intro Ω _ P W hW x hx hinf
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_bm, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess x W'
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess x fun i ↦ hW'_cont i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess x fun i ↦ hW'_filt.2.2.1 i
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hUb ⟨x, hx⟩
  have hfr_comp : IsCompact (frontier U) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hUb.closure.subset frontier_subset_closure)
  obtain ⟨b, hb_fr, hdist_xb_eq⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne x
  have hxb_lt : dist x b < δ := by linarith
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X U
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ firstExitTime X (Metric.ball b (R₁ ^ k * δ))
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hU.isOpen
  have hσ_st (k : ℕ) : IsStoppingTime ℱ (σ k) :=
    hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_ball
  have hσ_fin (k : ℕ) : ∀ᵐ ω ∂P, σ k ω ≠ ⊤ := by
    filter_upwards [hW'_bm.ae_firstExitTime_lt_top_of_isBounded x isBounded_ball] with ω hω
    exact hω.ne
  have hind : ∀ k : ℕ, k ≤ N → P.real {ω | σ k ω ≤ τ ω} ≤ (1 - p₀) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [pow_zero, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    | succ k ih =>
      intro hkN
      have hk_le_N : k ≤ N := Nat.le_of_succ_le hkN
      have hrk_pos : 0 < R₁ ^ k * δ := mul_pos (pow_pos hR₁_pos k) hδ_pos
      have h2rk_pos : 0 < 2 * (R₁ ^ k * δ) := mul_pos two_pos hrk_pos
      have h2rk_le_r₀ : 2 * (R₁ ^ k * δ) ≤ r₀ := by
        have hpow_le : R₁ ^ k ≤ R₁ ^ N := pow_le_pow_right₀ hR₁_gt.le hk_le_N
        have hδ_le : δ ≤ r₀ / (2 * R₁ ^ N) := min_le_left _ _
        calc 2 * (R₁ ^ k * δ) = (2 * R₁ ^ k) * δ := by ring
          _ ≤ (2 * R₁ ^ N) * (r₀ / (2 * R₁ ^ N)) :=
              mul_le_mul (by linarith) hδ_le hδ_pos.le (by positivity)
          _ = r₀ := mul_div_cancel₀ r₀ (by positivity)
      obtain ⟨y_k, hy_k⟩ := hext b hb_fr (2 * (R₁ ^ k * δ)) h2rk_pos h2rk_le_r₀
      let W_sh : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ shiftedBrownian (W' i) (σ k)
      have hW_sh_bm : IsBrownianVector W_sh P :=
        hW'_filt.isBrownianVector_shiftedBrownian (fun i ↦ Eventually.of_forall (hW'_cont i))
          (hσ_st k) (hσ_fin k)
      have hW_sh_cont : ∀ i ω, Continuous (W_sh i · ω) := fun i ω ↦ by
        dsimp only [W_sh]; simp_rw [shiftedBrownian_apply]
        exact ((hW'_cont i ω).comp (continuous_id.add continuous_const)).sub continuous_const
      have hW_sh_meas : ∀ i t, Measurable (W_sh i t) :=
        fun i t ↦ measurable_shiftedBrownian (hW'_meas i) (hW'_cont i) (hσ_st k) t
      let Z_k : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ((σ k ω).untopD 0) ω
      have hZ_k_meas : Measurable[(hσ_st k).measurableSpace] Z_k :=
        measurable_stopped_untopD hX_adp hX_cont (hσ_st k)
      have hA_k_meas : MeasurableSet[(hσ_st k).measurableSpace] {ω | σ k ω ≤ τ ω} :=
        (hσ_st k).measurableSet_le_stopping_time hτ_st
      let P_rv : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ω ↦
        ⟨fun t ↦ euclideanDisplacedProcess 0 W_sh t ω,
          continuous_euclideanDisplacedProcess 0 fun i ↦ hW_sh_cont i ω⟩
      have hP_rv_meas : Measurable P_rv := measurable_pathContinuousMap hW_sh_meas hW_sh_cont
      let I_rv : Ω → Bool := fun ω ↦ @decide (σ k ω ≤ τ ω) (Classical.dec _)
      have hI_rv_meas : Measurable[(hσ_st k).measurableSpace] I_rv := by
        intro s _
        classical
        have hpre : I_rv ⁻¹' s =
            (if true ∈ s then {ω | σ k ω ≤ τ ω} else ∅) ∪
              (if false ∈ s then {ω | σ k ω ≤ τ ω}ᶜ else ∅) := by
          ext ω
          by_cases h : σ k ω ≤ τ ω <;> simp [I_rv, h]
        rw [hpre]
        refine MeasurableSet.union ?_ ?_
        · by_cases ht : true ∈ s
          · simpa [ht] using hA_k_meas
          · simp [ht]
        · by_cases hf : false ∈ s
          · simpa [hf] using hA_k_meas.compl
          · simp [hf]
      let L_rv : Ω → Bool × EuclideanSpace ℝ (Fin d) := fun ω ↦ (I_rv ω, Z_k ω)
      have hL_rv_meas_st : Measurable[(hσ_st k).measurableSpace] L_rv := hI_rv_meas.prodMk hZ_k_meas
      have hL_rv_meas : Measurable L_rv := hL_rv_meas_st.mono (hσ_st k).measurableSpace_le le_rfl
      have hind_PL : IndepFun L_rv P_rv P :=
        indepFun_stopped_pathContinuousMap hW'_filt hW'_cont (hσ_st k) (hσ_fin k) hL_rv_meas_st
      let r_next : ℝ := R₁ ^ (k + 1) * δ
      have hr_next_eq : r_next = R * (2 * (R₁ ^ k * δ)) := by
        dsimp only [r_next, R₁]; rw [pow_succ]; ring
      let B_prod : Set ((Bool × EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
        {q | q.1.1 = true} ∩ {q | q.1.2 ∈ Metric.closedBall b (R₁ ^ k * δ)} ∩
          {q | pairExitTime (Metric.ball b r_next) (q.1.2, q.2) ≤ pairExitTime U (q.1.2, q.2)}
      have hB_prod_meas : MeasurableSet B_prod := by
        have h1 : MeasurableSet {q : (Bool × EuclideanSpace ℝ (Fin d)) ×
            C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | q.1.1 = true} :=
          (measurableSet_singleton true).preimage (measurable_fst.comp measurable_fst)
        have h1b : MeasurableSet {q : (Bool × EuclideanSpace ℝ (Fin d)) ×
            C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | q.1.2 ∈ Metric.closedBall b (R₁ ^ k * δ)} :=
          isClosed_closedBall.measurableSet.preimage (measurable_snd.comp measurable_fst)
        have hmap_pair : Measurable (fun q : (Bool × EuclideanSpace ℝ (Fin d)) ×
            C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ (q.1.2, q.2)) :=
          (measurable_snd.comp measurable_fst).prodMk measurable_snd
        have h2 : MeasurableSet {q : (Bool × EuclideanSpace ℝ (Fin d)) ×
            C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
            pairExitTime (Metric.ball b r_next) (q.1.2, q.2) ≤ pairExitTime U (q.1.2, q.2)} :=
          measurableSet_le
            ((measurable_pairExitTime isOpen_ball).comp hmap_pair)
            ((measurable_pairExitTime hU.isOpen).comp hmap_pair)
        exact (h1.inter h1b).inter h2
      have hae_sub : ∀ᵐ ω ∂P,
          σ (k + 1) ω ≤ τ ω → (L_rv ω, P_rv ω) ∈ B_prod := by
        filter_upwards [hσ_fin k] with ω hfin hle_next
        have hσ_mono : σ k ω ≤ σ (k + 1) ω := by
          refine firstExitTime_mono (fun z hz ↦ mem_ball.mpr ?_) ω
          have hr_lt : R₁ ^ k * δ < r_next := by
            dsimp only [r_next]; rw [pow_succ]; nlinarith [pow_pos hR₁_pos k]
          exact (mem_ball.mp hz).trans hr_lt
        have hσk_le_τ : σ k ω ≤ τ ω := hσ_mono.trans hle_next
        have hX0_mem : X 0 ω ∈ Metric.ball b (R₁ ^ k * δ) := by
          have hX0_eq : X 0 ω = x := by
            ext i; simp [X, hW'_zero i ω]
          rw [hX0_eq, mem_ball]
          have h1_le : (1 : ℝ) ≤ R₁ ^ k := one_le_pow₀ hR₁_gt.le
          exact hxb_lt.trans_le (by nlinarith)
        have hZk_mem : Z_k ω ∈ Metric.closedBall b (R₁ ^ k * δ) := by
          have hfr := mem_frontier_of_firstExitTime_lt_top isOpen_ball (hX_cont ω) hX0_mem
            (lt_top_iff_ne_top.mpr hfin)
          exact closure_ball_subset_closedBall (frontier_subset_closure hfr)
        refine ⟨⟨by simp [L_rv, I_rv, hσk_le_τ], hZk_mem⟩, ?_⟩
        obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hshift_eq (s : ℝ≥0) : X (t₀ + s) ω = Z_k ω + P_rv ω s := by
          ext i
          simp only [X, Z_k, P_rv, W_sh, shiftedBrownian_apply, ← ht₀, WithTop.untopD_coe,
            euclideanDisplacedProcess_apply, ContinuousMap.coe_mk, PiLp.add_apply, PiLp.zero_apply,
            zero_add]
          rw [add_comm t₀ s]
          ring
        have hstay_U : ∀ u : ℝ≥0, u < t₀ → X u ω ∈ U := fun u hu ↦
          mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hu).trans_le (ht₀ ▸ hσk_le_τ))
        have hstay_B : ∀ u : ℝ≥0, u < t₀ → X u ω ∈ Metric.ball b r_next := fun u hu ↦
          mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hu).trans_le (ht₀ ▸ hσ_mono))
        have hτ_eq := firstExitTime_eq_add_shift (X := fun t ↦ X t ω) (U := U) hstay_U
        have hσn_eq := firstExitTime_eq_add_shift (X := fun t ↦ X t ω)
          (U := Metric.ball b r_next) hstay_B
        have hτ_simp : τ ω = (t₀ : WithTop ℝ≥0) + pairExitTime U (Z_k ω, P_rv ω) := by
          have : τ ω = firstExitTime (fun t (_ : Unit) ↦ X t ω) U () := rfl
          rw [this, hτ_eq, pairExitTime]; simp_rw [hshift_eq]
        have hσn_simp : σ (k + 1) ω =
            (t₀ : WithTop ℝ≥0) + pairExitTime (Metric.ball b r_next) (Z_k ω, P_rv ω) := by
          have : σ (k + 1) ω =
              firstExitTime (fun t (_ : Unit) ↦ X t ω) (Metric.ball b r_next) () := rfl
          rw [this, hσn_eq, pairExitTime]; simp_rw [hshift_eq]
        rw [hσn_simp, hτ_simp] at hle_next
        exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hle_next
      have hmap_prod : P.map (fun ω ↦ (L_rv ω, P_rv ω)) = (P.map L_rv).prod (P.map P_rv) :=
        hind_PL.map_prod_eq_prod_map_map hL_rv_meas.aemeasurable hP_rv_meas.aemeasurable
      have hbound_fiber : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ Metric.closedBall b (R₁ ^ k * δ) →
          (P.map P_rv)
            {w | pairExitTime (Metric.ball b r_next) (z, w) ≤ pairExitTime U (z, w)} ≤
            ENNReal.ofReal (1 - p₀) := by
        intro z hz
        have hz_in : z ∈ Metric.ball b (2 * (R₁ ^ k * δ)) := by
          rw [mem_ball]
          exact (mem_closedBall.mp hz).trans_lt (by linarith)
        have hone := hone_scale hW_sh_bm h2rk_pos hz_in hy_k
        rw [← hr_next_eq] at hone
        have hset_meas : MeasurableSet {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
            pairExitTime (Metric.ball b r_next) (z, w) ≤ pairExitTime U (z, w)} :=
          measurableSet_le
            ((measurable_pairExitTime isOpen_ball).comp (measurable_const.prodMk measurable_id))
            ((measurable_pairExitTime hU.isOpen).comp (measurable_const.prodMk measurable_id))
        rw [Measure.map_apply hP_rv_meas hset_meas]
        have hpre_eq : P_rv ⁻¹' {w |
            pairExitTime (Metric.ball b r_next) (z, w) ≤ pairExitTime U (z, w)} =
            {ω | firstExitTime (euclideanDisplacedProcess z W_sh) U ω <
              firstExitTime (euclideanDisplacedProcess z W_sh) (Metric.ball b r_next) ω}ᶜ := by
          ext ω
          have hpath (s : ℝ≥0) : z + P_rv ω s = euclideanDisplacedProcess z W_sh s ω := by
            ext i; simp [P_rv]
          simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, not_lt, pairExitTime]
          have h1 : firstExitTime (fun s (_ : Unit) ↦ z + P_rv ω s) (Metric.ball b r_next) () =
              firstExitTime (euclideanDisplacedProcess z W_sh) (Metric.ball b r_next) ω := by
            simp only [firstExitTime_apply]; simp_rw [hpath]
          have h2 : firstExitTime (fun s (_ : Unit) ↦ z + P_rv ω s) U () =
              firstExitTime (euclideanDisplacedProcess z W_sh) U ω := by
            simp only [firstExitTime_apply]; simp_rw [hpath]
          rw [h1, h2]
        rw [hpre_eq]
        have hlt_meas : MeasurableSet {ω |
            firstExitTime (euclideanDisplacedProcess z W_sh) U ω <
              firstExitTime (euclideanDisplacedProcess z W_sh) (Metric.ball b r_next) ω} := by
          have hτU_m : Measurable (firstExitTime (euclideanDisplacedProcess z W_sh) U) :=
            measurable_firstExitTime (measurable_euclideanDisplacedProcess z hW_sh_meas)
              (fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW_sh_cont i ω) hU.isOpen
          have hτB_m : Measurable (firstExitTime (euclideanDisplacedProcess z W_sh)
              (Metric.ball b r_next)) :=
            measurable_firstExitTime (measurable_euclideanDisplacedProcess z hW_sh_meas)
              (fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW_sh_cont i ω) isOpen_ball
          exact measurableSet_lt hτU_m hτB_m
        rw [prob_compl_eq_one_sub hlt_meas]
        have h1mp_eq : ENNReal.ofReal (1 - p₀) = 1 - ENNReal.ofReal p₀ := by
          rw [ENNReal.ofReal_sub _ hp₀.1.le, ENNReal.ofReal_one]
        rw [h1mp_eq]
        refine tsub_le_tsub_left ?_ 1
        rw [measureReal_def] at hone
        calc ENNReal.ofReal p₀
            ≤ ENNReal.ofReal (P {ω | firstExitTime (euclideanDisplacedProcess z W_sh) U ω <
                firstExitTime (euclideanDisplacedProcess z W_sh)
                  (Metric.ball b r_next) ω}).toReal :=
              ENNReal.ofReal_le_ofReal hone
          _ = P {ω | firstExitTime (euclideanDisplacedProcess z W_sh) U ω <
                firstExitTime (euclideanDisplacedProcess z W_sh) (Metric.ball b r_next) ω} :=
              ENNReal.ofReal_toReal (measure_ne_top P _)
      have hP_le : P {ω | σ (k + 1) ω ≤ τ ω} ≤
          ENNReal.ofReal (1 - p₀) * P {ω | σ k ω ≤ τ ω} := by
        have h1 : P {ω | σ (k + 1) ω ≤ τ ω} ≤ P ((fun ω ↦ (L_rv ω, P_rv ω)) ⁻¹' B_prod) :=
          measure_mono_ae hae_sub
        rw [← Measure.map_apply (hL_rv_meas.prodMk hP_rv_meas) hB_prod_meas, hmap_prod,
          Measure.prod_apply hB_prod_meas] at h1
        let T_set : Set (Bool × EuclideanSpace ℝ (Fin d)) := Prod.fst ⁻¹' {true}
        have hT_meas : MeasurableSet T_set := (measurableSet_singleton true).preimage measurable_fst
        have hpt : ∀ p : Bool × EuclideanSpace ℝ (Fin d),
            (P.map P_rv) (Prod.mk p ⁻¹' B_prod) ≤
              T_set.indicator (fun _ ↦ ENNReal.ofReal (1 - p₀)) p := by
          intro p
          by_cases hp1 : p.1 = true
          · rw [Set.indicator_of_mem (show p ∈ T_set from hp1)]
            by_cases hp2 : p.2 ∈ Metric.closedBall b (R₁ ^ k * δ)
            · have hslice : Prod.mk p ⁻¹' B_prod =
                  {w | pairExitTime (Metric.ball b r_next) (p.2, w) ≤ pairExitTime U (p.2, w)} := by
                ext w
                simp only [mem_preimage, B_prod, mem_inter_iff, mem_ofPred_eq]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hp1, hp2⟩, h⟩⟩
              rw [hslice]
              exact hbound_fiber p.2 hp2
            · have hemp : Prod.mk p ⁻¹' B_prod = ∅ := by
                ext w
                simp only [mem_preimage, B_prod, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
                  iff_false, not_and]
                intro h _; exact hp2 h.2
              rw [hemp, measure_empty]
              exact zero_le
          · have hemp : Prod.mk p ⁻¹' B_prod = ∅ := by
              ext w
              simp only [mem_preimage, B_prod, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
                iff_false, not_and]
              intro h _; exact hp1 h.1
            rw [hemp, measure_empty]
            exact zero_le
        have hlint : ∫⁻ p, (P.map P_rv) (Prod.mk p ⁻¹' B_prod) ∂(P.map L_rv) ≤
            ENNReal.ofReal (1 - p₀) * (P.map L_rv) T_set := by
          calc ∫⁻ p, (P.map P_rv) (Prod.mk p ⁻¹' B_prod) ∂(P.map L_rv)
              ≤ ∫⁻ p, T_set.indicator (fun _ ↦ ENNReal.ofReal (1 - p₀)) p ∂(P.map L_rv) :=
                lintegral_mono hpt
            _ = ENNReal.ofReal (1 - p₀) * (P.map L_rv) T_set := by
                rw [lintegral_indicator hT_meas, setLIntegral_const]
        have hmap_L : (P.map L_rv) T_set = P {ω | σ k ω ≤ τ ω} := by
          rw [Measure.map_apply hL_rv_meas hT_meas]
          congr 1; ext ω; simp [T_set, L_rv, I_rv]
        exact h1.trans (hlint.trans_eq (by rw [hmap_L]))
      calc P.real {ω | σ (k + 1) ω ≤ τ ω}
          = (P {ω | σ (k + 1) ω ≤ τ ω}).toReal := rfl
        _ ≤ (ENNReal.ofReal (1 - p₀) * P {ω | σ k ω ≤ τ ω}).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)) hP_le
        _ = (1 - p₀) * P.real {ω | σ k ω ≤ τ ω} := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1mp_nonneg, measureReal_def]
        _ ≤ (1 - p₀) * (1 - p₀) ^ k := mul_le_mul_of_nonneg_left (ih hk_le_N) h1mp_nonneg
        _ = (1 - p₀) ^ (k + 1) := by rw [pow_succ']
  have hae_event : ∀ᵐ ω ∂P,
      (∃ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess x W) U ω ∧
        ε ≤ dist (euclideanDisplacedProcess x W t ω) x) → σ N ω ≤ τ ω := by
    filter_upwards [hWW'] with ω hω ⟨t, ht_le, hdist_ge⟩
    have hpath (s : ℝ≥0) : euclideanDisplacedProcess x W s ω = X s ω := by
      ext i; simp [X, hω i s]
    have hτ_eq : firstExitTime (euclideanDisplacedProcess x W) U ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    rw [hτ_eq] at ht_le
    rw [hpath t] at hdist_ge
    have hRNδ_le : R₁ ^ N * δ ≤ ε / 2 := by
      have hδ_le : δ ≤ ε / (2 * R₁ ^ N) := min_le_right _ _
      calc R₁ ^ N * δ ≤ R₁ ^ N * (ε / (2 * R₁ ^ N)) :=
            mul_le_mul_of_nonneg_left hδ_le hR₁N_pos.le
        _ = ε / 2 := by field_simp [hR₁N_pos.ne']
    have hδ_le_eps : δ ≤ ε / 2 := by
      have h1_lt : (1 : ℝ) ≤ R₁ ^ N := one_le_pow₀ hR₁_gt.le
      calc δ ≤ R₁ ^ N * δ := by nlinarith
        _ ≤ ε / 2 := hRNδ_le
    have hdist_b : R₁ ^ N * δ ≤ dist (X t ω) b := by
      have htri : dist (X t ω) x ≤ dist (X t ω) b + dist b x := dist_triangle _ _ _
      rw [dist_comm b x] at htri
      linarith
    have hout : X t ω ∉ Metric.ball b (R₁ ^ N * δ) := by
      rw [mem_ball]; exact not_lt.mpr hdist_b
    exact (firstExitTime_le_of_notMem hout).trans ht_le
  have hP_le : P.real {ω | ∃ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess x W) U ω ∧
        ε ≤ dist (euclideanDisplacedProcess x W t ω) x} ≤ P.real {ω | σ N ω ≤ τ ω} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_event)
  exact (hP_le.trans (hind N le_rfl)).trans hN

end MultiScaleExit

/-! ### 4. Kakutani Harmonic Representation on Bounded Lipschitz Domains -/

section KakutaniLipschitz

/-- **Kakutani harmonic representation on bounded Lipschitz domains**: for `d ≥ 1` (`[NeZero d]`),
a bounded Lipschitz domain `U ⊆ EuclideanSpace ℝ (Fin d)` modelled on `E`, `IsBrownianVector W P`,
`z ∈ U`, and a function `h` continuous on `closure U` and harmonic on `U`,
`∫ ω, h (euclideanDisplacedProcess z W ((firstExitTime ... U ω).untopD 0) ω) ∂P = h z`. -/
theorem IsBrownianVector.integral_stopped_firstExitTime_of_harmonicOnNhd_isLipschitz
    {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsBrownianVector W P)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : U.IsLipschitzDomain E) (hUb : IsBounded U)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ U)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ContinuousOn h (closure U)) (hh : HarmonicOnNhd h U) :
    ∫ ω, h (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω) ∂P = h z := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_bm, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := euclideanDisplacedProcess z W'
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ hW'_cont i ω
  have hX_adp : Adapted ℱ X := adapted_euclideanDisplacedProcess z fun i ↦ hW'_filt.2.2.1 i
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X U
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hU.isOpen
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := hW'_bm.ae_firstExitTime_lt_top_of_isBounded z hUb
  let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hae_eq_orig : (fun ω ↦ h (euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) U ω).untopD 0) ω)) =ᵐ[P]
      fun ω ↦ h (Z ω) := by
    filter_upwards [hWW'] with ω hω
    have hpath (s : ℝ≥0) : euclideanDisplacedProcess z W s ω = X s ω := by
      ext i; simp [X, hω i s]
    have htime : firstExitTime (euclideanDisplacedProcess z W) U ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [Z, htime, hpath]
  rw [integral_congr_ae hae_eq_orig]
  have hcl_comp : IsCompact (closure U) :=
    isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have huc : UniformContinuousOn h (closure U) := hcl_comp.uniformContinuousOn_of_continuous hc
  obtain ⟨M_h, hM_h_nonneg, hM_h⟩ : ∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ y ∈ closure U, |h y| ≤ M_h := by
    have hbdd : BddAbove ((fun y ↦ |h y|) '' closure U) :=
      (hcl_comp.image_of_continuousOn hc.abs).bddAbove
    obtain ⟨M₀, hM₀⟩ := hbdd
    exact ⟨max M₀ 0, le_max_right _ _, fun y hy ↦ (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  have hZ_mem_cl : ∀ᵐ ω ∂P, Z ω ∈ closure U := by
    filter_upwards [hτ_fin] with ω hfin
    have hX0 : X 0 ω ∈ U := by
      have : X 0 ω = z := by ext i; simp [X, hW'_zero i ω]
      rwa [this]
    exact frontier_subset_closure
      (mem_frontier_of_firstExitTime_lt_top hU.isOpen (hX_cont ω) hX0 hfin)
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_nonempty hUb ⟨z, hz⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη_uc⟩ := huc (ε / 2) (half_pos hε)
  set ε₁ : ℝ := min η (ε / (2 * (2 * M_h + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min hη_pos (div_pos hε (by positivity))
  obtain ⟨δ₀, hδ₀_pos, hMP⟩ :=
    IsBrownianVector.exists_infDist_frontier_probReal_exit_dist_ge_le hU hUb hε₁_pos
  have hz_inf_pos : 0 < Metric.infDist z (frontier U) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun hfr ↦
      (hU.isOpen.frontier_eq ▸ hfr).2 hz
  set r : ℝ := min (δ₀ / 2) (Metric.infDist z (frontier U) / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ₀_pos) (half_pos hz_inf_pos)
  let V : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ U | r < Metric.infDist y (frontier U)}
  have hV_open : IsOpen V :=
    hU.isOpen.inter (isOpen_lt continuous_const (continuous_infDist_pt (frontier U)))
  have hV_sub : V ⊆ U := fun _ hy ↦ hy.1
  have hV_bdd : IsBounded V := hUb.subset hV_sub
  have hz_V : z ∈ V := ⟨hz, (min_le_right _ _).trans_lt (half_lt_self hz_inf_pos)⟩
  have hclV_sub : closure V ⊆ U := by
    intro y hy
    have hy_cl : y ∈ closure U := closure_mono hV_sub hy
    have hinf_ge : r ≤ Metric.infDist y (frontier U) := by
      have hclosed : IsClosed {w | r ≤ Metric.infDist w (frontier U)} :=
        isClosed_le continuous_const (continuous_infDist_pt (frontier U))
      exact hclosed.closure_subset_iff.mpr (fun w (hw : w ∈ V) ↦ hw.2.le) hy
    have hnotfr : y ∉ frontier U := fun hfr ↦ by
      have hzero : Metric.infDist y (frontier U) = 0 := Metric.infDist_zero_of_mem hfr
      linarith
    rcases (closure_eq_self_union_frontier U ▸ hy_cl : y ∈ U ∪ frontier U) with h1 | h2
    · exact h1
    · exact absurd h2 hnotfr
  have hh_V : ∀ y ∈ closure V, HarmonicAt h y := fun y hy ↦ hh y (hclV_sub hy)
  let τV : Ω → WithTop ℝ≥0 := firstExitTime X V
  have hτV_st : IsStoppingTime ℱ τV := hX_adp.isStoppingTime_firstExitTime hX_cont hV_open
  have hτV_fin : ∀ᵐ ω ∂P, τV ω < ⊤ := hW'_bm.ae_firstExitTime_lt_top_of_isBounded z hV_bdd
  have hτV_le_τ : ∀ ω, τV ω ≤ τ ω := fun ω ↦ firstExitTime_mono hV_sub ω
  let ZV : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ X ((τV ω).untopD 0) ω
  have hZV_meas_st : Measurable[hτV_st.measurableSpace] ZV :=
    measurable_stopped_untopD hX_adp hX_cont hτV_st
  have hZV_meas : Measurable ZV := hZV_meas_st.mono hτV_st.measurableSpace_le le_rfl
  have hopt_V : ∫ ω, h (ZV ω) ∂P = h z :=
    hW'_bm.integral_stopped_eq_of_harmonicOnNhd_closure hV_open hV_bdd hz_V hh_V
  have hZV_mem_frV : ∀ᵐ ω ∂P, ZV ω ∈ frontier V := by
    filter_upwards [hτV_fin] with ω hfin
    have hX0 : X 0 ω ∈ V := by
      have : X 0 ω = z := by ext i; simp [X, hW'_zero i ω]
      rwa [this]
    exact mem_frontier_of_firstExitTime_lt_top hV_open (hX_cont ω) hX0 hfin
  have hZV_in_U_close : ∀ᵐ ω ∂P, ZV ω ∈ U ∧ Metric.infDist (ZV ω) (frontier U) < δ₀ := by
    filter_upwards [hZV_mem_frV] with ω hfrV
    refine ⟨hclV_sub (frontier_subset_closure hfrV), ?_⟩
    have hnotV : ZV ω ∉ V := (hV_open.frontier_eq ▸ hfrV).2
    have hle_r : Metric.infDist (ZV ω) (frontier U) ≤ r := by
      by_contra hgt
      exact hnotV ⟨hclV_sub (frontier_subset_closure hfrV), not_le.mp hgt⟩
    exact hle_r.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
  let W_sh : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ shiftedBrownian (W' i) τV
  have hτV_ne_top : ∀ᵐ ω ∂P, τV ω ≠ ⊤ := by
    filter_upwards [hτV_fin] with ω h; exact h.ne
  have hW_sh_bm : IsBrownianVector W_sh P :=
    hW'_filt.isBrownianVector_shiftedBrownian (fun i ↦ Eventually.of_forall (hW'_cont i))
      hτV_st hτV_ne_top
  have hW_sh_cont : ∀ i ω, Continuous (W_sh i · ω) := fun i ω ↦ by
    dsimp only [W_sh]; simp_rw [shiftedBrownian_apply]
    exact ((hW'_cont i ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hW_sh_meas : ∀ i t, Measurable (W_sh i t) :=
    fun i t ↦ measurable_shiftedBrownian (hW'_meas i) (hW'_cont i) hτV_st t
  let P_rv : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ω ↦
    ⟨fun t ↦ euclideanDisplacedProcess 0 W_sh t ω,
      continuous_euclideanDisplacedProcess 0 fun i ↦ hW_sh_cont i ω⟩
  have hP_rv_meas : Measurable P_rv := measurable_pathContinuousMap hW_sh_meas hW_sh_cont
  have hind_ZP : IndepFun ZV P_rv P :=
    indepFun_stopped_pathContinuousMap hW'_filt hW'_cont hτV_st hτV_ne_top hZV_meas_st
  let B_far : Set (EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
    {q | q.1 ∈ U} ∩ {q | Metric.infDist q.1 (frontier U) < δ₀} ∩
      {q | pairExitTime (Metric.ball 0 ε₁) (0, q.2) ≤ pairExitTime U q}
  have hB_far_meas : MeasurableSet B_far := by
    have h1 : MeasurableSet {q : EuclideanSpace ℝ (Fin d) ×
        C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | q.1 ∈ U} :=
      hU.isOpen.measurableSet.preimage measurable_fst
    have h2 : MeasurableSet {q : EuclideanSpace ℝ (Fin d) ×
        C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | Metric.infDist q.1 (frontier U) < δ₀} :=
      (isOpen_lt (continuous_infDist_pt (frontier U)) continuous_const).measurableSet.preimage
        measurable_fst
    have h3 : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
        pairExitTime (Metric.ball 0 ε₁) (0, q.2) ≤ pairExitTime U q} :=
      measurableSet_le
        ((measurable_pairExitTime isOpen_ball).comp (measurable_const.prodMk measurable_snd))
        (measurable_pairExitTime hU.isOpen)
    exact (h1.inter h2).inter h3
  have hpair_ball_eq (y : EuclideanSpace ℝ (Fin d)) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
      pairExitTime (Metric.ball 0 ε₁) (0, w) = pairExitTime (Metric.ball y ε₁) (y, w) := by
    simp only [pairExitTime, firstExitTime_apply, mem_ball, dist_eq_norm, zero_add, sub_zero,
      add_sub_cancel_left]
  have hae_far_sub : ∀ᵐ ω ∂P,
      ε₁ ≤ dist (Z ω) (ZV ω) → (ZV ω, P_rv ω) ∈ B_far := by
    filter_upwards [hτV_fin, hτ_fin, hZV_in_U_close] with ω hfinV hfinU ⟨hU_ZV, hinf_ZV⟩ hfar
    refine ⟨⟨hU_ZV, hinf_ZV⟩, ?_⟩
    obtain ⟨tV, htV⟩ := WithTop.ne_top_iff_exists.mp hfinV.ne
    obtain ⟨tU, htU⟩ := WithTop.ne_top_iff_exists.mp hfinU.ne
    have htV_le_tU : tV ≤ tU := by
      have := hτV_le_τ ω
      rw [← htV, ← htU, WithTop.coe_le_coe] at this
      exact this
    have hshift_eq (s : ℝ≥0) : X (tV + s) ω = ZV ω + P_rv ω s := by
      ext i
      simp only [X, ZV, P_rv, W_sh, shiftedBrownian_apply, ← htV, WithTop.untopD_coe,
        euclideanDisplacedProcess_apply, ContinuousMap.coe_mk, PiLp.add_apply, PiLp.zero_apply,
        zero_add]
      rw [add_comm tV s]
      ring
    have hstay_U : ∀ u : ℝ≥0, u < tV → X u ω ∈ U := fun u hu ↦
      mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hu).trans_le (htV ▸ hτV_le_τ ω))
    have hτ_eq := firstExitTime_eq_add_shift (X := fun t ↦ X t ω) (U := U) hstay_U
    have hτ_shift_val : pairExitTime U (ZV ω, P_rv ω) = ((tU - tV : ℝ≥0) : WithTop ℝ≥0) := by
      have h1 : (tU : WithTop ℝ≥0) = (tV : WithTop ℝ≥0) + pairExitTime U (ZV ω, P_rv ω) := by
        calc (tU : WithTop ℝ≥0) = τ ω := htU
          _ = firstExitTime (fun t (_ : Unit) ↦ X t ω) U () := rfl
          _ = (tV : WithTop ℝ≥0) + firstExitTime (fun s (_ : Unit) ↦ X (tV + s) ω) U () := hτ_eq
          _ = (tV : WithTop ℝ≥0) + pairExitTime U (ZV ω, P_rv ω) := by
              rw [pairExitTime]; simp_rw [hshift_eq]
      have h2 : (tU : WithTop ℝ≥0) = (tV : WithTop ℝ≥0) + ((tU - tV : ℝ≥0) : WithTop ℝ≥0) := by
        exact_mod_cast (add_tsub_cancel_of_le htV_le_tU).symm
      rw [h2] at h1
      exact ((WithTop.add_left_inj WithTop.coe_ne_top).mp h1).symm
    have hZ_eq : ZV ω + P_rv ω (tU - tV) = Z ω := by
      rw [← hshift_eq (tU - tV), add_tsub_cancel_of_le htV_le_tU]
      simp only [Z, ← htU, WithTop.untopD_coe]
    have hout_ball : ZV ω + P_rv ω (tU - tV) ∉ Metric.ball (ZV ω) ε₁ := by
      rw [hZ_eq, mem_ball]; exact not_lt.mpr hfar
    change pairExitTime (Metric.ball 0 ε₁) (0, P_rv ω) ≤ pairExitTime U (ZV ω, P_rv ω)
    rw [hpair_ball_eq (ZV ω) (P_rv ω), hτ_shift_val, pairExitTime]
    exact firstExitTime_le_of_notMem hout_ball
  have hP_far_le : P.real {ω | ε₁ ≤ dist (Z ω) (ZV ω)} ≤ ε₁ := by
    have hmap_prod : P.map (fun ω ↦ (ZV ω, P_rv ω)) = (P.map ZV).prod (P.map P_rv) :=
      hind_ZP.map_prod_eq_prod_map_map hZV_meas.aemeasurable hP_rv_meas.aemeasurable
    have h1 : P {ω | ε₁ ≤ dist (Z ω) (ZV ω)} ≤ P ((fun ω ↦ (ZV ω, P_rv ω)) ⁻¹' B_far) :=
      measure_mono_ae hae_far_sub
    rw [← Measure.map_apply (hZV_meas.prodMk hP_rv_meas) hB_far_meas, hmap_prod,
      Measure.prod_apply hB_far_meas] at h1
    have hfiber : ∀ y : EuclideanSpace ℝ (Fin d),
        (P.map P_rv) (Prod.mk y ⁻¹' B_far) ≤ ENNReal.ofReal ε₁ := by
      intro y
      by_cases hy : y ∈ U ∧ Metric.infDist y (frontier U) < δ₀
      · have hslice : Prod.mk y ⁻¹' B_far =
            {w | pairExitTime (Metric.ball 0 ε₁) (0, w) ≤ pairExitTime U (y, w)} := by
          ext w
          simp only [mem_preimage, B_far, mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hy.1, hy.2⟩, h⟩⟩
        rw [hslice]
        have hsm : MeasurableSet {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
            pairExitTime (Metric.ball 0 ε₁) (0, w) ≤ pairExitTime U (y, w)} :=
          measurableSet_le
            ((measurable_pairExitTime isOpen_ball).comp (measurable_const.prodMk measurable_id))
            ((measurable_pairExitTime hU.isOpen).comp (measurable_const.prodMk measurable_id))
        rw [Measure.map_apply hP_rv_meas hsm]
        have hsub_mp : P_rv ⁻¹' {w |
            pairExitTime (Metric.ball 0 ε₁) (0, w) ≤ pairExitTime U (y, w)} ⊆
            {ω | ∃ t : ℝ≥0,
              (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess y W_sh) U ω ∧
                ε₁ ≤ dist (euclideanDisplacedProcess y W_sh t ω) y} ∪
            {ω | firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω = ⊤} := by
          intro ω hω
          have hpath (s : ℝ≥0) : y + P_rv ω s = euclideanDisplacedProcess y W_sh s ω := by
            ext i; simp [P_rv]
          have hle_ex : firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω ≤
              firstExitTime (euclideanDisplacedProcess y W_sh) U ω := by
            have hω' : pairExitTime (Metric.ball y ε₁) (y, P_rv ω) ≤
                pairExitTime U (y, P_rv ω) := by
              simpa only [mem_preimage, mem_ofPred_eq, hpair_ball_eq y (P_rv ω)] using hω
            have h1' : pairExitTime (Metric.ball y ε₁) (y, P_rv ω) =
                firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω := by
              simp only [pairExitTime, firstExitTime_apply]; simp_rw [hpath]
            have h2' : pairExitTime U (y, P_rv ω) =
                firstExitTime (euclideanDisplacedProcess y W_sh) U ω := by
              simp only [pairExitTime, firstExitTime_apply]; simp_rw [hpath]
            rwa [← h1', ← h2']
          by_cases htop :
              firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω = ⊤
          · exact Or.inr htop
          · left
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
            have hcont_y : Continuous (euclideanDisplacedProcess y W_sh · ω) :=
              continuous_euclideanDisplacedProcess y fun i ↦ hW_sh_cont i ω
            have hout := notMem_of_firstExitTime_lt_top isOpen_ball hcont_y
              (lt_top_iff_ne_top.mpr htop)
            rw [← ht, WithTop.untopD_coe, mem_ball] at hout
            exact ⟨t, ht.symm ▸ hle_ex, not_lt.mp hout⟩
        have hnull_top : P {ω |
            firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω = ⊤} = 0 := by
          have hae_ne : ∀ᵐ ω ∂P,
              ¬(firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω = ⊤) := by
            filter_upwards [hW_sh_bm.ae_firstExitTime_lt_top_of_isBounded y
              (U := Metric.ball y ε₁) isBounded_ball] with ω hlt
            exact hlt.ne
          exact measure_mono_null (fun ω (h : _ = ⊤) ↦ not_not.mpr h) (ae_iff.mp hae_ne)
        have hmp_y : P.real {ω | ∃ t : ℝ≥0,
            (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess y W_sh) U ω ∧
              ε₁ ≤ dist (euclideanDisplacedProcess y W_sh t ω) y} ≤ ε₁ :=
          hMP hW_sh_bm y hy.1 hy.2
        have hP_sub : P (P_rv ⁻¹' {w |
            pairExitTime (Metric.ball 0 ε₁) (0, w) ≤ pairExitTime U (y, w)}) ≤
            P {ω | ∃ t : ℝ≥0,
              (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess y W_sh) U ω ∧
                ε₁ ≤ dist (euclideanDisplacedProcess y W_sh t ω) y} := by
          calc P _ ≤ P ({ω | ∃ t : ℝ≥0,
                  (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess y W_sh) U ω ∧
                    ε₁ ≤ dist (euclideanDisplacedProcess y W_sh t ω) y} ∪
                {ω | firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω = ⊤}) :=
                measure_mono hsub_mp
            _ ≤ P {ω | ∃ t : ℝ≥0,
                  (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess y W_sh) U ω ∧
                    ε₁ ≤ dist (euclideanDisplacedProcess y W_sh t ω) y} +
                P {ω | firstExitTime (euclideanDisplacedProcess y W_sh) (Metric.ball y ε₁) ω = ⊤} :=
                measure_union_le _ _
            _ = P _ := by rw [hnull_top, add_zero]
        refine hP_sub.trans ?_
        rw [measureReal_def] at hmp_y
        calc P _ = ENNReal.ofReal (P _).toReal := (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
          _ ≤ ENNReal.ofReal ε₁ := ENNReal.ofReal_le_ofReal hmp_y
      · have hemp : Prod.mk y ⁻¹' B_far = ∅ := by
          ext w
          simp only [mem_preimage, B_far, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
            iff_false, not_and]
          intro h _; exact hy h
        rw [hemp, measure_empty]; exact zero_le
    have hlint : ∫⁻ y, (P.map P_rv) (Prod.mk y ⁻¹' B_far) ∂(P.map ZV) ≤ ENNReal.ofReal ε₁ := by
      calc ∫⁻ y, (P.map P_rv) (Prod.mk y ⁻¹' B_far) ∂(P.map ZV)
          ≤ ∫⁻ _, ENNReal.ofReal ε₁ ∂(P.map ZV) := lintegral_mono hfiber
        _ = ENNReal.ofReal ε₁ * (P.map ZV) Set.univ := lintegral_const _
        _ = ENNReal.ofReal ε₁ := by
            rw [Measure.map_apply hZV_meas MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    rw [measureReal_def]
    calc (P {ω | ε₁ ≤ dist (Z ω) (ZV ω)}).toReal
        ≤ (ENNReal.ofReal ε₁).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hlint)
      _ = ε₁ := ENNReal.toReal_ofReal hε₁_pos.le
  have hhZ_aesm : AEStronglyMeasurable (fun ω ↦ h (Z ω)) P := by
    have hind_eq : (fun ω ↦ (closure U).indicator h (Z ω)) =ᵐ[P] fun ω ↦ h (Z ω) := by
      filter_upwards [hZ_mem_cl] with ω hω; simp [Set.indicator_of_mem hω]
    have hcomp_meas : AEStronglyMeasurable ((closure U).indicator h ∘ Z) P :=
      ((aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).mpr
        (hc.aestronglyMeasurable isClosed_closure.measurableSet)).comp_measurable hZ_meas
    exact hcomp_meas.congr hind_eq
  have hhZV_aesm : AEStronglyMeasurable (fun ω ↦ h (ZV ω)) P := by
    have hind_eq : (fun ω ↦ (closure U).indicator h (ZV ω)) =ᵐ[P] fun ω ↦ h (ZV ω) := by
      filter_upwards [hZV_in_U_close] with ω hω
      simp [Set.indicator_of_mem (subset_closure hω.1)]
    have hcomp_meas : AEStronglyMeasurable ((closure U).indicator h ∘ ZV) P :=
      ((aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).mpr
        (hc.aestronglyMeasurable isClosed_closure.measurableSet)).comp_measurable hZV_meas
    exact hcomp_meas.congr hind_eq
  have hhZ_int : Integrable (fun ω ↦ h (Z ω)) P :=
    Integrable.of_bound hhZ_aesm M_h (by
      filter_upwards [hZ_mem_cl] with ω hω; exact hM_h (Z ω) hω)
  have hhZV_int : Integrable (fun ω ↦ h (ZV ω)) P :=
    Integrable.of_bound hhZV_aesm M_h (by
      filter_upwards [hZV_in_U_close] with ω hω; exact hM_h (ZV ω) (subset_closure hω.1))
  let F_far : Set Ω := {ω | ε₁ ≤ dist (Z ω) (ZV ω)}
  have hF_far_meas : MeasurableSet F_far :=
    isClosed_Ici.measurableSet.preimage (hZ_meas.dist hZV_meas)
  have hdiff_bound : ∀ᵐ ω ∂P,
      ‖h (Z ω) - h (ZV ω)‖ ≤ ε / 2 + F_far.indicator (fun _ ↦ 2 * M_h) ω := by
    filter_upwards [hZ_mem_cl, hZV_in_U_close] with ω hZ_cl hZV_u
    rw [Real.norm_eq_abs]
    by_cases hfar : ω ∈ F_far
    · rw [Set.indicator_of_mem hfar]
      have h1 : |h (Z ω)| ≤ M_h := hM_h _ hZ_cl
      have h2 : |h (ZV ω)| ≤ M_h := hM_h _ (subset_closure hZV_u.1)
      have htri : |h (Z ω) - h (ZV ω)| ≤ |h (Z ω)| + |h (ZV ω)| := abs_sub _ _
      linarith
    · rw [Set.indicator_of_notMem hfar, add_zero]
      have hlt : dist (Z ω) (ZV ω) < η := (not_le.mp hfar).trans_le (min_le_left _ _)
      have := hη_uc (Z ω) hZ_cl (ZV ω) (subset_closure hZV_u.1) hlt
      rw [Real.dist_eq] at this
      exact this.le
  have hrhs_int : Integrable (fun ω ↦ ε / 2 + F_far.indicator (fun _ ↦ 2 * M_h) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hF_far_meas)
  have h2M_eps₁ : (2 * M_h) * ε₁ ≤ ε / 2 := by
    have hε₁_le : ε₁ ≤ ε / (2 * (2 * M_h + 1)) := min_le_right _ _
    have hpos : 0 < 2 * M_h + 1 := by linarith
    calc (2 * M_h) * ε₁ ≤ (2 * M_h + 1) * (ε / (2 * (2 * M_h + 1))) := by
          have h1 : 2 * M_h ≤ 2 * M_h + 1 := by linarith
          exact mul_le_mul h1 hε₁_le hε₁_pos.le hpos.le
      _ = ε / 2 := by field_simp [hpos.ne']
  rw [← hopt_V, ← integral_sub hhZ_int hhZV_int, ← Real.norm_eq_abs]
  calc ‖∫ ω, (h (Z ω) - h (ZV ω)) ∂P‖
      ≤ ∫ ω, ‖h (Z ω) - h (ZV ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (ε / 2 + F_far.indicator (fun _ ↦ 2 * M_h) ω) ∂P :=
        integral_mono_ae (hhZ_int.sub hhZV_int).norm hrhs_int hdiff_bound
    _ = ε / 2 + (2 * M_h) * P.real F_far := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hF_far_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hF_far_meas,
          smul_eq_mul, mul_comm]
    _ ≤ ε / 2 + (2 * M_h) * ε₁ := by
        linarith [mul_le_mul_of_nonneg_left hP_far_le (show 0 ≤ 2 * M_h by linarith)]
    _ ≤ ε := by linarith

end KakutaniLipschitz

end TauCeti.Probability

namespace ProbabilityTheory

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

/-- Coordinate-splitting linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)`. -/
private def euclidFin2ToProdL2Linear : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  LinearIsometryEquiv.mk
    { toFun := fun (x : EuclideanSpace ℝ (Fin 2)) ↦ WithLp.toLp 2 (x 0, x 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun (p : WithLp 2 (ℝ × ℝ)) ↦ WithLp.toLp 2 ![p.fst, p.snd]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
    fun x ↦ by
      rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rfl

/-- The open unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` is a Lipschitz domain
modelled on `ℝ`. -/
private lemma isLipschitzDomain_unitDisk_fin2 :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).IsLipschitzDomain ℝ := by
  have hball : (Metric.ball (0 : WithLp 2 (ℝ × ℝ)) 1).IsLipschitzDomain ℝ :=
    (TauCeti.isLipschitzDomainWith_ball (0 : WithLp 2 (ℝ × ℝ)) one_pos one_pos).isLipschitzDomain
  let e := euclidFin2ToProdL2Linear.toAffineIsometryEquiv
  have himg : e '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      Metric.ball (0 : WithLp 2 (ℝ × ℝ)) 1 := by
    ext p
    simp only [mem_image, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [e] using hx
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      have hnorm : ‖e.symm p‖ = ‖p‖ := euclidFin2ToProdL2Linear.symm.norm_map p
      rwa [hnorm]
  exact (Set.isLipschitzDomain_image_iff (E := ℝ) e).mp (himg ▸ hball)

/-- **Domain-authentic `[Nontrivial]` witness for Euclidean Brownian exit times, slab symmetry,
ball harmonic measure, and Lipschitz-domain near-boundary exit bounds** on the planar glued Wiener
space `piGluedWienerMeasure (Fin 2)` and the open unit disk `Metric.ball 0 1`. -/
theorem exists_nontrivial_euclideanExit_witness :
    let Ω₀ := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P₀ : Measure Ω₀ := piGluedWienerMeasure (Fin 2)
    let W₀ : Fin 2 → ℝ≥0 → Ω₀ → ℝ := piGluedWienerProcess (Fin 2)
    let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    Nontrivial Ω₀ ∧
      IsBrownianVector W₀ P₀ ∧
      (∀ᵐ ω ∂P₀, firstExitTime (euclideanDisplacedProcess 0 W₀) U₀ ω < ⊤) ∧
      P₀.real {ω | levelPassageTime (W₀ 0) 1 ω <
        levelPassageTime (fun t ω ↦ -W₀ 0 t ω) 1 ω} = 1 / 2 ∧
      ballHarmonicMeasure 2 0 1 0 (Metric.sphere 0 1) = 1 ∧
      P₀.map (fun ω ↦ euclideanDisplacedProcess 0 W₀
        ((firstExitTime (euclideanDisplacedProcess 0 W₀) U₀ ω).untopD 0) ω) =
        ballHarmonicMeasure 2 0 1 0 ∧
      U₀.IsLipschitzDomain ℝ ∧
      (∃ δ > (0 : ℝ), ∀ x ∈ U₀, Metric.infDist x (frontier U₀) < δ →
        P₀.real {ω | ∃ t : ℝ≥0,
          (t : WithTop ℝ≥0) ≤ firstExitTime (euclideanDisplacedProcess x W₀) U₀ ω ∧
            (1 / 2 : ℝ) ≤ dist (euclideanDisplacedProcess x W₀ t ω) x} ≤ 1 / 2) := by
  intro Ω₀ P₀ W₀ U₀
  have hnt : Nontrivial Ω₀ := by
    refine ⟨⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ ↦ ContinuousMap.const _ 1, ?_⟩⟩
    intro h
    have h0 := congrArg (fun f : Ω₀ ↦ f 0 0 0) h
    norm_num at h0
  have hW₀ : IsBrownianVector W₀ P₀ := isBrownianVector_piGluedWienerProcess (Fin 2)
  have hU₀ : U₀.IsLipschitzDomain ℝ := isLipschitzDomain_unitDisk_fin2
  obtain ⟨δ, hδ_pos, hMP⟩ :=
    IsBrownianVector.exists_infDist_frontier_probReal_exit_dist_ge_le hU₀ isBounded_ball
      (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ⟨hnt, hW₀,
    hW₀.ae_firstExitTime_lt_top_of_isBounded 0 isBounded_ball,
    hW₀.probReal_slab_hit_pos_before_neg_eq_half 0 one_pos,
    ballHarmonicMeasure_sphere_eq_one one_pos (mem_ball_self one_pos),
    hW₀.map_stopped_firstExitTime_ball_eq_ballHarmonicMeasure one_pos (mem_ball_self one_pos),
    hU₀,
    ⟨δ, hδ_pos, fun x hx hinf ↦ hMP hW₀ x hx hinf⟩⟩

/-- **Boundary/sharpness witness**: the first exit time of planar glued Brownian motion from the
unbounded full space `Set.univ` is identically `⊤`, showing that boundedness of the domain is
essential for `IsBrownianVector.ae_firstExitTime_lt_top_of_isBounded`. -/
theorem firstExitTime_univ_piGluedWienerProcess (ω : Fin 2 → ℕ → C(unitInterval, ℝ)) :
    firstExitTime (euclideanDisplacedProcess 0 (piGluedWienerProcess (Fin 2)))
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ω = ⊤ :=
  firstExitTime_univ _ ω

end ProbabilityTheory

end

