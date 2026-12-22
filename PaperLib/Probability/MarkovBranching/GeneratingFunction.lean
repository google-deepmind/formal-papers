module

public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.MarkovBranching.BranchingMoments
public import PaperLib.Probability.MarkovBranching.Tree
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generating Function, Renewal Equation, and Kolmogorov Backward ODE

Establishes the single-ancestor probability generating function
$F(t; s) = \mathbb{E}_{\mu, \nu}[s^{Z(t)}]$ (`ProbabilityTheory.continuousBranchingPGF`),
its renewal integral equation (`ProbabilityTheory.continuousBranchingPGF_renewal_eq`),
continuity in both time and argument, the Kolmogorov backward ordinary differential equation
(`ProbabilityTheory.hasDerivWithinAt_continuousBranchingPGF`,
`ProbabilityTheory.hasDerivAt_continuousBranchingPGF`), Grönwall uniqueness
(`ProbabilityTheory.eq_continuousBranchingPGF_of_hasDerivWithinAt`), and the branching semigroup
identity (`ProbabilityTheory.continuousBranchingPGF_add`).

## Main declarations

- `ProbabilityTheory.continuousBranchingPGF`, `ProbabilityTheory.continuousBranchingPGF_nonneg`,
  `ProbabilityTheory.continuousBranchingPGF_le_one`,
    `ProbabilityTheory.continuousBranchingPGF_zero_time`,
  `ProbabilityTheory.continuousBranchingPGF_one_arg`,
  `ProbabilityTheory.continuousBranchingPGF_one_time_lt_one`.
- `ProbabilityTheory.continuousBranchingPGF_renewal_eq`,
  `ProbabilityTheory.continuousOn_continuousBranchingPGF`,
  `ProbabilityTheory.continuousOn_continuousBranchingPGF_arg`,
  `ProbabilityTheory.hasDerivWithinAt_continuousBranchingPGF`,
  `ProbabilityTheory.hasDerivAt_continuousBranchingPGF`,
  `ProbabilityTheory.eq_continuousBranchingPGF_of_hasDerivWithinAt`,
  `ProbabilityTheory.continuousBranchingPGF_add`, `ProbabilityTheory.continuousOn_pmf_pgf_Icc`.

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory
/-! ### 2. Generating Function, Renewal Equation, and Kolmogorov Backward ODE -/

section GeneratingFunctionAndODE

/-- Single-ancestor probability generating function $F(t; s) = \mathbb{E}_{\mu, \nu}[s^{Z(t)}]$. -/
def continuousBranchingPGF (μ : ℝ) (ν : PMF ℕ) (t s : ℝ) : ℝ :=
  TauCeti.Probability.pgf (continuousBranchingCount t) (continuousBranchingMeasure μ ν) s

/-- Definitional unfolding of `ProbabilityTheory.continuousBranchingPGF`. -/
theorem continuousBranchingPGF_def (μ : ℝ) (ν : PMF ℕ) (t s : ℝ) :
    continuousBranchingPGF μ ν t s =
      TauCeti.Probability.pgf (continuousBranchingCount t) (continuousBranchingMeasure μ ν) s :=
  rfl

/-- Nonnegativity of `ProbabilityTheory.continuousBranchingPGF` for $s \ge 0$. -/
theorem continuousBranchingPGF_nonneg (μ : ℝ) (ν : PMF ℕ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ continuousBranchingPGF μ ν t s := by
  rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
  exact integral_nonneg fun ω ↦ pow_nonneg hs _

/-- Upper bound $F(t; s) \le 1$ for $\mu > 0$ and $s \in [0, 1]$. -/
theorem continuousBranchingPGF_le_one {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) (t : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : continuousBranchingPGF μ ν t s ≤ 1 := by
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
  calc ∫ ω, s ^ continuousBranchingCount t ω ∂continuousBranchingMeasure μ ν
      ≤ ∫ _ : ContinuousBranchingSample, (1 : ℝ) ∂continuousBranchingMeasure μ ν :=
        integral_mono (TauCeti.Probability.integrable_pow_of_abs_le_one
          (measurable_continuousBranchingCount t).aemeasurable
          (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)) (integrable_const 1)
          fun ω ↦ pow_le_one₀ hs.1 hs.2
    _ = 1 := by simp

private lemma continuousBranchingCount_of_lt_root {t : ℝ} (ht : 0 ≤ t)
    {ω : ContinuousBranchingSample} (hω : t < ω.1 []) : continuousBranchingCount t ω = 1 := by
  have hcond : 0 ≤ t ∧ t < max (ω.1 []) 0 := ⟨ht, (max_eq_left (ht.trans_lt hω).le).symm ▸ hω⟩
  have hN : ∀ N : ℕ, branchAliveCountLe N t ω = 1 := fun N ↦ by cases N <;> simp [hcond]
  rw [continuousBranchingCount_def, continuousBranchingCountENN_def]; simp [hN]

/-- Initial condition $F(0; s) = s$ for $\mu > 0$. -/
@[simp, grind =] theorem continuousBranchingPGF_zero_time {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) (s : ℝ) :
    continuousBranchingPGF μ ν 0 s = s := by
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
  have hae_pos : ∀ᵐ ω ∂continuousBranchingMeasure μ ν, (0 : ℝ) < ω.1 [] := by
    refine ae_iff.mpr ?_
    rw [show {a : ContinuousBranchingSample | ¬(0 : ℝ) < a.1 []} =
        ((fun f : List ℕ → ℝ ↦ f []) ∘ Prod.fst) ⁻¹' (Ioi (0 : ℝ))ᶜ from rfl,
      ← Measure.map_apply ((measurable_pi_apply []).comp measurable_fst) measurableSet_Ioi.compl,
      map_eval_fst_continuousBranchingMeasure hμ ν]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure μ)
  rw [integral_congr_ae (hae_pos.mono fun ω hω ↦ by
    rw [continuousBranchingCount_of_lt_root le_rfl hω, pow_one])]
  simp

/-- Normalization $F(t; 1) = 1$ for $\mu > 0$. -/
@[simp, grind =] theorem continuousBranchingPGF_one_arg {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) (t : ℝ) :
    continuousBranchingPGF μ ν t 1 = 1 := by
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  simp [continuousBranchingPGF_def]

/-- Strict sub-unity $F(t; s) < 1$ for $\mu > 0$, $t \ge 0$, and $s \in [0, 1)$. -/
theorem continuousBranchingPGF_one_time_lt_one {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    continuousBranchingPGF μ ν t s < 1 := by
  let P := continuousBranchingMeasure μ ν
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  let A : Set ContinuousBranchingSample := {ω | t < ω.1 []}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const ((measurable_pi_apply []).comp measurable_fst)
  have h_pt : ∀ ω : ContinuousBranchingSample,
      s ^ continuousBranchingCount t ω ≤ 1 - (1 - s) * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω; by_cases hω : ω ∈ A
    · simp [A, hω, continuousBranchingCount_of_lt_root ht hω]
    · simp only [A, Set.indicator_of_notMem hω, mul_zero, sub_zero]; exact pow_le_one₀ hs.1 hs.2.le
  have hind : ∫ a : ContinuousBranchingSample, A.indicator (fun _ ↦ (1 : ℝ)) a ∂P = P.real A :=
    integral_indicator_one hA
  have h_rhs_eq : ∫ ω : ContinuousBranchingSample,
      (1 - (1 - s) * A.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P = 1 - (1 - s) * P.real A := by
    rw [integral_sub (integrable_const 1) (((integrable_const 1).indicator hA).const_mul (1 - s)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hind]
  have h_le : continuousBranchingPGF μ ν t s ≤ 1 - (1 - s) * P.real A := by
    rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
    exact (integral_mono (TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_continuousBranchingCount t).aemeasurable
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))
      ((integrable_const 1).sub (((integrable_const 1).indicator hA).const_mul (1 - s)))
      h_pt).trans_eq h_rhs_eq
  have hPA : P.real A = Real.exp (-μ * t) := by
    rw [Measure.real, show A = ((fun f : List ℕ → ℝ ↦ f []) ∘ Prod.fst) ⁻¹' Ioi t from rfl,
      ← Measure.map_apply ((measurable_pi_apply []).comp measurable_fst) measurableSet_Ioi,
      map_eval_fst_continuousBranchingMeasure hμ ν, ← Measure.real,
      TauCeti.Probability.measureReal_Ioi_expMeasure hμ t, ite_eq_left ht, neg_mul]
  rw [hPA] at h_le; linarith [mul_pos (sub_pos.mpr hs.2) (Real.exp_pos (-μ * t))]

private lemma continuousOn_pgf_Icc_internal (ν : PMF ℕ) :
    ContinuousOn (TauCeti.Probability.pgf id ν.toMeasure) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ ν.toMeasure.real {k}) := by
    refine @summable_of_sum_le ℕ (fun k ↦ ν.toMeasure.real {k}) 1
      (fun _ ↦ measureReal_nonneg) fun F ↦ ?_
    rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ disjoint_singleton.mpr hij)
      (fun _ _ ↦ measurableSet_singleton _), Measure.real]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans_eq
      measure_univ)
  have hunif :
      TendstoUniformlyOn (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, ν.toMeasure.real {k} * t ^ k)
        (fun t : ℝ ↦ ∑' k : ℕ, ν.toMeasure.real {k} * t ^ k) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  exact (hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
    continuousOn_finsetSum s fun k _ ↦ continuousOn_const.mul (continuousOn_pow k)).frequently)
    ).congr fun t ht ↦ TauCeti.Probability.pgf_eq_tsum ν.toMeasure (abs_le.mpr ht)

private lemma measurable_pgf_id (ν : PMF ℕ) :
    Measurable (TauCeti.Probability.pgf id ν.toMeasure) := by
  have hm : Measurable (Function.uncurry fun (x : ℝ) (k : ℕ) ↦ x ^ k) :=
    measurable_from_prod_countable_left fun k ↦ measurable_id.pow_const k
  rw [show TauCeti.Probability.pgf id ν.toMeasure = fun x : ℝ ↦
      ∫ k : ℕ, Function.uncurry (fun (a : ℝ) (b : ℕ) ↦ a ^ b) (x, k) ∂ν.toMeasure from by
    ext x; rw [TauCeti.Probability.pgf_def]; rfl]
  exact (StronglyMeasurable.integral_prod_right hm.stronglyMeasurable).measurable

private lemma abs_pgf_id_le_one (ν : PMF ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |TauCeti.Probability.pgf id ν.toMeasure x| ≤ 1 := by
  rw [TauCeti.Probability.pgf_def]
  calc |∫ k : ℕ, x ^ k ∂ν.toMeasure|
      ≤ ∫ k : ℕ, ‖x ^ k‖ ∂ν.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℕ, (1 : ℝ) ∂ν.toMeasure := integral_mono
        (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id (abs_le.mpr hx)).norm
        (integrable_const 1) fun k ↦ by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    _ = 1 := by simp

private lemma integral_branchSplitRoot_exp {μ : ℝ} (hμ : 0 < μ) {u : ℝ} (hu : 0 ≤ u)
    (c : ℝ) {H : ℝ → ℝ} (hH_meas : Measurable H) (hH_bound : ∀ x, ‖H x‖ ≤ 1) :
    (∫ x : ℝ, (if u < max x 0 then c else H (u - max x 0)) ∂expMeasure μ) =
      Real.exp (-μ * u) * c +
        ∫ v in (0 : ℝ)..u, μ * Real.exp (-μ * (u - v)) * H v := by
  have hexp := isProbabilityMeasure_expMeasure hμ
  let K : ℝ → ℝ := fun x ↦ if u < max x 0 then c else H (u - max x 0)
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_id.max measurable_const))
      measurable_const (hH_meas.comp (measurable_const.sub (measurable_id.max measurable_const)))
  have hK_int : Integrable K (expMeasure μ) :=
    (integrable_const (max |c| 1)).mono' hK_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [K]; split_ifs
        · exact le_max_left _ _
        · exact le_trans (by simpa [Real.norm_eq_abs] using hH_bound _) (le_max_right _ _))
  have hint_Ioi := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hμ K).mp hK_int
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ K]
  have h_union : (∫ x in Ioi (0 : ℝ), (μ * Real.exp (-(μ * x))) • K x) =
      (∫ x in Ioc (0 : ℝ) u, (μ * Real.exp (-(μ * x))) • K x) +
        (∫ x in Ioi u, (μ * Real.exp (-(μ * x))) • K x) := by
    have h1 := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi hu))
    rwa [Ioc_union_Ioi_eq_Ioi hu] at h1
  have h_Ioi : (∫ x in Ioi u, (μ * Real.exp (-(μ * x))) • K x) = Real.exp (-μ * u) * c := by
    have h_congr : EqOn (fun x ↦ (μ * Real.exp (-(μ * x))) • K x)
        (fun x ↦ (μ * Real.exp (-(μ * x))) • c) (Ioi u) := fun x hx ↦ by
      dsimp only [K]; rw [ite_eq_left ((max_eq_left (hu.trans_lt hx).le).symm ▸ hx)]
    rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_smul_const,
      ← integral_indicator measurableSet_Ioi, ← inter_eq_right.mpr (Ioi_subset_Ioi hu),
      ← indicator_indicator, integral_indicator measurableSet_Ioi,
      setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by
        by_cases hxu : x ∈ Ioi u <;> simp [hxu] :
        EqOn ((Ioi u).indicator fun x ↦ μ * Real.exp (-(μ * x)))
          (fun x ↦ (μ * Real.exp (-(μ * x))) • (Ioi u).indicator (fun _ ↦ (1 : ℝ)) x) (Ioi 0)),
      ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hμ ((Ioi u).indicator fun _ ↦
        (1 : ℝ)),
      show (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) from rfl, integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_expMeasure hμ u, ite_eq_left hu, neg_mul, smul_eq_mul,
      mul_comm]
  have h_Ioc : (∫ x in Ioc (0 : ℝ) u, (μ * Real.exp (-(μ * x))) • K x) =
      ∫ v in (0 : ℝ)..u, μ * Real.exp (-μ * (u - v)) * H v := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
        dsimp only [K]; rw [max_eq_left hx.1.le, ite_eq_right (fun h : u < x ↦ hx.2.not_gt h),
          smul_eq_mul, neg_mul] :
        EqOn (fun x ↦ (μ * Real.exp (-(μ * x))) • K x)
          (fun x ↦ μ * Real.exp (-μ * x) * H (u - x)) (Ioc 0 u)),
      ← intervalIntegral.integral_of_le hu]
    have h_cov := intervalIntegral.integral_comp_sub_left
      (fun x ↦ μ * Real.exp (-μ * x) * H (u - x)) u (a := 0) (b := u)
    simp only [sub_self, sub_zero, sub_sub_cancel] at h_cov; exact h_cov.symm
  rw [h_union, h_Ioi, h_Ioc, add_comm]

private lemma tendsto_branchAliveCountLe_ae {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) (v : ℝ) :
    ∀ᵐ ω ∂continuousBranchingMeasure μ ν,
      Tendsto (fun N : ℕ ↦ branchAliveCountLe N v ω) atTop (𝓝 (continuousBranchingCount v ω)) := by
  filter_upwards [ae_lt_top_continuousBranchingCountENN hμ ν hν v] with ω hlt
  let k : ℕ := continuousBranchingCount v ω
  have hk_eq : (k : ℕ∞) = continuousBranchingCountENN v ω := ENat.natCast_toNat hlt.ne
  have hk_le : ∀ N : ℕ, branchAliveCountLe N v ω ≤ k := fun N ↦
    Nat.cast_le.mp ((le_iSup (fun n ↦ (branchAliveCountLe n v ω : ℕ∞)) N).trans_eq hk_eq.symm)
  have hex : ∃ N₀ : ℕ, branchAliveCountLe N₀ v ω = k := by
    by_contra hnot; push Not at hnot
    cases hk : k with
    | zero => exact hnot 0 (by rw [hk]; exact Nat.eq_zero_of_le_zero (Nat.cast_le.mp (hk ▸ hk_le
      0)))
    | succ m =>
      have hle_m : continuousBranchingCountENN v ω ≤ (m : ℕ∞) := by
        rw [continuousBranchingCountENN_def]
        exact iSup_le fun N ↦ Nat.cast_le.mpr (by have := lt_of_le_of_ne (hk_le N) (hnot N); omega)
      rw [← hk_eq, hk] at hle_m; exact (Nat.lt_succ_self m).not_ge (Nat.cast_le.mp hle_m)
  obtain ⟨N₀, hN₀⟩ := hex
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦
    (le_antisymm (hk_le N) (hN₀ ▸ branchAliveCountLe_mono_nat v ω hN)).symm⟩)

private lemma prod_range_le_one {k : ℕ} {a : ℕ → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    ∏ i ∈ Finset.range k, a i ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ∏ i ∈ Finset.range (k + 1), a i
        = (∏ i ∈ Finset.range k, a i) * a k := Finset.prod_range_succ _ k
      _ ≤ 1 * 1 := mul_le_mul ih (h1 k) (h0 k) zero_le_one
      _ = 1 := one_mul 1

/-- Renewal equation
$F(t; s) = \mathrm{e}^{-\mu t} s +
  \int_0^t \mu \mathrm{e}^{-\mu(t - v)} f(F(v; s))\,\mathrm{d}v$. -/
theorem continuousBranchingPGF_renewal_eq {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    continuousBranchingPGF μ ν t s = Real.exp (-μ * t) * s +
      ∫ v in (0 : ℝ)..t, μ * Real.exp (-μ * (t - v)) *
        TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν v s) := by
  let P := continuousBranchingMeasure μ ν; let M := Measure.infinitePi fun _ : ℕ ↦ P
  let f := TauCeti.Probability.pgf id ν.toMeasure
  have hexp := isProbabilityMeasure_expMeasure hμ
  have hprobP := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  let FN : ℕ → ℝ → ℝ := fun N u ↦ TauCeti.Probability.pgf (branchAliveCountLe N u) P s
  have hFN_eq : ∀ N : ℕ, FN N = fun x : ℝ ↦
      ∫ ω : ContinuousBranchingSample, s ^ branchAliveCountLe N x ω ∂P := fun N ↦ by
    ext x; dsimp only [FN]; rw [TauCeti.Probability.pgf_def]
  have hFN_meas : ∀ N : ℕ, Measurable (FN N) := fun N ↦ by
    rw [hFN_eq N]
    exact (StronglyMeasurable.integral_prod_right
      (f := fun (x : ℝ) (ω : ContinuousBranchingSample) ↦ s ^ branchAliveCountLe N x ω)
      (measurable_const.pow (measurable_uncurry_branchAliveCountLe
        N)).stronglyMeasurable).measurable
  have hFN_mem : ∀ N u, FN N u ∈ Icc (0 : ℝ) 1 := fun N u ↦ by
    dsimp only [FN]; rw [TauCeti.Probability.pgf_def]
    refine ⟨integral_nonneg fun ω ↦ pow_nonneg hs.1 _, ?_⟩
    calc ∫ ω, s ^ branchAliveCountLe N u ω ∂P
        ≤ ∫ _ : ContinuousBranchingSample, (1 : ℝ) ∂P := integral_mono
          (TauCeti.Probability.integrable_pow_of_abs_le_one
            (measurable_branchAliveCountLe N u).aemeasurable habs)
          (integrable_const 1) fun ω ↦ pow_le_one₀ hs.1 hs.2
      _ = 1 := by simp
  have hFN_rec : ∀ (N : ℕ) {u : ℝ}, 0 ≤ u → FN (N + 1) u = Real.exp (-μ * u) * s +
      ∫ v in (0 : ℝ)..u, μ * Real.exp (-μ * (u - v)) * f (FN N v) := by
    intro N u hu
    let G : ℝ × ℕ × (ℕ → ContinuousBranchingSample) → ℝ := fun p ↦ if u < max p.1 0 then s
      else ∏ i ∈ Finset.range p.2.1, s ^ branchAliveCountLe N (u - max p.1 0) (p.2.2 i)
    have hG_meas : Measurable G := by
      have hτ : Measurable (fun p : ℝ × ℕ × (ℕ → ContinuousBranchingSample) ↦ max p.1 0) :=
        measurable_fst.max measurable_const
      have h_pair : Measurable (fun q : (ℝ × (ℕ → ContinuousBranchingSample)) × ℕ ↦
          ∏ i ∈ Finset.range q.2, s ^ branchAliveCountLe N (u - max q.1.1 0) (q.1.2 i)) :=
        measurable_from_prod_countable_left fun k ↦
          Finset.measurable_prod (Finset.range k) fun i _ ↦
            measurable_const.pow ((measurable_uncurry_branchAliveCountLe N).comp
              ((measurable_const.sub (measurable_fst.max measurable_const)).prodMk
                ((measurable_pi_apply i).comp measurable_snd)))
      exact Measurable.ite (measurableSet_lt measurable_const hτ) measurable_const
        (h_pair.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst))
    have hG_bound : ∀ p, ‖G p‖ ≤ 1 := fun p ↦ by
      dsimp only [G]; split_ifs
      · simpa [Real.norm_eq_abs] using habs
      · simp_rw [Real.norm_eq_abs, abs_prod, abs_pow]
        exact prod_range_le_one (fun i ↦ pow_nonneg (abs_nonneg s) _)
          (fun i ↦ pow_le_one₀ (abs_nonneg s) habs)
    have hG_int : Integrable G ((expMeasure μ).prod (ν.toMeasure.prod M)) :=
      (integrable_const 1).mono' hG_meas.aestronglyMeasurable (Eventually.of_forall hG_bound)
    have hcomp : (fun ω ↦ s ^ branchAliveCountLe (N + 1) u ω) = fun ω ↦ G (branchSplitRoot ω) := by
      ext ω; dsimp only [G]; rw [branchSplitRoot_def, branchAliveCountLe_succ]
      by_cases hc : 0 ≤ u ∧ u < max (ω.1 []) 0
      · simp [hc]
      · have hc' : ¬ (u < max (ω.1 []) 0) := fun h ↦ hc ⟨hu, h⟩
        simp [hc', Finset.prod_pow_eq_pow_sum]
    dsimp only [FN]
    rw [TauCeti.Probability.pgf_def, hcomp,
      ← integral_map measurable_branchSplitRoot.aemeasurable hG_meas.aestronglyMeasurable,
      map_branchSplitRoot_continuousBranchingMeasure hμ ν, integral_prod G hG_int]
    let H : ℝ → ℝ := fun x ↦ f (FN N x)
    have h_inner : ∀ x : ℝ,
        (∫ q : ℕ × (ℕ → ContinuousBranchingSample), G (x, q) ∂(ν.toMeasure.prod M)) =
          if u < max x 0 then s else H (u - max x 0) := by
      intro x; by_cases hx : u < max x 0
      · have hGx : (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦ G (x, q)) = fun _ ↦ s := by
          ext q; dsimp only [G]; rw [ite_eq_left hx]
        rw [hGx, integral_const, probReal_univ, one_smul, ite_eq_left hx]
      · let τ := u - max x 0
        have hGx : (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦ G (x, q)) =
            fun q ↦ ∏ i ∈ Finset.range q.1, s ^ branchAliveCountLe N τ (q.2 i) := by
          ext q; dsimp only [G, τ]; rw [ite_eq_right hx]
        rw [hGx]
        have hGx_int : Integrable (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦
            ∏ i ∈ Finset.range q.1, s ^ branchAliveCountLe N τ (q.2 i)) (ν.toMeasure.prod M) :=
          (integrable_const 1).mono'
            (hGx ▸ (hG_meas.comp measurable_prodMk_left).aestronglyMeasurable)
            (Eventually.of_forall fun q ↦ by
              simp_rw [Real.norm_eq_abs, abs_prod, abs_pow]
              exact prod_range_le_one (fun i ↦ pow_nonneg (abs_nonneg s) _)
                (fun i ↦ pow_le_one₀ (abs_nonneg s) habs))
        rw [integral_prod _ hGx_int]
        have h_k : ∀ k : ℕ, (∫ g : ℕ → ContinuousBranchingSample,
            ∏ i ∈ Finset.range k, s ^ branchAliveCountLe N τ (g i) ∂M) = (FN N τ) ^ k := fun k ↦ by
          let X : ℕ → (ℕ → ContinuousBranchingSample) → ℕ :=
            fun i g ↦ branchAliveCountLe N τ (g i)
          have h_indep : iIndepFun X M := iIndepFun_infinitePi (P := fun _ : ℕ ↦ P)
            (X := fun _ ↦ branchAliveCountLe N _) (fun _ ↦ measurable_branchAliveCountLe N _)
          have h_sum := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one h_indep (Finset.range k)
            (fun i _ ↦ (measurable_branchAliveCountLe N _).aemeasurable.comp_measurable
              (measurable_pi_apply i)) habs
          rw [show (fun g : ℕ → ContinuousBranchingSample ↦
              ∏ i ∈ Finset.range k, s ^ branchAliveCountLe N τ (g i)) =
              fun g ↦ s ^ ((∑ i ∈ Finset.range k, X i) g) from by
            ext g; simp [X, Finset.prod_pow_eq_pow_sum], ← TauCeti.Probability.pgf_def, h_sum]
          have h_term : ∀ i : ℕ, TauCeti.Probability.pgf (X i) M s = FN N τ := fun i ↦ by
            have hmap : M.map (fun g : ℕ → ContinuousBranchingSample ↦ g i) = P :=
              Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i
            dsimp only [FN]
            rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, ← hmap,
              integral_map (measurable_pi_apply i).aemeasurable
                (measurable_const.pow (measurable_branchAliveCountLe N _)).aestronglyMeasurable]
          simp [h_term]
        simp_rw [h_k]; rw [ite_eq_right hx]
        exact (TauCeti.Probability.pgf_def id ν.toMeasure (FN N τ)).symm
    change (∫ x : ℝ, ∫ q : ℕ × (ℕ → ContinuousBranchingSample),
      G (x, q) ∂(ν.toMeasure.prod M) ∂expMeasure μ) = _
    simp_rw [h_inner]
    exact integral_branchSplitRoot_exp hμ hu s ((measurable_pgf_id ν).comp (hFN_meas N)) fun x ↦ by
      simpa [Real.norm_eq_abs] using
        abs_pgf_id_le_one ν (Icc_subset_Icc (by norm_num) le_rfl (hFN_mem N x))
  have hFN_lim : ∀ v : ℝ, Tendsto (fun N : ℕ ↦ FN N v) atTop
      (𝓝 (continuousBranchingPGF μ ν v s)) := fun v ↦ by
    rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
    simp_rw [FN, TauCeti.Probability.pgf_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (measurable_const.pow (measurable_branchAliveCountLe N v)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using pow_le_one₀ (abs_nonneg s) habs)
      ((tendsto_branchAliveCountLe_ae hμ ν hν v).mono fun ω hω ↦
        (continuous_of_discreteTopology.tendsto (continuousBranchingCount v ω)).comp hω)
  have h_rhs : Tendsto (fun N : ℕ ↦ Real.exp (-μ * t) * s +
      ∫ v in (0 : ℝ)..t, μ * Real.exp (-μ * (t - v)) * f (FN N v)) atTop
      (𝓝 (Real.exp (-μ * t) * s + ∫ v in (0 : ℝ)..t, μ * Real.exp (-μ * (t - v)) *
        f (continuousBranchingPGF μ ν v s))) := by
    refine tendsto_const_nhds.add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ μ) (Eventually.of_forall fun N ↦
        ((by fun_prop : Measurable (fun v : ℝ ↦ μ * Real.exp (-μ * (t - v)))).mul
          ((measurable_pgf_id ν).comp (hFN_meas N))).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun v hv ↦ by
        rw [uIoc_of_le ht] at hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hμ (Real.exp_pos _))]
        have hexp_le : Real.exp (-μ * (t - v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hv.2])
        have hpgf_le := abs_pgf_id_le_one ν (Icc_subset_Icc (by norm_num) le_rfl (hFN_mem N v))
        calc μ * Real.exp (-μ * (t - v)) * |f (FN N v)| ≤ μ * 1 * 1 := by gcongr
          _ = μ := by ring)
      intervalIntegrable_const (Eventually.of_forall fun v _ ↦ tendsto_const_nhds.mul <|
        ((continuousOn_pgf_Icc_internal ν).continuousWithinAt (Icc_subset_Icc (by norm_num) le_rfl
          ⟨continuousBranchingPGF_nonneg μ ν v hs.1,
            continuousBranchingPGF_le_one hμ ν v hs⟩)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hFN_lim v)
            (Eventually.of_forall fun N ↦ Icc_subset_Icc (by norm_num) le_rfl (hFN_mem N v)))))
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hFN_lim t))
    (h_rhs.congr' (Eventually.of_forall fun N ↦ (hFN_rec N ht).symm))

private lemma continuousBranchingPGF_eq_exp_mul_primitive {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    continuousBranchingPGF μ ν t s = Real.exp (-μ * t) * (s + ∫ v in (0 : ℝ)..t,
      μ * Real.exp (μ * v) *
        TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν v s)) := by
  rw [continuousBranchingPGF_renewal_eq hμ ν hν ht hs]
  have h_eq : (fun v ↦ μ * Real.exp (-μ * (t - v)) *
      TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν v s)) =
      fun v ↦ Real.exp (-μ * t) * (μ * Real.exp (μ * v) *
        TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν v s)) := by
    ext v; rw [show Real.exp (-μ * (t - v)) = Real.exp (-μ * t) * Real.exp (μ * v) from by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [h_eq, intervalIntegral.integral_const_mul]; ring

/-- Continuity of $t \mapsto F(t; s)$ on $[0, \infty)$ for $\mu > 0$, finite mean, $s \in [0,
  1]$. -/
theorem continuousOn_continuousBranchingPGF {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ continuousBranchingPGF μ ν t s) (Ici 0) := by
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  let f := TauCeti.Probability.pgf id ν.toMeasure
  let F : ℝ → ℝ := fun t ↦ continuousBranchingPGF μ ν t s
  have hF_eq : F = fun t : ℝ ↦ ∫ ω : ContinuousBranchingSample,
      s ^ continuousBranchingCount t ω ∂continuousBranchingMeasure μ ν := by
    ext t; dsimp only [F]; rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
  have hF_meas : Measurable F := by
    rw [hF_eq]
    exact (StronglyMeasurable.integral_prod_right
      (f := fun (t : ℝ) (ω : ContinuousBranchingSample) ↦ s ^ continuousBranchingCount t ω)
      (measurable_const.pow
        measurable_uncurry_continuousBranchingCount).stronglyMeasurable).measurable
  let g : ℝ → ℝ := fun v ↦ μ * Real.exp (μ * v) * f (F v)
  have hg_int_on : ∀ T ≥ (0 : ℝ), IntegrableOn g (Icc 0 T) volume := fun T _ ↦ by
    refine (integrableOn_const (C := μ * Real.exp (μ * T))
      (hs := measure_Icc_lt_top.ne)).mono'
      (((by fun_prop : Measurable (fun v : ℝ ↦ μ * Real.exp (μ * v))).mul
        ((measurable_pgf_id ν).comp hF_meas)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hμ (Real.exp_pos _))]
    have hexp_le : Real.exp (μ * v) ≤ Real.exp (μ * T) := Real.exp_le_exp.mpr (by nlinarith [hv.2])
    have hf_le := abs_pgf_id_le_one ν (Icc_subset_Icc (by norm_num) le_rfl
      ⟨continuousBranchingPGF_nonneg μ ν v hs.1, continuousBranchingPGF_le_one hμ ν v hs⟩)
    calc μ * Real.exp (μ * v) * |f (F v)| ≤ μ * Real.exp (μ * T) * 1 := by gcongr
      _ = μ * Real.exp (μ * T) := by ring
  intro t ht
  have ht0 : 0 ≤ t := ht; have hT_pos : 0 < t + 1 := by linarith
  have h_int_uIcc : IntegrableOn g (uIcc 0 (t + 1)) volume := by
    rw [uIcc_of_le hT_pos.le]; exact hg_int_on (t + 1) hT_pos.le
  have h_prim0 : ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, g v) (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le hT_pos.le] using intervalIntegral.continuousOn_primitive_interval h_int_uIcc
  have h_cont_Icc : ContinuousOn F (Icc 0 (t + 1)) :=
    ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add h_prim0)).congr
      fun u hu ↦ continuousBranchingPGF_eq_exp_mul_primitive hμ ν hν hs hu.1
  exact (h_cont_Icc.continuousWithinAt ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
      fun x ⟨(hx1 : x < t + 1), (hx2 : 0 ≤ x)⟩ ↦ ⟨hx2, hx1.le⟩⟩)

/-- Kolmogorov backward ODE on $[0, \infty)$:
$\frac{\partial F}{\partial t}(t; s) = \mu\bigl(f(F(t; s)) - F(t; s)\bigr)$. -/
theorem hasDerivWithinAt_continuousBranchingPGF {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ continuousBranchingPGF μ ν t s)
      (μ * (TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν t s) -
        continuousBranchingPGF μ ν t s)) (Ici 0) t := by
  let f := TauCeti.Probability.pgf id ν.toMeasure
  let F : ℝ → ℝ := fun τ ↦ continuousBranchingPGF μ ν τ s
  let g : ℝ → ℝ := fun v ↦ μ * Real.exp (μ * v) * f (F v)
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_continuousBranchingPGF hμ ν hν hs
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul ((continuousOn_pgf_Icc_internal ν).comp hF_cont
      fun τ _ ↦ Icc_subset_Icc (by norm_num) le_rfl
        ⟨continuousBranchingPGF_nonneg μ ν τ hs.1, continuousBranchingPGF_le_one hμ ν τ hs⟩)
  have h_prim_deriv : HasDerivWithinAt (fun τ ↦ ∫ v in (0 : ℝ)..τ, g v) (g t) (Ici 0) t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hasDerivWithinAt_intervalIntegral_Icc_right zero_lt_one (hg_cont.mono
      Icc_subset_Ici_self)
        ⟨le_rfl, zero_lt_one⟩
    · exact (hasDerivAt_intervalIntegral_Icc (by linarith : (0 : ℝ) < t + 1)
        (hg_cont.mono Icc_subset_Ici_self) ⟨ht_pos, by linarith⟩).hasDerivWithinAt
  have h_exp_deriv : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (-μ * τ))
      (-μ * Real.exp (-μ * t)) (Ici 0) t :=
    (((hasDerivAt_id t).const_mul (-μ)).exp.congr_deriv (by simp; ring)).hasDerivWithinAt
  have h_prod_deriv := h_exp_deriv.mul (h_prim_deriv.const_add s)
  have h_deriv_eq :
      (-μ * Real.exp (-μ * t)) * (s + ∫ v in (0 : ℝ)..t, g v) + Real.exp (-μ * t) * g t =
        μ * (f (F t) - F t) := by
    have h1 : (-μ * Real.exp (-μ * t)) * (s + ∫ v in (0 : ℝ)..t, g v) = -μ * F t := by
      dsimp only [F]; rw [continuousBranchingPGF_eq_exp_mul_primitive hμ ν hν hs ht]; ring
    have h2 : Real.exp (-μ * t) * g t = μ * f (F t) := by
      dsimp only [g]
      have hexp : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-μ * t) * (μ * Real.exp (μ * t) * f (F t))
          = μ * (Real.exp (-μ * t) * Real.exp (μ * t)) * f (F t) := by ring
        _ = μ * f (F t) := by rw [hexp, mul_one]
    rw [h1, h2]; ring
  rw [h_deriv_eq] at h_prod_deriv
  have h_eq : ∀ τ ∈ Ici (0 : ℝ), F τ =
      ((fun τ : ℝ ↦ Real.exp (-μ * τ)) * fun x : ℝ ↦ s + ∫ v in (0 : ℝ)..x, g v) τ := by
    intro τ hτ; dsimp only [F]; exact continuousBranchingPGF_eq_exp_mul_primitive hμ ν hν hs hτ
  exact h_prod_deriv.congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono h_eq) (h_eq t ht)

/-- Kolmogorov backward ODE on $(0, \infty)$:
$\frac{\partial F}{\partial t}(t; s) = \mu\bigl(f(F(t; s)) - F(t; s)\bigr)$. -/
theorem hasDerivAt_continuousBranchingPGF {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ continuousBranchingPGF μ ν τ s)
      (μ * (TauCeti.Probability.pgf id ν.toMeasure (continuousBranchingPGF μ ν t s) -
        continuousBranchingPGF μ ν t s)) t :=
  (hasDerivWithinAt_continuousBranchingPGF hμ ν hν (Ioi_subset_Ici_self ht) hs).hasDerivAt
    (Ici_mem_nhds ht)

private lemma abs_pow_sub_pow_le {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (k : ℕ) : |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx; have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    calc |x ^ (k + 1) - y ^ (k + 1)| = |x * (x ^ k - y ^ k) + (x - y) * y ^ k| := by ring_nf
      _ ≤ |x * (x ^ k - y ^ k)| + |(x - y) * y ^ k| := abs_add_le _ _
      _ = |x| * |x ^ k - y ^ k| + |x - y| * |y| ^ k := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 1 * ((k : ℝ) * |x - y|) + |x - y| * 1 ^ k := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private lemma abs_pgf_sub_pgf_le {ν : PMF ℕ} (hν : HasFiniteOffspringMean ν.toMeasure)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |TauCeti.Probability.pgf id ν.toMeasure x - TauCeti.Probability.pgf id ν.toMeasure y| ≤
      offspringMean ν.toMeasure * |x - y| := by
  have hx' := Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) le_rfl hx
  have hy' := Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) le_rfl hy
  have hint_x := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν.toMeasure)
    aemeasurable_id (abs_le.mpr hx')
  have hint_y := TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν.toMeasure)
    aemeasurable_id (abs_le.mpr hy')
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def, ← integral_sub hint_x hint_y]
  calc |∫ k : ℕ, (x ^ k - y ^ k) ∂ν.toMeasure|
      ≤ ∫ k : ℕ, |x ^ k - y ^ k| ∂ν.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ k : ℕ, (k : ℝ) * |x - y| ∂ν.toMeasure := integral_mono (hint_x.sub hint_y).abs
        (hν.integrable_natCast.mul_const _) fun k ↦ abs_pow_sub_pow_le hx' hy' k
    _ = offspringMean ν.toMeasure * |x - y| := by rw [integral_mul_const, offspringMean_def]

/-- Uniqueness of solutions to the Kolmogorov backward ODE on $[0, \infty)$ taking values in
$[0, 1]$, proved via Grönwall's inequality. -/
theorem eq_continuousBranchingPGF_of_hasDerivWithinAt {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ Icc (0 : ℝ) 1)
    (hu_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u
      (μ * (TauCeti.Probability.pgf id ν.toMeasure (u t) - u t)) (Ici 0) t)
    (hu_zero : u 0 = s) {t : ℝ} (ht : 0 ≤ t) :
    u t = continuousBranchingPGF μ ν t s := by
  let f := TauCeti.Probability.pgf id ν.toMeasure
  let F : ℝ → ℝ := fun τ ↦ continuousBranchingPGF μ ν τ s
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_continuousBranchingPGF hμ ν hν hs
  have hF_mem : ∀ τ ∈ Ici (0 : ℝ), F τ ∈ Icc (0 : ℝ) 1 := fun τ _ ↦
    ⟨continuousBranchingPGF_nonneg μ ν τ hs.1, continuousBranchingPGF_le_one hμ ν τ hs⟩
  have hF_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt F (μ * (f (F τ) - F τ)) (Ici 0) τ :=
    fun τ hτ ↦ hasDerivWithinAt_continuousBranchingPGF hμ ν hν hτ hs
  have hdiff_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := μ * (offspringMean ν.toMeasure + 1))
    ((hu_cont.mono Icc_subset_Ici_self).sub (hF_cont.mono Icc_subset_Ici_self))
    (fun τ hτ ↦ ((hu_deriv τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1)).sub
      ((hF_deriv τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1)))
    (by simp [F, hu_zero, continuousBranchingPGF_zero_time hμ ν s])
    (fun τ hτ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show μ * (f (u τ) - u τ) - μ * (f (F τ) - F τ) =
          μ * ((f (u τ) - f (F τ)) - (u τ - F τ)) from by ring, abs_mul, abs_of_pos hμ]
      have h_lip := abs_pgf_sub_pgf_le hν (hu_mem τ hτ.1) (hF_mem τ hτ.1)
      have h_tri : |(f (u τ) - f (F τ)) - (u τ - F τ)| ≤
          (offspringMean ν.toMeasure + 1) * |u τ - F τ| := (abs_sub _ _).trans (by linarith)
      calc μ * |(f (u τ) - f (F τ)) - (u τ - F τ)|
          ≤ μ * ((offspringMean ν.toMeasure + 1) * |u τ - F τ|) :=
            mul_le_mul_of_nonneg_left h_tri hμ.le
        _ = μ * (offspringMean ν.toMeasure + 1) * |u τ - F τ| := by ring)
    t ⟨ht, by linarith⟩
  exact sub_eq_zero.mp hdiff_eq

/-- Semigroup property $F(t_1 + t_2; s) = F(t_1; F(t_2; s))$ for $t_1, t_2 \ge 0$, $s \in [0,
  1]$. -/
theorem continuousBranchingPGF_add {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    continuousBranchingPGF μ ν (t₁ + t₂) s =
      continuousBranchingPGF μ ν t₁ (continuousBranchingPGF μ ν t₂ s) := by
  let s₂ : ℝ := continuousBranchingPGF μ ν t₂ s
  have hs₂ : s₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨continuousBranchingPGF_nonneg μ ν t₂ hs.1, continuousBranchingPGF_le_one hμ ν t₂ hs⟩
  let u : ℝ → ℝ := fun τ ↦ continuousBranchingPGF μ ν (τ + t₂) s
  have hmaps : MapsTo (· + t₂) (Ici 0) (Ici 0) := fun τ hτ ↦ add_nonneg hτ ht₂
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuousOn_continuousBranchingPGF hμ ν hν hs).comp
      (continuousOn_id.add continuousOn_const) hmaps
  have hu_mem : ∀ τ ∈ Ici (0 : ℝ), u τ ∈ Icc (0 : ℝ) 1 := fun τ _ ↦
    ⟨continuousBranchingPGF_nonneg μ ν (τ + t₂) hs.1,
      continuousBranchingPGF_le_one hμ ν (τ + t₂) hs⟩
  have hu_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt u
      (μ * (TauCeti.Probability.pgf id ν.toMeasure (u τ) - u τ)) (Ici 0) τ := fun τ hτ ↦ by
    have h1 := hasDerivWithinAt_continuousBranchingPGF hμ ν hν (hmaps hτ) hs
    have h2 : HasDerivWithinAt (fun x : ℝ ↦ x + t₂) 1 (Ici 0) τ := by
      simpa using (hasDerivWithinAt_id τ (Ici 0)).add_const t₂
    simpa only [Function.comp_def, smul_eq_mul, mul_one] using h1.comp τ h2 hmaps
  exact eq_continuousBranchingPGF_of_hasDerivWithinAt hμ ν hν hs₂ hu_cont hu_mem hu_deriv
    (by simp [u, s₂]) ht₁

end GeneratingFunctionAndODE

/-- Continuity of the offspring generating function $s \mapsto f(s)$ on $[0, 1]$. -/
theorem continuousOn_pmf_pgf_Icc (ν : PMF ℕ) :
    ContinuousOn (TauCeti.Probability.pgf id ν.toMeasure) (Icc (0 : ℝ) 1) :=
  (continuousOn_pgf_Icc_internal ν).mono (Icc_subset_Icc (by norm_num) le_rfl)

/-- Continuity of $s \mapsto F(t; s)$ on $[0, 1]$ for $\mu > 0$ and $t \in \mathbb{R}$. -/
theorem continuousOn_continuousBranchingPGF_arg {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) (t : ℝ) :
    ContinuousOn (fun s ↦ continuousBranchingPGF μ ν t s) (Icc 0 1) := by
  have hprob := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  intro s _
  simp only [ContinuousWithinAt, continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun y ↦
      (measurable_const.pow (measurable_continuousBranchingCount t)).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun y hy ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hy.1]
      exact pow_le_one₀ hy.1 hy.2)
    (integrable_const 1) (Eventually.of_forall fun ω ↦
      ((continuous_pow (continuousBranchingCount t ω)).tendsto s).mono_left nhdsWithin_le_nhds)

end ProbabilityTheory
