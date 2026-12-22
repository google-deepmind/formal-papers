module

public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto

import Mathlib.Analysis.Convex.Slope
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate-Distortion Variational Geometry, Attainment, and Convex Duality

Minimum achievable distortion $D_{\min}(p, d)$, compactness attainment and right-continuity of the
single-letter rate-distortion function $R(p, d, D)$, convex subgradients, the Gibbs dual
free-energy functional $\Phi_\beta(p, d, q) = -\sum_{x} p(x) \log Z_\beta(q, x)$ with its
Kuhn–Tucker simplex characterization and minimax equality
$R(p, d, D) + \beta D = \min_{q} \Phi_\beta(p, d, q)$, Blahut–Arimoto implicit optimality for
$D > D_{\min}(p, d)$, and the explicit symmetric binary rate-distortion formula on `Fin 2`.

## Main declarations

- `InformationTheory.minExpectedDistortion`, `InformationTheory.minExpectedDistortion_def`,
  `InformationTheory.minExpectedDistortion_le_expectedDistortion`,
  `InformationTheory.exists_channel_expectedDistortion_eq_minExpectedDistortion`,
  `InformationTheory.rdFeasibleChannels_nonempty_iff`,
  `InformationTheory.rateDistortion_eq_zero_of_const_le`,
  `InformationTheory.exists_y_rateDistortion_eq_zero`.
- `InformationTheory.exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion`,
  `InformationTheory.isLeast_image_channelMutualInfoNat_rdFeasibleChannels`,
  `InformationTheory.continuousWithinAt_Ici_rateDistortion`,
  `InformationTheory.continuousOn_rateDistortion`,
  `InformationTheory.exists_subgradient_rateDistortion`,
  `InformationTheory.exists_pos_subgradient_rateDistortion`.
- `InformationTheory.rdDual`, `InformationTheory.rdDual_def`,
  `InformationTheory.rdDual_le_rdLagrangian_of_kkt`,
  `InformationTheory.exists_pmf_isMinOn_rdDual`,
  `InformationTheory.exists_pmf_rdDual_eq_iInf_rdLagrangian`,
  `InformationTheory.exists_pmf_rdDual_sub_mul_eq_rateDistortion`,
  `InformationTheory.blahutArimoto_kkt_of_optimal`,
  `InformationTheory.rateDistortion_fin2_uniform_symmetric`.

## References

* Photios A. Stavrou, Yanina Shkel, Marios Kountouris, *Indirect Rate Distortion Functions with
  $f$-Separable Distortion Criterion*, arXiv:2305.10549 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

/-! ### Minimum achievable expected distortion and constant-channel zeroing -/

section MinDistortion

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Minimum achievable single-letter expected distortion
$D_{\min}(p, d) = \sum_{x \in X} p(x)\, \min_{y \in Y} d(x, y)$
for source `p : PMF X` and distortion `d : X → Y → ℝ` on a nonempty finite reproduction alphabet
`Y`. -/
def minExpectedDistortion [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) : ℝ :=
  ∑ x : X, (p x).toReal * Finset.univ.inf' Finset.univ_nonempty (fun y ↦ d x y)

/-- Definitional unfolding of `minExpectedDistortion`. -/
lemma minExpectedDistortion_def [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    minExpectedDistortion p d =
      ∑ x : X, (p x).toReal * Finset.univ.inf' Finset.univ_nonempty (fun y ↦ d x y) := rfl

/-- When `d` is pointwise nonnegative, `0 ≤ minExpectedDistortion p d`. -/
theorem minExpectedDistortion_nonneg [Nonempty Y] (p : PMF X) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ minExpectedDistortion p d :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦ hd x y)

/-- Every discrete channel `W : DiscreteChannel X Y` incurs expected distortion at least
`minExpectedDistortion p d`. -/
theorem minExpectedDistortion_le_expectedDistortion [Nonempty Y] (p : PMF X)
    (W : DiscreteChannel X Y) (d : X → Y → ℝ) :
    minExpectedDistortion p d ≤ expectedDistortion p W d := by
  rw [minExpectedDistortion_def, expectedDistortion_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hrow : Finset.univ.inf' Finset.univ_nonempty (fun y ↦ d x y) ≤
      ∑ y : Y, (W x y).toReal * d x y := by
    calc Finset.univ.inf' Finset.univ_nonempty (fun y ↦ d x y)
        = ∑ y : Y, (W x y).toReal *
            Finset.univ.inf' Finset.univ_nonempty (fun y' ↦ d x y') := by
          rw [← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul]
      _ ≤ ∑ y : Y, (W x y).toReal * d x y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun y' ↦ d x y') (Finset.mem_univ y)) ENNReal.toReal_nonneg
  calc (p x).toReal * Finset.univ.inf' Finset.univ_nonempty (fun y ↦ d x y)
      ≤ (p x).toReal * ∑ y : Y, (W x y).toReal * d x y :=
        mul_le_mul_of_nonneg_left hrow ENNReal.toReal_nonneg
    _ = ∑ y : Y, (p x).toReal * (W x y).toReal * d x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- A deterministic channel picking a minimizer at each `x` attains `minExpectedDistortion p d`. -/
theorem exists_channel_expectedDistortion_eq_minExpectedDistortion [Nonempty Y]
    (p : PMF X) (d : X → Y → ℝ) :
    ∃ W : DiscreteChannel X Y, expectedDistortion p W d = minExpectedDistortion p d := by
  classical
  have hrow : ∀ x : X, ∃ y : Y,
      d x y = Finset.univ.inf' Finset.univ_nonempty (fun y' ↦ d x y') := fun x ↦ by
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y' ↦ d x y')
    exact ⟨y, hy.symm⟩
  choose y₀ hy₀ using hrow
  refine ⟨fun x ↦ PMF.pure (y₀ x), ?_⟩
  rw [expectedDistortion_def, minExpectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (y₀ x)]
  · simp [PMF.pure_apply, hy₀ x]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro hy; exact False.elim (hy (Finset.mem_univ _))

/-- Feasible channel characterization: `(rdFeasibleChannels p d D).Nonempty` iff
`minExpectedDistortion p d ≤ D`. -/
@[simp, grind =]
theorem rdFeasibleChannels_nonempty_iff [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    (rdFeasibleChannels p d D).Nonempty ↔ minExpectedDistortion p d ≤ D := by
  refine ⟨fun ⟨W, hW⟩ ↦ (minExpectedDistortion_le_expectedDistortion p W d).trans hW, fun hD ↦ ?_⟩
  obtain ⟨W, hW⟩ := exists_channel_expectedDistortion_eq_minExpectedDistortion p d
  exact ⟨W, hW.le.trans hD⟩

/-- Constant-channel zeroing: if `y₀ : Y` satisfies `∑ x, (p x).toReal * d x y₀ ≤ D`, then
`rateDistortion p d D = 0`. -/
theorem rateDistortion_eq_zero_of_const_le (p : PMF X) (d : X → Y → ℝ) {D : ℝ} (y₀ : Y)
    (hy₀ : ∑ x : X, (p x).toReal * d x y₀ ≤ D) :
    rateDistortion p d D = 0 := by
  classical
  let Wc : DiscreteChannel X Y := fun _ ↦ PMF.pure y₀
  have hfeas : Wc ∈ rdFeasibleChannels p d D := by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_def]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans_le hy₀
    rw [Finset.sum_eq_single y₀]
    · simp [Wc, PMF.pure_apply]
    · intro y _ hy; simp [Wc, PMF.pure_apply, hy]
    · intro hy; exact False.elim (hy (Finset.mem_univ y₀))
  have hmi : channelMutualInfoNat p Wc = 0 := by
    have hout : channelOutputPMF p Wc = PMF.pure y₀ := PMF.bind_const p (PMF.pure y₀)
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout]
    simp [Wc, pmfShannonEntropyReal_pure]
  refine le_antisymm ?_ (rateDistortion_nonneg ⟨Wc, hfeas⟩)
  exact hmi ▸ rateDistortion_le_of_mem_rdFeasibleChannels hfeas

/-- For sufficiently large distortion budgets `D`, `rateDistortion p d D = 0`. -/
theorem exists_y_rateDistortion_eq_zero [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → rateDistortion p d D = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨∑ x : X, (p x).toReal * d x y₀,
    fun D hD ↦ rateDistortion_eq_zero_of_const_le p d y₀ hD⟩

end MinDistortion

/-! ### Compactness attainment, continuity, and convex subgradients -/

private def channelSimplex (X Y : Type*) [Fintype Y] : Set (X → Y → ℝ) :=
  {w | (∀ x y, 0 ≤ w x y) ∧ ∀ x, ∑ y : Y, w x y = 1}

section ChannelSimplex

variable {X Y : Type*} [Fintype Y]

private lemma isCompact_channelSimplex : IsCompact (channelSimplex X Y) := by
  have hEq : channelSimplex X Y =
      (⋂ x : X, ⋂ y : Y, {w : X → Y → ℝ | 0 ≤ w x y}) ∩
        ⋂ x : X, {w : X → Y → ℝ | ∑ y : Y, w x y = 1} := by
    ext w
    simp [channelSimplex]
  have hClosed : IsClosed (channelSimplex X Y) := by
    rw [hEq]
    refine (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_).inter (isClosed_iInter fun x ↦ ?_)
    · exact isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
    · exact isClosed_eq (by fun_prop) continuous_const
  have hSub : channelSimplex X Y ⊆ Set.Icc (0 : X → Y → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun x y ↦
      (Finset.single_le_sum (fun y' _ ↦ hw0 x y') (Finset.mem_univ y)).trans_eq (hw1 x)⟩
  exact isCompact_Icc.of_isClosed_subset hClosed hSub

private def channelToFun (W : DiscreteChannel X Y) : X → Y → ℝ :=
  fun x y ↦ (W x y).toReal

private lemma channelToFun_mem (W : DiscreteChannel X Y) :
    channelToFun W ∈ channelSimplex X Y :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (W x).sum_toReal_eq_one⟩

private def funToChannel {w : X → Y → ℝ} (hw : w ∈ channelSimplex X Y) : DiscreteChannel X Y :=
  fun x ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw.1 x y, hw.2 x, ENNReal.ofReal_one])

private lemma channelToFun_funToChannel {w : X → Y → ℝ} (hw : w ∈ channelSimplex X Y) :
    channelToFun (funToChannel hw) = w := by
  ext x y
  simp [channelToFun, funToChannel, ENNReal.toReal_ofReal (hw.1 x y)]

end ChannelSimplex

section AttainmentAndContinuity

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def expectedDistFun (p : PMF X) (d : X → Y → ℝ) (w : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal * w x y * d x y

private def mutualInfoFun (p : PMF X) (w : X → Y → ℝ) : ℝ :=
  (∑ y : Y, Real.negMulLog (∑ x : X, (p x).toReal * w x y)) -
    ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y)

private lemma continuous_expectedDistFun (p : PMF X) (d : X → Y → ℝ) :
    Continuous (expectedDistFun p d) :=
  show Continuous (fun w : X → Y → ℝ ↦ ∑ x : X, ∑ y : Y, (p x).toReal * w x y * d x y) by
    fun_prop

private lemma continuous_mutualInfoFun (p : PMF X) : Continuous (mutualInfoFun (Y := Y) p) :=
  show Continuous (fun w : X → Y → ℝ ↦
      (∑ y : Y, Real.negMulLog (∑ x : X, (p x).toReal * w x y)) -
        ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (w x y)) by
    fun_prop

private lemma expectedDistFun_channelToFun (p : PMF X) (d : X → Y → ℝ)
    (W : DiscreteChannel X Y) :
    expectedDistFun p d (channelToFun W) = expectedDistortion p W d := rfl

private lemma mutualInfoFun_channelToFun (p : PMF X) (W : DiscreteChannel X Y) :
    mutualInfoFun p (channelToFun W) = channelMutualInfoNat p W := by
  simp only [mutualInfoFun, channelToFun, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal,
    pmfShannonEntropyReal_def, toReal_channelOutputPMF_apply]

private def rdSimplexFeasible (p : PMF X) (d : X → Y → ℝ) (D : ℝ) : Set (X → Y → ℝ) :=
  channelSimplex X Y ∩ {w | expectedDistFun p d w ≤ D}

private lemma isCompact_rdSimplexFeasible (p : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    IsCompact (rdSimplexFeasible p d D) :=
  isCompact_channelSimplex.inter_right
    (isClosed_le (continuous_expectedDistFun p d) continuous_const)

/-- **Compactness attainment for `rateDistortion`**: whenever `rdFeasibleChannels p d D` is
nonempty, the variational infimum `rateDistortion p d D` is attained by a feasible test channel
`Wopt ∈ rdFeasibleChannels p d D`. -/
theorem exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion
    (p : PMF X) (d : X → Y → ℝ) {D : ℝ} (hne : (rdFeasibleChannels p d D).Nonempty) :
    ∃ Wopt ∈ rdFeasibleChannels p d D, channelMutualInfoNat p Wopt = rateDistortion p d D := by
  obtain ⟨W₀, hW₀⟩ := hne
  have hne_simplex : (rdSimplexFeasible p d D).Nonempty :=
    ⟨channelToFun W₀, channelToFun_mem W₀, hW₀⟩
  obtain ⟨wopt, hwopt_mem, hwopt_min⟩ :=
    (isCompact_rdSimplexFeasible p d D).exists_isMinOn hne_simplex
      (continuous_mutualInfoFun p).continuousOn
  let Wopt := funToChannel hwopt_mem.1
  have hWopt_feas : Wopt ∈ rdFeasibleChannels p d D := by
    rw [mem_rdFeasibleChannels_iff, ← expectedDistFun_channelToFun, channelToFun_funToChannel]
    exact hwopt_mem.2
  refine ⟨Wopt, hWopt_feas, le_antisymm ?_ (rateDistortion_le_of_mem_rdFeasibleChannels hWopt_feas)⟩
  rw [rateDistortion_def]
  refine le_csInf ⟨channelMutualInfoNat p W₀, W₀, hW₀, rfl⟩ ?_
  rintro _ ⟨W, hW, rfl⟩
  rw [← mutualInfoFun_channelToFun, ← mutualInfoFun_channelToFun,
    channelToFun_funToChannel hwopt_mem.1]
  exact hwopt_min ⟨channelToFun_mem W, hW⟩

/-- `rateDistortion p d D` is the least element of
`channelMutualInfoNat p '' rdFeasibleChannels p d D` whenever `rdFeasibleChannels p d D` is
nonempty. -/
theorem isLeast_image_channelMutualInfoNat_rdFeasibleChannels
    (p : PMF X) (d : X → Y → ℝ) {D : ℝ} (hne : (rdFeasibleChannels p d D).Nonempty) :
    IsLeast (channelMutualInfoNat p '' rdFeasibleChannels p d D) (rateDistortion p d D) := by
  obtain ⟨Wopt, hWopt, hEq⟩ :=
    exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion p d hne
  refine ⟨⟨Wopt, hWopt, hEq⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact rateDistortion_le_of_mem_rdFeasibleChannels hW

/-- **Right-continuity of `rateDistortion`**: at every feasible distortion threshold `D` (including
`D = D_min`), `rateDistortion p d` is continuous within `Ici D`. -/
theorem continuousWithinAt_Ici_rateDistortion (p : PMF X) (d : X → Y → ℝ) {D : ℝ}
    (hne : (rdFeasibleChannels p d D).Nonempty) :
    ContinuousWithinAt (rateDistortion p d) (Ici D) D := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra! hnot
  have hseq : ∀ n : ℕ, ∃ D' ∈ Ici D,
      dist D' D < (1 : ℝ) / (n + 1 : ℕ) ∧ ε ≤ dist (rateDistortion p d D') (rateDistortion p d D) :=
    fun n ↦ hnot ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  choose D' hD'_mem hD'_dist hR_dist using hseq
  have hfeas' : ∀ n : ℕ, (rdFeasibleChannels p d (D' n)).Nonempty :=
    fun n ↦ hne.mono (rdFeasibleChannels_mono p d (hD'_mem n))
  have hex : ∀ n : ℕ, ∃ W : DiscreteChannel X Y,
      W ∈ rdFeasibleChannels p d (D' n) ∧ channelMutualInfoNat p W = rateDistortion p d (D' n) :=
    fun n ↦ exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion p d (hfeas' n)
  choose W hW_feas hW_eq using hex
  let w : ℕ → X → Y → ℝ := fun n ↦ channelToFun (W n)
  have hw_mem : ∀ n : ℕ, w n ∈ channelSimplex X Y := fun n ↦ channelToFun_mem (W n)
  obtain ⟨wopt, hwopt_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_channelSimplex.isSeqCompact hw_mem
  have hD'_tend : Tendsto D' atTop (nhds D) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (hD'_dist n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
      hN.le
  have hWopt_dist : expectedDistFun p d wopt ≤ D := by
    have hcont : Tendsto (fun k ↦ expectedDistFun p d (w (φ k))) atTop
        (nhds (expectedDistFun p d wopt)) :=
      (continuous_expectedDistFun p d).continuousAt.tendsto.comp hφ_lim
    refine le_of_tendsto_of_tendsto' hcont (hD'_tend.comp hφ_mono.tendsto_atTop) fun k ↦ ?_
    exact hW_feas (φ k)
  let Wopt := funToChannel hwopt_mem
  have hWopt_feas : Wopt ∈ rdFeasibleChannels p d D := by
    rw [mem_rdFeasibleChannels_iff, ← expectedDistFun_channelToFun, channelToFun_funToChannel]
    exact hWopt_dist
  have hmi_tend : Tendsto (fun k ↦ rateDistortion p d (D' (φ k))) atTop
      (nhds (channelMutualInfoNat p Wopt)) := by
    have hcon : (fun k ↦ rateDistortion p d (D' (φ k))) =
        (fun k ↦ mutualInfoFun p (w (φ k))) := by
      funext k
      rw [← hW_eq (φ k), ← mutualInfoFun_channelToFun]
    rw [hcon, ← mutualInfoFun_channelToFun, channelToFun_funToChannel]
    exact (continuous_mutualInfoFun p).continuousAt.tendsto.comp hφ_lim
  have hR_le : ∀ k, rateDistortion p d (D' (φ k)) ≤ rateDistortion p d D :=
    fun k ↦ rateDistortion_anti p d hne (hD'_mem (φ k))
  have hlim_le : channelMutualInfoNat p Wopt ≤ rateDistortion p d D :=
    le_of_tendsto hmi_tend (Eventually.of_forall hR_le)
  have hR_eq : channelMutualInfoNat p Wopt = rateDistortion p d D :=
    le_antisymm hlim_le (rateDistortion_le_of_mem_rdFeasibleChannels hWopt_feas)
  rw [hR_eq, Metric.tendsto_atTop] at hmi_tend
  obtain ⟨K, hK⟩ := hmi_tend ε hε
  exact (hR_dist (φ K)).not_gt (hK K le_rfl)

/-- **Continuity of `rateDistortion` on its full feasible domain**
`Ici (minExpectedDistortion p d)`, including the left endpoint `minExpectedDistortion p d`. -/
theorem continuousOn_rateDistortion [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) :
    ContinuousOn (rateDistortion p d) (Ici (minExpectedDistortion p d)) := by
  have hconv : ConvexOn ℝ (Ici (minExpectedDistortion p d)) (rateDistortion p d) := by
    simpa [Set.Ici_def, rdFeasibleChannels_nonempty_iff] using convexOn_rateDistortion p d
  have hopen : ContinuousOn (rateDistortion p d) (Ioi (minExpectedDistortion p d)) := by
    have hcont := hconv.continuousOn_interior
    rwa [interior_Ici] at hcont
  intro x hx
  rcases eq_or_lt_of_le (show minExpectedDistortion p d ≤ x from hx) with rfl | hx_lt
  · exact continuousWithinAt_Ici_rateDistortion p d
      ((rdFeasibleChannels_nonempty_iff p d _).mpr le_rfl)
  · exact (hopen.continuousAt (isOpen_Ioi.mem_nhds hx_lt)).continuousWithinAt

/-- **Convex subgradient existence**: for every interior feasible threshold
`D > minExpectedDistortion p d`, there exists a nonnegative inverse-temperature slope `β ≥ 0`
supporting `rateDistortion p d` at `D`. -/
theorem exists_subgradient_rateDistortion [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    {D : ℝ} (hD : minExpectedDistortion p d < D) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ D' : ℝ, minExpectedDistortion p d ≤ D' →
      rateDistortion p d D + β * D ≤ rateDistortion p d D' + β * D' := by
  set D₀ := minExpectedDistortion p d
  have hconv : ConvexOn ℝ (Ici D₀) (rateDistortion p d) := by
    simpa [D₀, Set.Ici_def, rdFeasibleChannels_nonempty_iff] using convexOn_rateDistortion p d
  let S : Set ℝ := (fun x : ℝ ↦ (rateDistortion p d x - rateDistortion p d D) / (x - D)) ''
    Ico D₀ D
  have hS_ne : S.Nonempty := ⟨_, D₀, ⟨le_rfl, hD⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(rateDistortion p d (D + 1) - rateDistortion p d D) / ((D + 1) - D), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hslope := hconv.slope_mono_adjacent (show x ∈ Ici D₀ from hx.1)
      (show D + 1 ∈ Ici D₀ from (hD.le.trans (by linarith))) hx.2 (by linarith)
    have hxeq : (rateDistortion p d x - rateDistortion p d D) / (x - D) =
        (rateDistortion p d D - rateDistortion p d x) / (D - x) := by
      have hxne : x - D ≠ 0 := sub_ne_zero.mpr hx.2.ne
      have hDxne : D - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
      field_simp [hxne, hDxne]
      ring
    rw [hxeq]
    exact hslope
  let m : ℝ := sSup S
  have hm_nonpos : m ≤ 0 := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hanti : rateDistortion p d D ≤ rateDistortion p d x :=
      rateDistortion_anti p d ((rdFeasibleChannels_nonempty_iff p d x).mpr hx.1) hx.2.le
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hanti) (sub_neg.mpr hx.2).le
  refine ⟨-m, neg_nonneg.mpr hm_nonpos, fun D' hD' ↦ ?_⟩
  rcases lt_trichotomy D' D with hlt | rfl | hgt
  · have hmem : (rateDistortion p d D' - rateDistortion p d D) / (D' - D) ∈ S :=
      ⟨D', ⟨hD', hlt⟩, rfl⟩
    have hle := le_csSup hS_bdd hmem
    have hmul := mul_le_mul_of_nonpos_right hle (sub_neg.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne)] at hmul
    linarith
  · linarith
  · have hslope_le : m ≤ (rateDistortion p d D' - rateDistortion p d D) / (D' - D) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hslope := hconv.slope_mono_adjacent (show x ∈ Ici D₀ from hx.1)
        (show D' ∈ Ici D₀ from hD') hx.2 hgt
      have hxeq : (rateDistortion p d x - rateDistortion p d D) / (x - D) =
          (rateDistortion p d D - rateDistortion p d x) / (D - x) := by
        have hxne : x - D ≠ 0 := sub_ne_zero.mpr hx.2.ne
        have hDxne : D - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
        field_simp [hxne, hDxne]
        ring
      rw [hxeq]
      exact hslope
    have hmul := mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul
    linarith

/-- Whenever `minExpectedDistortion p d < D` and `0 < rateDistortion p d D`, the supporting
subgradient slope satisfies `0 < β`. -/
theorem exists_pos_subgradient_rateDistortion [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    {D : ℝ} (hD : minExpectedDistortion p d < D) (hR : 0 < rateDistortion p d D) :
    ∃ β : ℝ, 0 < β ∧ ∀ D' : ℝ, minExpectedDistortion p d ≤ D' →
      rateDistortion p d D + β * D ≤ rateDistortion p d D' + β * D' := by
  obtain ⟨β, hβ0, hsub⟩ := exists_subgradient_rateDistortion p d hD
  refine ⟨β, lt_of_le_of_ne hβ0 (fun h0 ↦ ?_), hsub⟩
  obtain ⟨D₀, hD₀⟩ := exists_y_rateDistortion_eq_zero p d
  let D' := max D D₀
  have hD'_min : minExpectedDistortion p d ≤ D' := hD.le.trans (le_max_left D D₀)
  have hR' : rateDistortion p d D' = 0 := hD₀ D' (le_max_right D D₀)
  have hle := hsub D' hD'_min
  rw [← h0, zero_mul, zero_mul, add_zero, add_zero, hR'] at hle
  linarith

end AttainmentAndContinuity

/-! ### Gibbs dual functional, Kuhn–Tucker optimality, and strong duality -/

private def pmfSimplex (Y : Type*) [Fintype Y] : Set (Y → ℝ) :=
  {v | (∀ y, 0 ≤ v y) ∧ ∑ y : Y, v y = 1}

section ConvexDuality

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Dual Gibbs free-energy functional
$\Phi_\beta(p, d, q) = -\sum_{x \in X} p(x) \log Z_\beta(q, x)$
over auxiliary reproduction distributions `q : PMF Y`. -/
def rdDual (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) : ℝ :=
  -∑ x : X, (p x).toReal * Real.log (baPartitionFn d β q x)

/-- Definitional unfolding of `rdDual`. -/
lemma rdDual_def (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    rdDual p d β q = -∑ x : X, (p x).toReal * Real.log (baPartitionFn d β q x) := rfl

/-- Evaluating `baObjective p d β (baChannelStep d β q) q` equals `rdDual p d β q`. -/
@[simp, grind =]
theorem baObjective_baChannelStep_eq_rdDual (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    baObjective p d β (baChannelStep d β q) q = rdDual p d β q :=
  baObjective_baChannelStep_eq p d β q

/-- **Support-free dual weak duality via KKT inequality**: if `q : PMF Y` satisfies the dual KKT
bound `∀ y, ∑ x, (p x).toReal * exp(-β d x y) / baPartitionFn d β q x ≤ 1`, then
`rdDual p d β q ≤ rdLagrangian p d β W` for every discrete channel `W : DiscreteChannel X Y`. -/
theorem rdDual_le_rdLagrangian_of_kkt (p : PMF X) (d : X → Y → ℝ) (β : ℝ) {q : PMF Y}
    (hkkt : ∀ y : Y,
      ∑ x : X, (p x).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x ≤ 1)
    (W : DiscreteChannel X Y) :
    rdDual p d β q ≤ rdLagrangian p d β W := by
  let a : X × Y → ℝ := fun z ↦ (p z.1).toReal * (W z.1 z.2).toReal
  let b : X × Y → ℝ := fun z ↦
    (p z.1).toReal * (channelOutputPMF p W z.2).toReal * Real.exp (-β * d z.1 z.2) /
      baPartitionFn d β q z.1
  have ha0 : ∀ z, 0 ≤ a z := fun z ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hb0 : ∀ z, 0 ≤ b z := fun z ↦ by
    dsimp [b]
    exact div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Real.exp_pos _).le) (baPartitionFn_pos d β q z.1).le
  have hsum_a : ∑ z : X × Y, a z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [a, ← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one, p.sum_toReal_eq_one]
  have hsum_b : ∑ z : X × Y, b z ≤ 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ y : Y, ∑ x : X, b (x, y)
        = ∑ y : Y, (channelOutputPMF p W y).toReal *
            ∑ x : X, (p x).toReal * Real.exp (-β * d x y) / baPartitionFn d β q x := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [b]
          ring
      _ ≤ ∑ y : Y, (channelOutputPMF p W y).toReal * 1 :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hkkt y) ENNReal.toReal_nonneg
      _ = 1 := by simp [(channelOutputPMF p W).sum_toReal_eq_one]
  have hsupp : ∀ z : X × Y, b z = 0 → a z = 0 := fun ⟨x, y⟩ hbz ↦ by
    dsimp [a, b] at hbz ⊢
    by_cases hpx : (p x).toReal = 0
    · simp [hpx]
    · by_cases hwy : (W x y).toReal = 0
      · simp [hwy]
      · have hm_pos : 0 < (channelOutputPMF p W y).toReal := by
          rw [toReal_channelOutputPMF_apply]
          have hp_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
          have hw_pos : 0 < (W x y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hwy)
          exact lt_of_lt_of_le (mul_pos hp_pos hw_pos)
            (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (W x' y).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x))
        exfalso
        have hpos : 0 < (p x).toReal * (channelOutputPMF p W y).toReal *
            Real.exp (-β * d x y) / baPartitionFn d β q x :=
          div_pos (mul_pos (mul_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)) hm_pos)
            (Real.exp_pos _)) (baPartitionFn_pos d β q x)
        exact hpos.ne' hbz
  have hkl := discreteKLDiv_nonneg_of_sum_le ha0 hb0 (hsum_b.trans_eq hsum_a.symm) hsupp
  have hkl_eq : discreteKLDiv a b = rdLagrangian p d β W - rdDual p d β q := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, rdLagrangian_def, channelMutualInfoNat_def,
      expectedDistortion_def, rdDual_def, sub_neg_eq_add]
    have hZ_sum : ∑ x : X, (p x).toReal * Real.log (baPartitionFn d β q x) =
        ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal * Real.log (baPartitionFn d β q x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]
    rw [hZ_sum, Finset.mul_sum (a := β)]
    simp_rw [Finset.mul_sum (a := β)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hpw : (p x).toReal * (W x y).toReal = 0
    · simp [a, hpw]
    · have hpx_pos : 0 < (p x).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (left_ne_zero_of_mul hpw))
      have hwy_pos : 0 < (W x y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (right_ne_zero_of_mul hpw))
      have hm_pos : 0 < (channelOutputPMF p W y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le (mul_pos hpx_pos hwy_pos)
          (Finset.single_le_sum (f := fun x' ↦ (p x').toReal * (W x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x))
      have hZ_pos : 0 < baPartitionFn d β q x := baPartitionFn_pos d β q x
      have hdiv : a (x, y) / b (x, y) =
          (W x y).toReal / (channelOutputPMF p W y).toReal *
            Real.exp (β * d x y) * baPartitionFn d β q x := by
        dsimp [a, b]
        rw [neg_mul, Real.exp_neg]
        field_simp [hpx_pos.ne', hm_pos.ne', hZ_pos.ne']
      rw [hdiv, Real.log_mul (mul_pos (div_pos hwy_pos hm_pos) (Real.exp_pos _)).ne' hZ_pos.ne',
        Real.log_mul (div_pos hwy_pos hm_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp [a]
      ring
  linarith

private lemma isCompact_pmfSimplex : IsCompact (pmfSimplex Y) := by
  have hEq : pmfSimplex Y =
      (⋂ y : Y, {v : Y → ℝ | 0 ≤ v y}) ∩ {v : Y → ℝ | ∑ y : Y, v y = 1} := by
    ext v; simp [pmfSimplex]
  have hClosed : IsClosed (pmfSimplex Y) := by
    rw [hEq]
    exact (isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hSub : pmfSimplex Y ⊆ Set.Icc (0 : Y → ℝ) 1 := fun v ⟨hv0, hv1⟩ ↦
    ⟨hv0, fun y ↦ (Finset.single_le_sum (fun y' _ ↦ hv0 y') (Finset.mem_univ y)).trans_eq hv1⟩
  exact isCompact_Icc.of_isClosed_subset hClosed hSub

private def rdDualFun (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (v : Y → ℝ) : ℝ :=
  -∑ x : X, (p x).toReal * Real.log (∑ y : Y, v y * Real.exp (-β * d x y))

private lemma rdDualFun_apply_pmf (p : PMF X) (d : X → Y → ℝ) (β : ℝ) (q : PMF Y) :
    rdDualFun p d β (fun y ↦ (q y).toReal) = rdDual p d β q := rfl

private lemma continuousOn_finset_sum {α Y : Type*} {s : Set (Y → ℝ)} (t : Finset α)
    (F : α → (Y → ℝ) → ℝ) (hF : ∀ a ∈ t, ContinuousOn (F a) s) :
    ContinuousOn (fun v ↦ ∑ a ∈ t, F a v) s := by
  classical
  induction t using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_rdDualFun (p : PMF X) (d : X → Y → ℝ) (β : ℝ) :
    ContinuousOn (rdDualFun p d β) (pmfSimplex Y) := by
  unfold rdDualFun
  refine ContinuousOn.neg (continuousOn_finset_sum Finset.univ
    (fun x v ↦ (p x).toReal * Real.log (∑ y : Y, v y * Real.exp (-β * d x y)))
    fun x _ ↦ ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun v hv ↦ ?_))
  · refine continuousOn_finset_sum Finset.univ (fun y v ↦ v y * Real.exp (-β * d x y))
      fun y _ ↦ ((continuous_apply y).mul continuous_const).continuousOn
  · have hex : ∃ y₀ : Y, 0 < v y₀ := by
      by_contra hall
      push Not at hall
      have hsum := Finset.sum_nonpos (s := Finset.univ) fun y _ ↦ hall y
      linarith [hv.2]
    obtain ⟨y₀, hy₀⟩ := hex
    have hpos : 0 < ∑ y : Y, v y * Real.exp (-β * d x y) :=
      lt_of_lt_of_le (mul_pos hy₀ (Real.exp_pos _))
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hv.1 y) (Real.exp_pos _).le)
          (Finset.mem_univ y₀))
    exact hpos.ne'

/-- Existence of a minimizer `qopt : PMF Y` of `rdDual p d β` over `PMF Y`. -/
theorem exists_pmf_isMinOn_rdDual [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) (β : ℝ) :
    ∃ qopt : PMF Y, ∀ q : PMF Y, rdDual p d β qopt ≤ rdDual p d β q := by
  let q₀ : PMF Y := PMF.uniformFintype Y
  have hne : (pmfSimplex Y).Nonempty := ⟨fun y ↦ (q₀ y).toReal,
    fun _ ↦ ENNReal.toReal_nonneg, q₀.sum_toReal_eq_one⟩
  obtain ⟨vopt, hvopt_mem, hvopt_min⟩ :=
    isCompact_pmfSimplex.exists_isMinOn hne (continuousOn_rdDualFun p d β)
  let qopt : PMF Y := PMF.ofFintype (fun y ↦ ENNReal.ofReal (vopt y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hvopt_mem.1 y, hvopt_mem.2, ENNReal.ofReal_one])
  have hqopt : (fun y ↦ (qopt y).toReal) = vopt := by
    funext y; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hvopt_mem.1 y)]
  refine ⟨qopt, fun q ↦ ?_⟩
  rw [← rdDualFun_apply_pmf, ← rdDualFun_apply_pmf, hqopt]
  exact hvopt_min ⟨fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩

/-- **Minimax Lagrange duality**: for any `[Nonempty Y]`, there exists `qopt : PMF Y` satisfying
the dual KKT condition and achieving
`rdLagrangian p d β (baChannelStep d β qopt) = rdDual p d β qopt = inf_W rdLagrangian p d β W`. -/
theorem exists_pmf_rdDual_eq_iInf_rdLagrangian [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    (β : ℝ) :
    ∃ qopt : PMF Y,
      (∀ y : Y, ∑ x : X, (p x).toReal * Real.exp (-β * d x y) / baPartitionFn d β qopt x ≤ 1) ∧
      (∀ W : DiscreteChannel X Y, rdDual p d β qopt ≤ rdLagrangian p d β W) ∧
      rdLagrangian p d β (baChannelStep d β qopt) = rdDual p d β qopt := by
  classical
  obtain ⟨qopt, hqopt_min⟩ := exists_pmf_isMinOn_rdDual p d β
  have hkkt : ∀ y : Y,
      ∑ x : X, (p x).toReal * Real.exp (-β * d x y) / baPartitionFn d β qopt x ≤ 1 := by
    intro y
    let Z : X → ℝ := fun x ↦ baPartitionFn d β qopt x
    let E : X → ℝ := fun x ↦ Real.exp (-β * d x y)
    let φ : ℝ → ℝ := fun t ↦ -∑ x : X, (p x).toReal * Real.log ((1 - t) * Z x + t * E x)
    have hZ_pos : ∀ x : X, 0 < Z x := fun x ↦ baPartitionFn_pos d β qopt x
    have hderiv_each : ∀ x : X,
        HasDerivAt (fun t : ℝ ↦ (p x).toReal * Real.log ((1 - t) * Z x + t * E x))
          ((p x).toReal * ((E x - Z x) / Z x)) 0 := fun x ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * Z x + t * E x) (E x - Z x) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Z x) (-Z x) 0 := by
          simpa using ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (Z x)
        have h2 : HasDerivAt (fun t : ℝ ↦ t * E x) (E x) 0 := by
          simpa using (hasDerivAt_id 0).mul_const (E x)
        convert h1.add h2 using 1
        ring
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) * Z x + t * E x))
          ((E x - Z x) / Z x) 0 := by
        simpa [Z] using hlin.log (by simp [(hZ_pos x).ne'])
      exact hlog.const_mul (p x).toReal
    have hderiv : HasDerivAt φ
        (1 - ∑ x : X, (p x).toReal * E x / Z x) 0 := by
      have hsum : HasDerivAt
          (fun t ↦ ∑ x : X, (p x).toReal * Real.log ((1 - t) * Z x + t * E x))
          (∑ x : X, (p x).toReal * ((E x - Z x) / Z x)) 0 :=
        HasDerivAt.fun_sum fun x _ ↦ hderiv_each x
      have hval : -(∑ x : X, (p x).toReal * ((E x - Z x) / Z x)) =
          1 - ∑ x : X, (p x).toReal * E x / Z x := by
        have h1 : ∑ x : X, (p x).toReal * ((E x - Z x) / Z x) =
            (∑ x : X, (p x).toReal * E x / Z x) - 1 := by
          have hterm : ∀ x : X,
              (p x).toReal * ((E x - Z x) / Z x) = (p x).toReal * E x / Z x - (p x).toReal :=
            fun x ↦ by have hne := (hZ_pos x).ne'; field_simp [hne]
          simp_rw [hterm, Finset.sum_sub_distrib, p.sum_toReal_eq_one]
        linarith
      rw [← hval]
      exact hsum.neg
    have hnonneg_t : ∀ t ∈ Icc (0 : ℝ) 1, φ 0 ≤ φ t := fun t ht ↦ by
      let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht.2⟩
      let b : ℝ≥0 := ⟨t, ht.1⟩
      have hab : a + b = 1 := NNReal.eq (by change (1 - t) + t = 1; ring)
      have ha_coe : (a : ℝ) = 1 - t := rfl
      have hb_coe : (b : ℝ) = t := rfl
      let qt : PMF Y := qopt.mix hab (PMF.pure y)
      have hZ_qt : ∀ x : X, baPartitionFn d β qt x = (1 - t) * Z x + t * E x := fun x ↦ by
        have hmix : ∀ y' : Y, (qt y').toReal =
            (1 - t) * (qopt y').toReal + t * ((PMF.pure y) y').toReal := fun y' ↦ by
          change (qopt.mix hab (PMF.pure y) y').toReal = _
          rw [PMF.mix_apply, ENNReal.toReal_add
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (qopt.apply_ne_top y'))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure y).apply_ne_top y')),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
            ha_coe, hb_coe]
        rw [baPartitionFn_def]
        simp_rw [hmix, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdir : ∑ y' : Y, ((PMF.pure y) y').toReal * Real.exp (-β * d x y') = E x := by
          rw [Finset.sum_eq_single y]
          · simp [PMF.pure_apply, E]
          · intro y' _ hy'; simp [PMF.pure_apply, hy']
          · intro hy; exact False.elim (hy (Finset.mem_univ y))
        rw [hdir, ← baPartitionFn_def]
      have hphi0 : φ 0 = rdDual p d β qopt := by simp [φ, rdDual_def, Z]
      have hphit : φ t = rdDual p d β qt := by simp [φ, rdDual_def, hZ_qt]
      rw [hphi0, hphit]
      exact hqopt_min qt
    have hderiv_nn : 0 ≤ 1 - ∑ x : X, (p x).toReal * E x / Z x := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp [one_div]
      have ht_tend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨h0, Eventually.of_forall fun n ↦
            (inv_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℕ))).ne'⟩
      have hcomp := hderiv.tendsto_slope_zero.comp ht_tend
      refine ge_of_tendsto hcomp (Eventually.of_forall fun n ↦ ?_)
      have htn : ((n + 1 : ℕ) : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
        exact_mod_cast Nat.succ_pos n
      dsimp only [Function.comp_def]
      rw [smul_eq_mul, zero_add, inv_inv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hnonneg_t _ htn))
    dsimp [E, Z] at hderiv_nn
    linarith
  have hlower : ∀ W : DiscreteChannel X Y, rdDual p d β qopt ≤ rdLagrangian p d β W :=
    rdDual_le_rdLagrangian_of_kkt p d β hkkt
  let Wopt := baChannelStep d β qopt
  have hsupp : ∀ y : Y, channelOutputPMF p Wopt y ≠ 0 → qopt y ≠ 0 := fun y hy ↦ by
    have hmem : y ∈ (channelOutputPMF p Wopt).support :=
      ((channelOutputPMF p Wopt).mem_support_iff y).2 hy
    rwa [support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
  have hupper : rdLagrangian p d β Wopt ≤ rdDual p d β qopt := by
    calc rdLagrangian p d β Wopt
        ≤ baObjective p d β Wopt qopt := rdLagrangian_le_baObjective p d β Wopt qopt hsupp
      _ = rdDual p d β qopt := baObjective_baChannelStep_eq_rdDual p d β qopt
  exact ⟨qopt, hkkt, hlower, le_antisymm hupper (hlower Wopt)⟩

/-- **Duality for interior thresholds**: whenever `minExpectedDistortion p d < D`, there exist
`β ≥ 0` and `qopt : PMF Y` satisfying the KKT condition and
`rateDistortion p d D = rdDual p d β qopt - β * D`. -/
theorem exists_pmf_rdDual_sub_mul_eq_rateDistortion [Nonempty Y] (p : PMF X) (d : X → Y → ℝ)
    {D : ℝ} (hD : minExpectedDistortion p d < D) :
    ∃ (β : ℝ) (qopt : PMF Y), 0 ≤ β ∧
      (∀ y : Y, ∑ x : X, (p x).toReal * Real.exp (-β * d x y) / baPartitionFn d β qopt x ≤ 1) ∧
      rateDistortion p d D = rdDual p d β qopt - β * D := by
  obtain ⟨β, hβ0, hsub⟩ := exists_subgradient_rateDistortion p d hD
  obtain ⟨qopt, hkkt, hlower, hach⟩ := exists_pmf_rdDual_eq_iInf_rdLagrangian p d β
  have hfeas : (rdFeasibleChannels p d D).Nonempty :=
    (rdFeasibleChannels_nonempty_iff p d D).mpr hD.le
  obtain ⟨Wopt, hWopt_mem, hWopt_eq⟩ :=
    exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion p d hfeas
  have hle1 : rdDual p d β qopt ≤ rateDistortion p d D + β * D := by
    calc rdDual p d β qopt
        ≤ rdLagrangian p d β Wopt := hlower Wopt
      _ ≤ channelMutualInfoNat p Wopt + β * D :=
          rdLagrangian_le_add_mul_of_mem_rdFeasibleChannels p d hβ0 hWopt_mem
      _ = rateDistortion p d D + β * D := by rw [hWopt_eq]
  have hle2 : rateDistortion p d D + β * D ≤ rdDual p d β qopt := by
    let Wstep := baChannelStep d β qopt
    have hD'_min : minExpectedDistortion p d ≤ expectedDistortion p Wstep d :=
      minExpectedDistortion_le_expectedDistortion p Wstep d
    calc rateDistortion p d D + β * D
        ≤ rateDistortion p d (expectedDistortion p Wstep d) +
            β * expectedDistortion p Wstep d := hsub _ hD'_min
      _ ≤ rdLagrangian p d β Wstep :=
          rateDistortion_expectedDistortion_add_mul_le_rdLagrangian p d β Wstep
      _ = rdDual p d β qopt := hach
  exact ⟨β, qopt, hβ0, hkkt, by linarith⟩

private lemma discreteKLDiv_pmf_eq_zero_iff {u v : PMF Y}
    (hsupp : ∀ y : Y, u y ≠ 0 → v y ≠ 0) :
    discreteKLDiv (fun y ↦ (u y).toReal) (fun y ↦ (v y).toReal) = 0 ↔ u = v := by
  refine ⟨fun hkl ↦ PMF.ext fun y ↦ ?_, fun h ↦ by subst h; simp⟩
  have hterm_nn : ∀ y' : Y,
      0 ≤ (u y').toReal * Real.log ((u y').toReal / (v y').toReal) -
        ((u y').toReal - (v y').toReal) := fun y' ↦ by
    by_cases huy' : u y' = 0
    · simp [huy', ENNReal.toReal_nonneg]
    · have hv_pos : 0 < (v y').toReal := ENNReal.toReal_pos (hsupp y' huy') (v.apply_ne_top y')
      have hu_nn : 0 ≤ (u y').toReal := ENNReal.toReal_nonneg
      have hkf := mul_nonneg hv_pos.le (klFun_nonneg (div_nonneg hu_nn hv_pos.le))
      rw [klFun_apply] at hkf
      have hid : (v y').toReal * ((u y').toReal / (v y').toReal *
          Real.log ((u y').toReal / (v y').toReal) + 1 - (u y').toReal / (v y').toReal) =
          (u y').toReal * Real.log ((u y').toReal / (v y').toReal) -
            ((u y').toReal - (v y').toReal) := by
        field_simp [hv_pos.ne']
        ring
      linarith
  have hsum0 : ∑ y' : Y, ((u y').toReal * Real.log ((u y').toReal / (v y').toReal) -
      ((u y').toReal - (v y').toReal)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum, hkl,
      u.sum_toReal_eq_one, v.sum_toReal_eq_one]
    ring
  have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hterm_nn y').mp hsum0 y
    (Finset.mem_univ y)
  have htoReal : (u y).toReal = (v y).toReal := by
    by_cases hvy : v y = 0
    · have huy : u y = 0 := by
        by_contra hne
        exact hsupp y hne hvy
      simp [huy, hvy]
    · have hv_pos : 0 < (v y).toReal := ENNReal.toReal_pos hvy (v.apply_ne_top y)
      have hu_nn : 0 ≤ (u y).toReal := ENNReal.toReal_nonneg
      have hid : (v y).toReal * klFun ((u y).toReal / (v y).toReal) = 0 := by
        rw [klFun_apply]
        have heq : (v y).toReal * ((u y).toReal / (v y).toReal *
            Real.log ((u y).toReal / (v y).toReal) + 1 - (u y).toReal / (v y).toReal) =
            (u y).toReal * Real.log ((u y).toReal / (v y).toReal) -
              ((u y).toReal - (v y).toReal) := by
          field_simp [hv_pos.ne']
          ring
        linarith
      have hkf0 : klFun ((u y).toReal / (v y).toReal) = 0 :=
        (mul_eq_zero.mp hid).resolve_left hv_pos.ne'
      have hdiv1 := (klFun_eq_zero_iff (div_nonneg hu_nn hv_pos.le)).mp hkf0
      exact (div_eq_one_iff_eq hv_pos.ne').mp hdiv1
  exact (ENNReal.toReal_eq_toReal_iff' (u.apply_ne_top y) (v.apply_ne_top y)).mp htoReal

/-- **Blahut–Arimoto KKT optimality characterization**: whenever `minExpectedDistortion p d < D`
and `0 < rateDistortion p d D`, for any optimal test channel `Wopt ∈ rdFeasibleChannels p d D`
achieving `channelMutualInfoNat p Wopt = rateDistortion p d D`, there exists a strictly negative
Lagrange multiplier `s < 0` such that on `p.support`, `Wopt` is the Gibbs tilted channel of its own
output marginal `qopt = channelOutputPMF p Wopt`, and
`rateDistortion p d D = s * D - ∑ x, (p x).toReal * Real.log (∑ y, (qopt y).toReal * exp ...)`.
-/
theorem blahutArimoto_kkt_of_optimal [Nonempty Y] (p : PMF X) (d : X → Y → ℝ) {D : ℝ}
    (hD : minExpectedDistortion p d < D) (hR : 0 < rateDistortion p d D)
    {Wopt : DiscreteChannel X Y} (hWopt_mem : Wopt ∈ rdFeasibleChannels p d D)
    (hWopt_opt : channelMutualInfoNat p Wopt = rateDistortion p d D) :
    ∃ s : ℝ, s < 0 ∧
      (∀ x : X, p x ≠ 0 → ∀ y : Y,
        (Wopt x y).toReal = (channelOutputPMF p Wopt y).toReal * Real.exp (s * d x y) /
          ∑ y' : Y, (channelOutputPMF p Wopt y').toReal * Real.exp (s * d x y')) ∧
      rateDistortion p d D = s * D -
        ∑ x : X, (p x).toReal *
          Real.log (∑ y' : Y, (channelOutputPMF p Wopt y').toReal * Real.exp (s * d x y')) := by
  obtain ⟨β, hβ_pos, hsub⟩ := exists_pos_subgradient_rateDistortion p d hD hR
  let qopt := channelOutputPMF p Wopt
  let W' := baChannelStep d β qopt
  have hstep_ge : rateDistortion p d D + β * D ≤ rdLagrangian p d β W' := by
    have hD'_min : minExpectedDistortion p d ≤ expectedDistortion p W' d :=
      minExpectedDistortion_le_expectedDistortion p W' d
    exact (hsub _ hD'_min).trans
      (rateDistortion_expectedDistortion_add_mul_le_rdLagrangian p d β W')
  have hWopt_le : rdLagrangian p d β Wopt ≤ rateDistortion p d D + β * D := by
    rw [← hWopt_opt]
    exact rdLagrangian_le_add_mul_of_mem_rdFeasibleChannels p d hβ_pos.le hWopt_mem
  have hdrop : rdLagrangian p d β Wopt - rdLagrangian p d β W' =
      discreteKLDiv (fun y ↦ (channelOutputPMF p W' y).toReal) (fun y ↦ (qopt y).toReal) +
        ∑ x : X, (p x).toReal *
          discreteKLDiv (fun y ↦ (Wopt x y).toReal) (fun y ↦ (W' x y).toReal) :=
    rdLagrangian_sub_baChannelStep_baMarginalStep_eq p d β Wopt
  have hdrop_nonpos : rdLagrangian p d β Wopt - rdLagrangian p d β W' ≤ 0 := by linarith
  have hkl_nn₁ : 0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF p W' y).toReal)
      (fun y ↦ (qopt y).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (channelOutputPMF p W').sum_toReal_eq_one qopt.sum_toReal_eq_one fun y hq0 ↦ ?_
    have hqy0 : qopt y = 0 :=
      ((ENNReal.toReal_eq_zero_iff (qopt y)).1 hq0).resolve_right (qopt.apply_ne_top y)
    have hm0 : channelOutputPMF p W' y = 0 := by
      by_contra hne
      have hmem : y ∈ (channelOutputPMF p W').support :=
        ((channelOutputPMF p W').mem_support_iff y).2 hne
      rw [support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
      exact hmem hqy0
    simp [hm0]
  have hkl_nn₂ : ∀ x : X, p x ≠ 0 →
      0 ≤ discreteKLDiv (fun y ↦ (Wopt x y).toReal) (fun y ↦ (W' x y).toReal) := fun x hpx ↦ by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (Wopt x).sum_toReal_eq_one (W' x).sum_toReal_eq_one fun y hw0 ↦ ?_
    have hw'0 : W' x y = 0 :=
      ((ENNReal.toReal_eq_zero_iff (W' x y)).1 hw0).resolve_right ((W' x).apply_ne_top y)
    have hqy0 : qopt y = 0 := by
      by_contra hne
      have hmem : y ∈ (W' x).support := by
        rw [support_baChannelStep_eq_support, PMF.mem_support_iff]
        exact hne
      exact hmem hw'0
    have hwx0 : Wopt x y = 0 := by
      by_contra hwy
      have hmem : y ∈ qopt.support := by
        dsimp only [qopt]
        rw [channelOutputPMF_def, PMF.mem_support_bind_iff]
        exact ⟨x, (p.mem_support_iff x).2 hpx, (Wopt x).mem_support_iff y |>.2 hwy⟩
      exact hmem hqy0
    simp [hwx0]
  have hsum_nn : 0 ≤ ∑ x : X, (p x).toReal *
      discreteKLDiv (fun y ↦ (Wopt x y).toReal) (fun y ↦ (W' x y).toReal) := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · exact mul_nonneg ENNReal.toReal_nonneg (hkl_nn₂ x hpx)
  have hgap0 :
      discreteKLDiv (fun y ↦ (channelOutputPMF p W' y).toReal) (fun y ↦ (qopt y).toReal) = 0 ∧
      ∑ x : X, (p x).toReal *
        discreteKLDiv (fun y ↦ (Wopt x y).toReal) (fun y ↦ (W' x y).toReal) = 0 := by
    constructor <;> linarith
  have hW_eq : ∀ x : X, p x ≠ 0 → Wopt x = W' x := fun x hpx ↦ by
    have hterm : (p x).toReal *
        discreteKLDiv (fun y ↦ (Wopt x y).toReal) (fun y ↦ (W' x y).toReal) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ by
        by_cases hpx' : p x' = 0
        · simp [hpx']
        · exact mul_nonneg ENNReal.toReal_nonneg (hkl_nn₂ x' hpx')).mp hgap0.2 x (Finset.mem_univ x)
    have hp_pos : (p x).toReal ≠ 0 := (ENNReal.toReal_pos hpx (p.apply_ne_top x)).ne'
    have hkl0 : discreteKLDiv (fun y ↦ (Wopt x y).toReal) (fun y ↦ (W' x y).toReal) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hp_pos
    refine (discreteKLDiv_pmf_eq_zero_iff fun y hwy ↦ ?_).mp hkl0
    dsimp only [W']
    rw [← PMF.mem_support_iff, support_baChannelStep_eq_support]
    dsimp only [qopt]
    rw [channelOutputPMF_def, PMF.mem_support_bind_iff]
    exact ⟨x, (p.mem_support_iff x).2 hpx, (Wopt x).mem_support_iff y |>.2 hwy⟩
  have hL_eq : rdLagrangian p d β W' = rateDistortion p d D + β * D := by
    linarith [hdrop, hgap0.1, hgap0.2, hstep_ge, hWopt_le]
  have hW'_eq_rdDual : rdLagrangian p d β W' = rdDual p d β qopt := by
    have hkl_out0 := hgap0.1
    have hsupp' : ∀ y : Y, channelOutputPMF p W' y ≠ 0 → qopt y ≠ 0 := fun y hy ↦ by
      have hmem : y ∈ (channelOutputPMF p W').support :=
        ((channelOutputPMF p W').mem_support_iff y).2 hy
      rwa [support_channelOutputPMF_baChannelStep, PMF.mem_support_iff] at hmem
    have hsub_id := baObjective_sub_rdLagrangian_eq_discreteKLDiv p d β W' qopt hsupp'
    rw [baObjective_baChannelStep_eq_rdDual] at hsub_id
    linarith
  refine ⟨-β, neg_lt_zero.mpr hβ_pos, ?_, ?_⟩
  · intro x hpx y
    have hxy := congrArg (fun ν : PMF Y ↦ (ν y).toReal) (hW_eq x hpx)
    rw [toReal_baChannelStep_apply, baPartitionFn_def] at hxy
    simpa [qopt, neg_mul] using hxy
  · have heq : rateDistortion p d D = -β * D + rdDual p d β qopt := by linarith
    rw [heq, rdDual_def]
    simp_rw [baPartitionFn_def, neg_mul]
    ring

end ConvexDuality

/-! ### Explicit closed form for uniform binary symmetric distortions -/

section BinarySymmetricFormula

/-- **Closed-form rate-distortion function for uniform binary source with symmetric distortion on
`[a, (a + b) / 2]`**: for `p = PMF.uniformFintype (Fin 2)` and symmetric distortion
`d x y = if x = y then a else b` with `a < b` and `a ≤ u ≤ (a + b) / 2`,
`rateDistortion p d u = Real.log 2 - Real.binEntropy ((u - a) / (b - a))`
(equivalently `max 0 (Real.log 2 - Real.binEntropy ((u - a) / (b - a)))`). -/
theorem rateDistortion_fin2_uniform_symmetric_of_le {a b u : ℝ} (hab : a < b)
    (hau : a ≤ u) (hub : u ≤ (a + b) / 2) :
    let d : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then a else b
    rateDistortion (PMF.uniformFintype (Fin 2)) d u =
      Real.log 2 - Real.binEntropy ((u - a) / (b - a)) := by
  intro d
  let p : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  have hp_val : ∀ x : Fin 2, (p x).toReal = 1 / 2 := fun x ↦ by
    simp [p, PMF.uniformFintype_apply]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let θ : ℝ := (u - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hau) hba_pos.le
  have hθhalf : θ ≤ 1 / 2 := (div_le_iff₀ hba_pos).mpr (by linarith)
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  let Wθ : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
    PMF.ofFintype (fun y : Fin 2 ↦ ENNReal.ofReal (if y = x then 1 - θ else θ)) (by
      fin_cases x <;> simp [Fin.sum_univ_two, ← ENNReal.ofReal_add, hθ0, sub_nonneg.mpr hθ1])
  have hWθ_apply : ∀ x y : Fin 2, (Wθ x y).toReal = if y = x then 1 - θ else θ := fun x y ↦ by
    simp only [Wθ, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal]
    split_ifs <;> linarith
  have hWθ_dist : expectedDistortion p Wθ d = u := by
    rw [expectedDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, hp_val, hWθ_apply, d, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hEq : a + θ * (b - a) = u := by
      dsimp [θ]
      rw [div_mul_cancel₀ _ hba_pos.ne']
      ring
    linarith
  have hWθ_out : ∀ y : Fin 2, (channelOutputPMF p Wθ y).toReal = 1 / 2 := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
    fin_cases y <;> simp [hp_val, hWθ_apply] <;> ring
  have hWθ_mi : channelMutualInfoNat p Wθ = Real.log 2 - Real.binEntropy θ := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    simp_rw [pmfShannonEntropyReal_def, Fin.sum_univ_two]
    simp only [Fin.isValue, hWθ_out, hp_val, hWθ_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hbin : Real.binEntropy θ = Real.negMulLog θ + Real.negMulLog (1 - θ) :=
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub θ
    simp only [Real.negMulLog, hlog2] at hbin ⊢
    linarith
  refine le_antisymm ?_ ?_
  · rw [← hWθ_mi]
    exact rateDistortion_le_of_mem_rdFeasibleChannels hWθ_dist.le
  · rw [rateDistortion_def]
    refine le_csInf ⟨_, ⟨Wθ, hWθ_dist.le, rfl⟩⟩ ?_
    rintro _ ⟨W, hW_mem, rfl⟩
    let α := (W 0 1).toReal
    let γ := (W 1 0).toReal
    have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
    have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg
    have hW0_sum := (W 0).sum_toReal_eq_one
    have hW1_sum := (W 1).sum_toReal_eq_one
    rw [Fin.sum_univ_two] at hW0_sum hW1_sum
    have hW00 : (W 0 0).toReal = 1 - α := by dsimp [α]; linarith
    have hW11 : (W 1 1).toReal = 1 - γ := by dsimp [γ]; linarith
    have hα1 : α ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := W 0 0)]
    have hγ1 : γ ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := W 1 1)]
    have hW_dist : expectedDistortion p W d = a + ((α + γ) / 2) * (b - a) := by
      rw [expectedDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, hp_val, d, ↓reduceIte, zero_ne_one, one_ne_zero]
      rw [hW00, hW11]
      dsimp [α, γ]
      ring
    have havg_le : (α + γ) / 2 ≤ θ := by
      have h1 : a + ((α + γ) / 2) * (b - a) ≤ a + θ * (b - a) := by
        rw [← hW_dist]
        refine hW_mem.trans_eq ?_
        dsimp [θ]
        rw [div_mul_cancel₀ _ hba_pos.ne']
        ring
      nlinarith
    let q : Fin 2 → ℝ := fun y ↦ (channelOutputPMF p W y).toReal
    have hq_nn : ∀ y : Fin 2, 0 ≤ q y := fun _ ↦ ENNReal.toReal_nonneg
    have hq_sum : q 0 + q 1 = 1 := by
      have h := (channelOutputPMF p W).sum_toReal_eq_one
      rw [Fin.sum_univ_two] at h
      exact h
    have hq_eq : ∀ y : Fin 2, q y = ((W 0 y).toReal + (W 1 y).toReal) / 2 := fun y ↦ by
      dsimp [q]
      rw [toReal_channelOutputPMF_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, hp_val]
      ring
    have hpair_mi : ∀ a₀ b₀ : ℝ, 0 ≤ a₀ → 0 ≤ b₀ →
        (if (a₀ + b₀) / 2 = 0 then (0 : ℝ) else b₀ / (2 * ((a₀ + b₀) / 2))) ∈ Icc (0 : ℝ) 1 ∧
          ((a₀ + b₀) / 2) *
            (if (a₀ + b₀) / 2 = 0 then (0 : ℝ) else b₀ / (2 * ((a₀ + b₀) / 2))) = b₀ / 2 ∧
          (1 / 2 : ℝ) * a₀ * Real.log (a₀ / ((a₀ + b₀) / 2)) +
              (1 / 2 : ℝ) * b₀ * Real.log (b₀ / ((a₀ + b₀) / 2)) =
            ((a₀ + b₀) / 2) *
              (Real.log 2 - Real.binEntropy
                (if (a₀ + b₀) / 2 = 0 then (0 : ℝ) else b₀ / (2 * ((a₀ + b₀) / 2)))) := by
      intro a₀ b₀ ha₀ hb₀
      let q₀ : ℝ := (a₀ + b₀) / 2
      let e₀ : ℝ := if q₀ = 0 then 0 else b₀ / (2 * q₀)
      change e₀ ∈ Icc (0 : ℝ) 1 ∧ q₀ * e₀ = b₀ / 2 ∧
        (1 / 2 : ℝ) * a₀ * Real.log (a₀ / q₀) + (1 / 2 : ℝ) * b₀ * Real.log (b₀ / q₀) =
          q₀ * (Real.log 2 - Real.binEntropy e₀)
      by_cases hq₀ : q₀ = 0
      · have hq₀_eq : (a₀ + b₀) / 2 = 0 := hq₀
        have ha₀0 : a₀ = 0 := by linarith
        have hb₀0 : b₀ = 0 := by linarith
        have he₀0 : e₀ = 0 := by simp [e₀, hq₀]
        rw [hq₀, he₀0, ha₀0, hb₀0]
        norm_num
      · have hq₀_def : q₀ = (a₀ + b₀) / 2 := rfl
        have hq₀_pos : 0 < q₀ := lt_of_le_of_ne (by linarith) (Ne.symm hq₀)
        have he₀_def : e₀ = b₀ / (2 * q₀) := by simp [e₀, hq₀]
        have he₀_0 : 0 ≤ e₀ := he₀_def ▸ div_nonneg hb₀ (by linarith)
        have h2q₀ : 2 * q₀ = a₀ + b₀ := by rw [hq₀_def]; ring
        have he₀_1 : e₀ ≤ 1 := he₀_def ▸ (div_le_one (by linarith)).mpr (by linarith)
        have h1me₀ : 1 - e₀ = a₀ / (2 * q₀) := by rw [he₀_def]; field_simp [hq₀_pos.ne']; linarith
        refine ⟨⟨he₀_0, he₀_1⟩, by rw [he₀_def]; field_simp [hq₀_pos.ne'], ?_⟩
        rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
        · have hb₀_eq : b₀ = 2 * q₀ := by linarith
          have he₀_eq1 : e₀ = 1 := by rw [he₀_def, hb₀_eq, div_self (by linarith)]
          rw [hb₀_eq, show 2 * q₀ / q₀ = 2 by field_simp [hq₀_pos.ne'], he₀_eq1,
            Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
          dsimp only [Real.negMulLog]
          rw [sub_self, Real.log_one]
          ring
        rcases eq_or_lt_of_le hb₀ with rfl | hb₀_pos
        · have ha₀_eq : a₀ = 2 * q₀ := by linarith
          have he₀_eq0 : e₀ = 0 := by simp [he₀_def]
          rw [ha₀_eq, show 2 * q₀ / q₀ = 2 by field_simp [hq₀_pos.ne'], he₀_eq0,
            Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
          dsimp only [Real.negMulLog]
          rw [sub_zero, Real.log_one]
          ring
        have he₀_pos : 0 < e₀ := he₀_def ▸ div_pos hb₀_pos (by linarith)
        have h1me₀_pos : 0 < 1 - e₀ := h1me₀ ▸ div_pos ha₀_pos (by linarith)
        have haq : a₀ / q₀ = 2 * (1 - e₀) := by rw [h1me₀]; field_simp [hq₀_pos.ne']
        have hbq : b₀ / q₀ = 2 * e₀ := by rw [he₀_def]; field_simp [hq₀_pos.ne']
        rw [haq, hbq, Real.log_mul (by norm_num) h1me₀_pos.ne',
          Real.log_mul (by norm_num) he₀_pos.ne',
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        dsimp only [Real.negMulLog]
        have ha₀_val : a₀ = 2 * q₀ * (1 - e₀) := by rw [h1me₀]; field_simp [hq₀_pos.ne']
        have hb₀_val : b₀ = 2 * q₀ * e₀ := by rw [he₀_def]; field_simp [hq₀_pos.ne']
        rw [ha₀_val, hb₀_val]
        ring
    have h0 := hpair_mi (W 0 0).toReal (W 1 0).toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have h1 := hpair_mi (W 1 1).toReal (W 0 1).toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hq0_eq : ((W 0 0).toReal + (W 1 0).toReal) / 2 = q 0 := (hq_eq 0).symm
    have hq1_eq : ((W 1 1).toReal + (W 0 1).toReal) / 2 = q 1 := by
      rw [hq_eq 1, add_comm]
    rw [hq0_eq] at h0
    rw [hq1_eq] at h1
    let e₀ := if q 0 = 0 then (0 : ℝ) else (W 1 0).toReal / (2 * q 0)
    let e₁ := if q 1 = 0 then (0 : ℝ) else (W 0 1).toReal / (2 * q 1)
    have hconc := Real.strictConcave_binEntropy.concaveOn.2 h0.1 h1.1 (hq_nn 0) (hq_nn 1) hq_sum
    simp only [smul_eq_mul] at hconc
    have hmix_e : q 0 * e₀ + q 1 * e₁ = (α + γ) / 2 := by
      dsimp [e₀, e₁, α, γ]
      linarith [h0.2.1, h1.2.1]
    rw [hmix_e] at hconc
    have hbin_mono : Real.binEntropy ((α + γ) / 2) ≤ Real.binEntropy θ :=
      Real.binEntropy_strictMonoOn.monotoneOn
        ⟨by linarith, (by linarith : (α + γ) / 2 ≤ 2⁻¹)⟩
        ⟨hθ0, by linarith⟩ havg_le
    have hmi_decomp : channelMutualInfoNat p W =
        q 0 * (Real.log 2 - Real.binEntropy e₀) + q 1 * (Real.log 2 - Real.binEntropy e₁) := by
      rw [channelMutualInfoNat_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, hp_val]
      change ((1 / 2 * (W 0 0).toReal * Real.log ((W 0 0).toReal / q 0) +
          1 / 2 * (W 0 1).toReal * Real.log ((W 0 1).toReal / q 1)) +
        (1 / 2 * (W 1 0).toReal * Real.log ((W 1 0).toReal / q 0) +
          1 / 2 * (W 1 1).toReal * Real.log ((W 1 1).toReal / q 1))) = _
      linarith [h0.2.2, h1.2.2]
    rw [hmi_decomp, show q 0 * (Real.log 2 - Real.binEntropy e₀) +
        q 1 * (Real.log 2 - Real.binEntropy e₁) =
        (q 0 + q 1) * Real.log 2 - (q 0 * Real.binEntropy e₀ + q 1 * Real.binEntropy e₁) by ring,
      hq_sum, one_mul]
    linarith

/-- For `(a + b) / 2 ≤ u`, the uniform binary symmetric rate-distortion function vanishes:
`rateDistortion (PMF.uniformFintype (Fin 2)) d u = 0`. -/
theorem rateDistortion_fin2_uniform_symmetric_eq_zero {a b u : ℝ} (hub : (a + b) / 2 ≤ u) :
    let d : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then a else b
    rateDistortion (PMF.uniformFintype (Fin 2)) d u = 0 := by
  intro d
  let p : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  have hWc : ∑ x : Fin 2, (p x).toReal * d x 0 ≤ u := by
    rw [Fin.sum_univ_two]
    have hp0 : (p 0).toReal = 1 / 2 := by simp [p, PMF.uniformFintype_apply]
    have hp1 : (p 1).toReal = 1 / 2 := by simp [p, PMF.uniformFintype_apply]
    simpa [d, hp0, hp1] using (by linarith : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b ≤ u)
  exact rateDistortion_eq_zero_of_const_le p d 0 hWc

/-- Unified `[·]⁺`-truncated formula on `[a, (a + b) / 2]`: matches
`max 0 (Real.log 2 - ...)`. -/
theorem rateDistortion_fin2_uniform_symmetric_max {a b u : ℝ} (hab : a < b)
    (hau : a ≤ u) (hub : u ≤ (a + b) / 2) :
    let d : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then a else b
    rateDistortion (PMF.uniformFintype (Fin 2)) d u =
      max 0 (Real.log 2 - Real.binEntropy ((u - a) / (b - a))) := by
  intro d
  rw [rateDistortion_fin2_uniform_symmetric_of_le hab hau hub,
    max_eq_right (sub_nonneg.mpr Real.binEntropy_le_log_two)]

end BinarySymmetricFormula

end InformationTheory

end
