module

public import PaperLib.Probability.RegularVariation.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import PaperLib.Probability.RegularVariation.WeightedSeries

/-!
# Metric Thickening Calculus and Heavy-Tailed Window Weak Law

This module develops the metric $\varepsilon$-neighborhood perturbation calculus (outer closed
thickenings `Metric.cthickening` and inner open shrinkages `ProbabilityTheory.innerCthickening`),
distributional invariance of multivariate regular variation, truncated finite-window tail-ratio
decay, linear and quadratic norm-tail scaling asymptotics, and the weak law of large numbers for
finite-window sums of centered multivariate regularly varying innovations of index $\alpha > 1$
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.innerCthickening`, `ProbabilityTheory.innerCthickening_def`,
  `ProbabilityTheory.mem_innerCthickening_iff`, `ProbabilityTheory.isOpen_innerCthickening`,
  `ProbabilityTheory.innerCthickening_subset_interior`, `ProbabilityTheory.innerCthickening_subset`,
  `ProbabilityTheory.innerCthickening_anti`,
  `ProbabilityTheory.iUnion_innerCthickening_eq_interior`,
  `ProbabilityTheory.add_mem_of_mem_innerCthickening`,
  `ProbabilityTheory.mem_cthickening_of_add_mem`, `ProbabilityTheory.smul_cthickening`,
  `ProbabilityTheory.smul_innerCthickening`,
  `ProbabilityTheory.cthickening_subset_compl_closedBall`: inner $\varepsilon$-shrinkage and
  norm-perturbation / scaling properties of metric $\varepsilon$-neighborhoods.
* `ProbabilityTheory.IdentDistrib.isVaguelyRegularlyVarying`: distributional invariance of
  multivariate regular variation.
* `IsVaguelyRegularlyVarying.tendsto_trunc_finset_sum_norm_gt_div_single_norm_tail`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_nat_mul_norm_tail_zero`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_nat_mul_norm_tail_sq_div`:
  truncated finite-window tail-ratio decay and norm-tail scaling asymptotics for $\alpha > 1$.
* `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_finset_sum_norm_gt_zero`: weak law of
  large numbers for linearly bounded finite windows of centered multivariate regularly varying
  vectors of index $\alpha > 1$.

## References

* Jiaqi Wang, Gennady Samorodnitsky, *Clustering of large deviations events in heavy-tailed
  moving average processes: The catastrophe principle in the short-memory case*,
  arXiv:2506.10256 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Inner $\varepsilon$-shrinkage and metric $\varepsilon$-neighborhood calculus -/

section MetricThickening

variable {α : Type*} [PseudoMetricSpace α]

/-- Inner $\varepsilon$-shrinkage
$\Psi^{-\varepsilon} \coloneqq ((\Psi^{\mathrm{c}})^\varepsilon)^{\mathrm{c}}$
of a set $\Psi$ in a pseudo-metric space, consisting of points at infimum extended distance
strictly greater than $\varepsilon$ from $\Psi^{\mathrm{c}}$. -/
def innerCthickening (ε : ℝ) (Ψ : Set α) : Set α := (Metric.cthickening ε Ψᶜ)ᶜ

/-- Definitional unfolding of `innerCthickening`. -/
theorem innerCthickening_def (ε : ℝ) (Ψ : Set α) :
    innerCthickening ε Ψ = (Metric.cthickening ε Ψᶜ)ᶜ := by rfl

/-- Membership in `innerCthickening ε Ψ` is equivalent to
`ENNReal.ofReal ε < Metric.infEDist x Ψᶜ`. -/
@[simp, grind =]
theorem mem_innerCthickening_iff {ε : ℝ} {Ψ : Set α} {x : α} :
    x ∈ innerCthickening ε Ψ ↔ ENNReal.ofReal ε < Metric.infEDist x Ψᶜ := by
  rw [innerCthickening_def, Set.mem_compl_iff, Metric.mem_cthickening_iff, not_le]

/-- Every inner $\varepsilon$-shrinkage `innerCthickening ε Ψ` is open. -/
theorem isOpen_innerCthickening (ε : ℝ) (Ψ : Set α) : IsOpen (innerCthickening ε Ψ) := by
  rw [innerCthickening_def]; exact Metric.isClosed_cthickening.isOpen_compl

/-- Every inner $\varepsilon$-shrinkage is contained in `interior Ψ`. -/
theorem innerCthickening_subset_interior (ε : ℝ) (Ψ : Set α) :
    innerCthickening ε Ψ ⊆ interior Ψ := by
  rw [innerCthickening_def, interior_eq_compl_closure_compl, Set.compl_subset_compl]
  exact Metric.closure_subset_cthickening ε Ψᶜ

/-- Every inner $\varepsilon$-shrinkage is contained in `Ψ`. -/
theorem innerCthickening_subset (ε : ℝ) (Ψ : Set α) : innerCthickening ε Ψ ⊆ Ψ :=
  (innerCthickening_subset_interior ε Ψ).trans interior_subset

/-- `innerCthickening` is antitone in the shrinkage radius $\varepsilon$. -/
theorem innerCthickening_anti {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) (Ψ : Set α) :
    innerCthickening ε₂ Ψ ⊆ innerCthickening ε₁ Ψ := by
  rw [innerCthickening_def, innerCthickening_def, Set.compl_subset_compl]
  exact Metric.cthickening_mono hle Ψᶜ

/-- The union of `innerCthickening ε Ψ` over all $\varepsilon > 0$ equals `interior Ψ`. -/
theorem iUnion_innerCthickening_eq_interior (Ψ : Set α) :
    (⋃ (ε : ℝ) (_ : 0 < ε), innerCthickening ε Ψ) = interior Ψ := by
  simp_rw [innerCthickening_def]
  rw [interior_eq_compl_closure_compl, Metric.closure_eq_iInter_cthickening Ψᶜ, Set.compl_iInter₂]

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Adding a perturbation $w$ with $\|w\| \le \varepsilon$ to a point of `innerCthickening ε Ψ`
stays inside `Ψ`. -/
theorem add_mem_of_mem_innerCthickening {ε : ℝ} {Ψ : Set E} {x w : E}
    (hx : x ∈ innerCthickening ε Ψ) (hw : ‖w‖ ≤ ε) : x + w ∈ Ψ := by
  by_contra hxw
  have hmem := Metric.mem_cthickening_of_dist_le x (x + w) ε Ψᶜ hxw
    (by simpa [dist_eq_norm] using hw)
  rw [innerCthickening_def, Set.mem_compl_iff] at hx
  exact hx hmem

/-- If $x + w \in \Psi$ and $\|w\| \le \varepsilon$, then
$x \in \mathrm{cthickening}\,\varepsilon\,\Psi$. -/
theorem mem_cthickening_of_add_mem {ε : ℝ} {Ψ : Set E} {x w : E}
    (hxw : x + w ∈ Ψ) (hw : ‖w‖ ≤ ε) : x ∈ Metric.cthickening ε Ψ :=
  Metric.mem_cthickening_of_dist_le x (x + w) ε Ψ hxw (by simpa [dist_eq_norm] using hw)

private lemma smul_compl_set [NormedSpace ℝ E] {u : ℝ} (hu : 0 < u) (S : Set E) :
    u • Sᶜ = (u • S)ᶜ := by
  ext y; simp only [Set.mem_smul_set, Set.mem_compl_iff, not_exists, not_and]
  refine ⟨fun ⟨x, hx, hxy⟩ z hz hzy ↦ hx ?_,
    fun hy ↦ ⟨u⁻¹ • y, fun hm ↦ hy _ hm (smul_inv_smul₀ hu.ne' y), smul_inv_smul₀ hu.ne' y⟩⟩
  exact ((Homeomorph.smulOfNeZero u hu.ne').injective (hxy.trans hzy.symm)) ▸ hz

private lemma smul_cthickening_subset [NormedSpace ℝ E] {u : ℝ} (hu : 0 < u) (ε : ℝ) (Ψ : Set E) :
    u • Metric.cthickening ε Ψ ⊆ Metric.cthickening (u * ε) (u • Ψ) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_cthickening_iff] at hx ⊢
  have hed : Metric.infEDist (u • x) (u • Ψ) ≤ ENNReal.ofReal u * Metric.infEDist x Ψ := by
    rw [mul_comm (ENNReal.ofReal u),
      ← ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hu).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    refine Metric.le_infEDist.mpr fun z hz ↦ ?_
    have hle : Metric.infEDist (u • x) (u • Ψ) ≤ edist (u • x) (u • z) :=
      Metric.infEDist_le_edist_of_mem ⟨z, hz, rfl⟩
    have hed_eq : edist (u • x) (u • z) = edist x z * ENNReal.ofReal u := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hu.le, ENNReal.ofReal_mul hu.le, mul_comm]
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hu).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact hle.trans_eq hed_eq
  rw [ENNReal.ofReal_mul hu.le]
  exact hed.trans (mul_le_mul_right hx _)

/-- Positive scalar homogeneity of `Metric.cthickening` in a real seminormed space. -/
theorem smul_cthickening [NormedSpace ℝ E] {u : ℝ} (hu : 0 < u) (ε : ℝ) (Ψ : Set E) :
    u • Metric.cthickening ε Ψ = Metric.cthickening (u * ε) (u • Ψ) := by
  refine Subset.antisymm (smul_cthickening_subset hu ε Ψ) fun y hy ↦ ⟨u⁻¹ • y, ?_,
    smul_inv_smul₀ hu.ne' y⟩
  have hmem := smul_cthickening_subset (inv_pos.mpr hu) (u * ε) (u • Ψ) ⟨y, hy, rfl⟩
  rwa [inv_mul_cancel_left₀ hu.ne', inv_smul_smul₀ hu.ne'] at hmem

/-- Positive scalar homogeneity of `innerCthickening` in a real seminormed space. -/
theorem smul_innerCthickening [NormedSpace ℝ E] {u : ℝ} (hu : 0 < u) (ε : ℝ) (Ψ : Set E) :
    u • innerCthickening ε Ψ = innerCthickening (u * ε) (u • Ψ) := by
  rw [innerCthickening_def, innerCthickening_def, smul_compl_set hu, smul_cthickening hu,
    smul_compl_set hu]

/-- Outer $\varepsilon$-thickenings of sets bounded away from $0$ remain bounded away from $0$
when $0 \le \varepsilon < \delta_0$. -/
theorem cthickening_subset_compl_closedBall {Ψ : Set E} {δ₀ ε : ℝ}
    (hΨ : Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) (hε0 : 0 ≤ ε) (hε : ε < δ₀) :
    Metric.cthickening ε Ψ ⊆ (Metric.closedBall 0 ((δ₀ - ε) / 2))ᶜ := by
  intro x hx hxb
  obtain ⟨y, hyΨ, hxy⟩ := Metric.mem_thickening_iff.mp
    (Metric.cthickening_subset_thickening' (show 0 < (δ₀ + ε) / 2 by linarith)
      (show ε < (δ₀ + ε) / 2 by linarith) Ψ hx)
  refine hΨ hyΨ ?_
  simp only [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
  rw [dist_eq_norm] at hxy
  have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
      _ = ‖x‖ + ‖x - y‖ := by rw [norm_sub_rev]
  linarith

end MetricThickening

/-! ### 2. Distributional invariance and weak law of large numbers for heavy-tailed windows -/

section WLLN

/-- `IsVaguelyRegularlyVarying` is invariant under `IdentDistrib`. -/
theorem IdentDistrib.isVaguelyRegularlyVarying
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d : ℕ}
    {Z₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {Z₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (h : IdentDistrib Z₁ Z₂ P₁ P₂) {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z₁ P₁ ν α) :
    IsVaguelyRegularlyVarying Z₂ P₂ ν α := by
  have htail : ∀ u : ℝ, P₁.real {ω | u < ‖Z₁ ω‖} = P₂.real {ω | u < ‖Z₂ ω‖} := fun u ↦ by
    simp only [measureReal_def]; congr 1
    exact h.measure_mem_eq (isOpen_lt continuous_const continuous_norm).measurableSet
  have hresc : rescaledTailMeasure Z₁ P₁ = rescaledTailMeasure Z₂ P₂ := by
    ext1 u; apply Subtype.ext
    change (rescaledTailMeasure Z₁ P₁ u : Measure (PuncturedERealSpace d)) =
      (rescaledTailMeasure Z₂ P₂ u : Measure (PuncturedERealSpace d))
    rw [rescaledTailMeasure_def, rescaledTailMeasure_def]
    have hcond : (0 < u ∧ 0 < P₁.real {ω | u < ‖Z₁ ω‖} ∧
        ∀ r > 0, (Measure.map Z₁ P₁) (Metric.ball 0 r)ᶜ < ∞) ↔
        (0 < u ∧ 0 < P₂.real {ω | u < ‖Z₂ ω‖} ∧
        ∀ r > 0, (Measure.map Z₂ P₂) (Metric.ball 0 r)ᶜ < ∞) := by
      rw [htail u, h.map_eq]
    by_cases hc₁ : 0 < u ∧ 0 < P₁.real {ω | u < ‖Z₁ ω‖} ∧
        ∀ r > 0, (Measure.map Z₁ P₁) (Metric.ball 0 r)ᶜ < ∞
    · rw [dite_eq_left_of_eq_true (eq_true hc₁),
        dite_eq_left_of_eq_true (eq_true (hcond.mp hc₁))]
      congr 1
      · rw [htail u]
      · exact congrArg (fun m ↦ Measure.map
          (fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
            ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero hc₁.1.ne') x.prop⟩)
          (Measure.comap Subtype.val m)) h.map_eq
    · rw [dite_eq_right_of_eq_false (eq_false hc₁),
        dite_eq_right_of_eq_false (eq_false (mt hcond.mpr hc₁))]
  exact ⟨hRV.1, hRV.2.1.mono fun u hu ↦ htail u ▸ hu, hresc ▸ hRV.2.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Y : ℤ → Ω → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
private lemma pos_dim_of_rv {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨u, hu0, hpos⟩ := ((eventually_ge_atTop (0 : ℝ)).and hRV.2.1).exists
    have hempty : {ω : Ω | u < ‖Z ω‖} = ∅ := by
      ext ω; simp [Subsingleton.elim (Z ω) 0, hu0]
    simp [hempty] at hpos
  · exact hd

private lemma coord_rv_setup (h_indep : iIndepFun Y P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P) (hmean0 : ∫ ω, Y 0 ω ∂P = 0)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α) (k : Fin d) :
    let Zk : ℤ → Ω → ℝ := fun i ω ↦ (Y i ω).ofLp k
    let h : ℝ → ℝ := fun z ↦ P.real {ω | z < ‖Y 0 ω‖}
    iIndepFun Zk P ∧ (∀ i : ℤ, IdentDistrib (Zk i) (Zk 0) P P) ∧ P[Zk 0] = 0 ∧
      HasDominatedRegularlyVaryingTail (Zk 0) P h α := by
  let πk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hY0_meas : AEMeasurable (Y 0) P := (h_ident 0).aemeasurable_snd
  have hh_anti : Antitone (fun z : ℝ ↦ P.real {ω | z < ‖Y 0 ω‖}) := fun _ _ hu ↦
    measureReal_mono fun _ (hω : _ < _) ↦ hu.trans_lt hω
  refine ⟨h_indep.comp (fun _ ↦ πk) (fun _ ↦ πk.continuous.measurable),
    fun i ↦ (h_ident i).comp πk.continuous.measurable, ?_, ?_⟩
  · have hcomm := πk.integral_comp_comm (hRV.integrable hY0_meas hα)
    change ∫ ω, πk (Y 0 ω) ∂P = 0; rw [hcomm, hmean0, map_zero]
  · rw [hasDominatedRegularlyVaryingTail_iff]
    exact ⟨zero_lt_one.trans hα, isRegularlyVarying_norm_tail hY0_meas hRV, hh_anti.measurable,
      Eventually.of_forall fun z ↦ measureReal_abs_coord_gt_le_norm_gt (Y 0) P k z⟩

private lemma window_weight_props {C : ℝ} {J : ℕ → Finset ℤ}
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ)) :
    let β : ℤ → ℕ → ℝ := fun i n ↦ if i ∈ J n then 1 else 0
    (∀ i n, |β i n| ≤ 1) ∧
    (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * C) ∧
    (∀ (p : ℝ), p ≠ 0 → ∀ n ≥ 1,
      Summable (fun i : ℤ ↦ |β i n| ^ p) ∧ (∑' i : ℤ, |β i n| ^ p) ≤ (n : ℝ) * C) := by
  intro β
  have hpow : ∀ (p : ℝ), p ≠ 0 → ∀ n ≥ 1,
      Summable (fun i : ℤ ↦ |β i n| ^ p) ∧ (∑' i : ℤ, |β i n| ^ p) ≤ (n : ℝ) * C := by
    intro p hp n hn
    have hsupp : ∀ i ∉ J n, |β i n| ^ p = 0 := fun i hi ↦ by
      dsimp only [β]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h), abs_zero,
        Real.zero_rpow hp]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    have hsum_eq : (∑ i ∈ J n, |β i n| ^ p) = ((J n).card : ℝ) := by
      calc ∑ i ∈ J n, |β i n| ^ p = ∑ _i ∈ J n, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp only [β]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]; norm_num
        _ = ((J n).card : ℝ) := by simp
    rw [hsum_eq, mul_comm]; exact hJ n hn
  refine ⟨fun i n ↦ by dsimp only [β]; split_ifs <;> norm_num, fun n hn ↦ ?_, hpow⟩
  obtain ⟨hs, hle⟩ := hpow 1 one_ne_zero n hn
  exact ⟨hs.congr fun i ↦ Real.rpow_one _,
    (tsum_congr fun i ↦ (Real.rpow_one _).symm).trans_le hle⟩

private lemma rpow_neg_div_tail_eq {u α q K h_u : ℝ} (hu : 0 < u) (hh : 0 < h_u) :
    (K * u ^ (-q)) / h_u = K * (u ^ (-(q - α)) * (u ^ α * h_u)⁻¹) := by
  rw [mul_inv, ← Real.rpow_neg hu.le]
  have hexp : u ^ (-q) = u ^ (-(q - α)) * u ^ (-α) := by rw [← Real.rpow_add hu]; ring_nf
  rw [hexp]; field_simp [hh.ne', (Real.rpow_pos_of_pos hu (-α)).ne']

/-- **Truncated finite-window tail-ratio decay**: for i.i.d. zero-mean random vectors
$Y_i \in \mathrm{RV}(\mu, \alpha)$ with $\alpha > 1$ and $C, \delta > 0$, there exists a
truncation threshold $\tau_0 > 0$ such that for every $0 < \tau \le \tau_0$ and every family of
finite windows $|J_n| \le C n$, the probability that all summands have norm $\le n \tau$ while
$\|\sum_{i \in J_n} Y_i\| > n \delta$ is $o(\mathbb{P}(\|Y_0\| > n))$. -/
theorem IsVaguelyRegularlyVarying.tendsto_trunc_finset_sum_norm_gt_div_single_norm_tail
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ → ∀ {J : ℕ → Finset ℤ},
      (∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ)) →
      Tendsto (fun n : ℕ ↦ P.real {ω | (∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ) ∧
          (n : ℝ) * δ < ‖∑ i ∈ J n, Y i ω‖} / P.real {ω | (n : ℝ) < ‖Y 0 ω‖})
        atTop (𝓝 0) := by
  have hd : 0 < d := pos_dim_of_rv hRV
  let δ₁ : ℝ := δ / Real.sqrt (d : ℝ)
  have hδ₁ : 0 < δ₁ := div_pos hδ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hα0 : 0 < α := zero_lt_one.trans hα
  let τ₀ : ℝ := min ((α - 1) * δ₁ / (32 * α)) (δ₁ / (16 * α))
  refine ⟨τ₀, lt_min (by positivity) (by positivity), fun {τ} hτ hτ_le {J} hJ ↦ ?_⟩
  let β : ℤ → ℕ → ℝ := fun i n ↦ if i ∈ J n then 1 else 0
  obtain ⟨hβ_bdd, hβ_sum, hβ_pow⟩ := window_weight_props hJ
  let h : ℝ → ℝ := fun z ↦ P.real {ω | z < ‖Y 0 ω‖}
  have hh_anti : Antitone h := fun _ _ hu ↦ measureReal_mono fun _ (hω : _ < _) ↦ hu.trans_lt hω
  let Lh : ℝ → ℝ := fun u ↦ u ^ α * h u
  have hLh : IsSlowlyVarying Lh := by
    simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (isRegularlyVarying_norm_tail (h_ident 0).aemeasurable_snd hRV)
  have hLh_meas : Measurable Lh := (measurable_id.pow_const α).mul hh_anti.measurable
  have hcoord : ∀ k : Fin d, Tendsto (fun n : ℕ ↦
      P.real {ω | (n : ℝ) * δ₁ < |∑' i : ℤ, Set.indicator
        {ω' | |β i n * (Y i ω').ofLp k| ≤ (n : ℝ) * τ}
        (fun ω' ↦ β i n * (Y i ω').ofLp k) ω|} / h (n : ℝ)) atTop (𝓝 0) := fun k ↦ by
    obtain ⟨hind_k, hident_k, hmean_k, hdom_k⟩ := coord_rv_setup h_indep h_ident hmean0 hRV hα k
    let p : ℝ := δ₁ / (8 * τ); have hp_pos : 0 < p := by positivity
    rcases lt_or_ge 2 α with hα2 | hα2
    · have hτ2 : τ ≤ δ₁ / (16 * α) := hτ_le.trans (min_le_right _ _)
      have hp_gt : α < p := by
        have h8τ : 8 * τ ≤ δ₁ / (2 * α) :=
          (mul_le_mul_of_nonneg_left hτ2 (by positivity)).trans_eq (by ring)
        have h2α : 2 * α ≤ δ₁ / (8 * τ) := (le_div_iff₀ (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left h8τ (by positivity)).trans_eq (by field_simp [hα0.ne']))
        dsimp only [p]; linarith
      have hev := hdom_k.measureReal_tsum_trunc_gt_le_of_two_lt hind_k hident_k hmean_k hα2
        hC zero_lt_one hδ₁ hτ hβ_sum hβ_bdd
      let σ2 : ℝ := ∫ ω, ((Y 0 ω).ofLp k) ^ 2 ∂P
      have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
      let K : ℝ := (σ2 * C / (τ * δ₁)) ^ p
      have hdecay := ((hLh.inv.tendsto_rpow_neg_mul_nhds_zero hLh_meas.inv
        (sub_pos.mpr hp_gt)).const_mul K).comp tendsto_natCast_atTop_atTop
      rw [mul_zero] at hdecay
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg
        measureReal_nonneg) ?_ hdecay
      filter_upwards [eventually_ge_atTop 1, hev,
        tendsto_natCast_atTop_atTop.eventually hRV.2.1] with n hn htr hhn_pos
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsq_le : (∑' i : ℤ, (β i n) ^ 2) ≤ (n : ℝ) * C := by
        rw [show (fun i : ℤ ↦ (β i n) ^ 2) = fun i ↦ |β i n| ^ (2 : ℝ) by
          ext i; rw [Real.rpow_two, sq_abs]]
        exact (hβ_pow 2 two_ne_zero n hn).2
      have hbase_le : σ2 * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ₁) ≤
          (σ2 * C / (τ * δ₁)) * (n : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        calc _ ≤ σ2 * ((n : ℝ) * C) / ((n : ℝ) ^ 2 * τ * δ₁) := by gcongr
          _ = (σ2 * C / (τ * δ₁)) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hτ.ne', hδ₁.ne']
      have hrpow_le : (σ2 * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ₁)) ^ p ≤
          K * (n : ℝ) ^ (-p) := by
        calc _ ≤ ((σ2 * C / (τ * δ₁)) * (n : ℝ) ^ (-1 : ℝ)) ^ p :=
              Real.rpow_le_rpow (by positivity) hbase_le hp_pos.le
          _ = K * (n : ℝ) ^ (-p) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
                neg_one_mul]
      exact (div_le_div_of_nonneg_right (htr.trans hrpow_le) hhn_pos.le).trans_eq
        (rpow_neg_div_tail_eq hn_pos hhn_pos)
    · obtain ⟨g, hg_meas, hg_rv, h_trunc⟩ :=
        hdom_k.exists_measureReal_tsum_trunc_gt_le_of_le_two hind_k hident_k hmean_k hα hα2
      let ε₀ : ℝ := (α - 1) / 2
      have hε₀_mem : ε₀ ∈ Set.Ioc 0 1 := ⟨by positivity, by dsimp only [ε₀]; linarith⟩
      have hαε_ne : α - ε₀ ≠ 0 := by dsimp only [ε₀]; linarith
      have hev := h_trunc hC zero_lt_one hδ₁ hτ hε₀_mem hβ_sum hβ_bdd
        (fun n hn ↦ (hβ_pow (α - ε₀) hαε_ne n hn).1)
      let Lg : ℝ → ℝ := fun u ↦ u ^ (-(2 - α)) * g u
      have hLg : IsSlowlyVarying Lg := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg_rv
      have hg_ev : ∀ᶠ n : ℕ in atTop,
          0 < g ((n : ℝ) * τ / 1) ∧ g ((n : ℝ) * τ / 1) ≤ ((n : ℝ) * τ) ^ ((3 - α) / 2) := by
        have hlim := (hLg.tendsto_rpow_neg_mul_nhds_zero
          ((measurable_id.pow_const (-(2 - α))).mul hg_meas) hε₀_mem.1).comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
        filter_upwards [eventually_ge_atTop 1,
          (tendsto_natCast_atTop_atTop.atTop_mul_const hτ).eventually hg_rv.eventually_pos,
          hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hgp hlt
        have hu : 0 < (n : ℝ) * τ := mul_pos (by exact_mod_cast hn) hτ
        rw [div_one]; refine ⟨hgp, ?_⟩
        have h1 : ((n : ℝ) * τ) ^ (-ε₀) * Lg ((n : ℝ) * τ) ≤ 1 := hlt.le
        dsimp only [Lg, ε₀] at h1
        rw [← mul_assoc, ← Real.rpow_add hu,
          show -((α - 1) / 2) + -(2 - α) = -((3 - α) / 2) by ring,
          Real.rpow_neg hu.le] at h1
        exact (inv_mul_le_one₀ (Real.rpow_pos_of_pos hu _)).mp h1
      let K₁ : ℝ := (τ ^ ((3 - α) / 2) * C / (τ * δ₁)) ^ p
      have hτ1 : τ ≤ (α - 1) * δ₁ / (32 * α) := hτ_le.trans (min_le_left _ _)
      have hp_gt : α < p * ε₀ := by
        have h8τ : 8 * τ ≤ (α - 1) * δ₁ / (4 * α) :=
          (mul_le_mul_of_nonneg_left hτ1 (by positivity)).trans_eq (by ring)
        have h4α : 4 * α / (α - 1) ≤ δ₁ / (8 * τ) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          have hm := mul_le_mul_of_nonneg_left h8τ (show 0 ≤ 4 * α by positivity)
          have hsimp : 4 * α * ((α - 1) * δ₁ / (4 * α)) = δ₁ * (α - 1) := by field_simp [hα0.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_right h4α (show 0 ≤ (α - 1) / 2 by positivity)
        have h2α : 4 * α / (α - 1) * ((α - 1) / 2) = 2 * α := by
          field_simp [(sub_pos.mpr hα).ne']; ring
        dsimp only [p, ε₀]; linarith
      have hdecay := ((hLh.inv.tendsto_rpow_neg_mul_nhds_zero hLh_meas.inv
        (sub_pos.mpr hp_gt)).const_mul K₁).comp tendsto_natCast_atTop_atTop
      rw [mul_zero] at hdecay
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg
        measureReal_nonneg) ?_ hdecay
      filter_upwards [eventually_ge_atTop 1, hev, hg_ev,
        tendsto_natCast_atTop_atTop.eventually hRV.2.1] with n hn htr ⟨hg_pos, hgn⟩ hhn_pos
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hg_nn : 0 ≤ g ((n : ℝ) * τ / 1) := hg_pos.le
      have hbase_le : g ((n : ℝ) * τ / 1) * (∑' i : ℤ, |β i n| ^ (α - ε₀)) /
          ((n : ℝ) ^ 2 * τ * δ₁ * 1 ^ (α - 2 - ε₀)) ≤
          (τ ^ ((3 - α) / 2) * C / (τ * δ₁)) * (n : ℝ) ^ (-ε₀) := by
        rw [Real.one_rpow, mul_one]
        calc _ ≤ ((n : ℝ) * τ) ^ ((3 - α) / 2) * ((n : ℝ) * C) / ((n : ℝ) ^ 2 * τ * δ₁) :=
              div_le_div_of_nonneg_right (mul_le_mul hgn (hβ_pow (α - ε₀) hαε_ne n hn).2
                (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
                (by positivity)
          _ = (τ ^ ((3 - α) / 2) * C / (τ * δ₁)) *
              ((n : ℝ) ^ ((3 - α) / 2) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by
              rw [Real.mul_rpow hn_pos.le hτ.le, Real.rpow_one,
                show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by norm_num [Real.rpow_neg hn_pos.le]]
              field_simp [hn_pos.ne', hτ.ne', hδ₁.ne']
          _ = (τ ^ ((3 - α) / 2) * C / (τ * δ₁)) * (n : ℝ) ^ (-ε₀) := by
              congr 1; rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 1; dsimp only [ε₀]; ring
      have hrpow_le : (g ((n : ℝ) * τ / 1) * (∑' i : ℤ, |β i n| ^ (α - ε₀)) /
          ((n : ℝ) ^ 2 * τ * δ₁ * 1 ^ (α - 2 - ε₀))) ^ p ≤ K₁ * (n : ℝ) ^ (-(p * ε₀)) := by
        calc _ ≤ ((τ ^ ((3 - α) / 2) * C / (τ * δ₁)) * (n : ℝ) ^ (-ε₀)) ^ p :=
              Real.rpow_le_rpow (by positivity) hbase_le hp_pos.le
          _ = K₁ * (n : ℝ) ^ (-(p * ε₀)) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
                show -ε₀ * p = -(p * ε₀) by ring]
      exact (div_le_div_of_nonneg_right (htr.trans hrpow_le) hhn_pos.le).trans_eq
        (rpow_neg_div_tail_eq hn_pos hhn_pos)
  have hsum_zero : Tendsto (fun n : ℕ ↦ ∑ k : Fin d,
      P.real {ω | (n : ℝ) * δ₁ < |∑' i : ℤ, Set.indicator
        {ω' | |β i n * (Y i ω').ofLp k| ≤ (n : ℝ) * τ}
        (fun ω' ↦ β i n * (Y i ω').ofLp k) ω|} / h (n : ℝ)) atTop (𝓝 0) :=
    Finset.induction_on Finset.univ (by simp) fun k s hk IH ↦ by
      simpa [Finset.sum_insert hk] using (hcoord k).add IH
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg
    measureReal_nonneg) ?_ hsum_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right
    (le_trans ?_ (measureReal_iUnion_fintype_le _)) measureReal_nonneg
  refine measureReal_mono fun ω ⟨htrunc, hnorm⟩ ↦ ?_
  have hcoord_ex : ∃ k : Fin d, (n : ℝ) * δ₁ < |(∑ i ∈ J n, Y i ω).ofLp k| := by
    by_contra hall; push Not at hall
    have hsq_sum : ‖∑ i ∈ J n, Y i ω‖ ^ 2 ≤ ((n : ℝ) * δ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖(∑ i ∈ J n, Y i ω).ofLp k‖ ^ 2
          ≤ ∑ _k : Fin d, ((n : ℝ) * δ₁) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg (mul_nonneg hn_pos.le hδ₁.le)]
            exact hall k
        _ = ((n : ℝ) * δ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ₁]
            rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            field_simp [(Nat.cast_pos.mpr hd).ne']
    have hle := sq_le_sq.mp hsq_sum
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hn_pos.le hδ.le)] at hle; linarith
  obtain ⟨k, hk⟩ := hcoord_ex
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  have htsum_eq : (∑' i : ℤ, Set.indicator {ω' | |β i n * (Y i ω').ofLp k| ≤ (n : ℝ) * τ}
      (fun ω' ↦ β i n * (Y i ω').ofLp k) ω) = (∑ i ∈ J n, Y i ω).ofLp k := by
    rw [tsum_eq_sum fun i hi ↦ by
      dsimp only [β]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]; simp]
    have hofLp : (∑ i ∈ J n, Y i ω).ofLp k = ∑ i ∈ J n, (Y i ω).ofLp k := by simp
    rw [hofLp]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hbi : β i n = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)
    have hcoord_le : |(Y i ω).ofLp k| ≤ ‖Y i ω‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y i ω) k
    have habs : |β i n * (Y i ω).ofLp k| ≤ (n : ℝ) * τ := by
      rw [hbi, one_mul]; exact hcoord_le.trans (htrunc i hi)
    rw [Set.indicator_of_mem habs, hbi, one_mul]
  change (n : ℝ) * δ₁ < |∑' i : ℤ, Set.indicator _ _ ω|; rwa [htsum_eq]

/-- **Linear norm-tail decay**: if $Z \in \mathrm{RV}(\mu, \alpha)$ with $\alpha > 1$, then
$n\,\mathbb{P}(\|Z\| > n c) \to 0$ as $n \to \infty$ for every $c > 0$. -/
theorem IsVaguelyRegularlyVarying.tendsto_nat_mul_norm_tail_zero
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : AEMeasurable Z P)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P μ α) (hα : 1 < α) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) * c < ‖Z ω‖}) atTop (𝓝 0) := by
  let h : ℝ → ℝ := fun z ↦ P.real {ω | z < ‖Z ω‖}
  have hh_anti : Antitone h := fun _ _ hu ↦ measureReal_mono fun _ (hω : _ < _) ↦ hu.trans_lt hω
  let Lh : ℝ → ℝ := fun u ↦ u ^ α * h u
  have hLh : IsSlowlyVarying Lh := by
    simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (isRegularlyVarying_norm_tail hZ hRV)
  have hlim := ((hLh.tendsto_rpow_neg_mul_nhds_zero
    ((measurable_id.pow_const α).mul hh_anti.measurable) (sub_pos.mpr hα)).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul c⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnc_pos : 0 < (n : ℝ) * c := mul_pos (by exact_mod_cast hn) hc
  dsimp only [Function.comp_apply, Lh, h]
  rw [← mul_assoc c⁻¹, mul_assoc c⁻¹, ← mul_assoc (((n : ℝ) * c) ^ (-(α - 1))),
    ← Real.rpow_add hnc_pos, show -(α - 1) + α = 1 by ring, Real.rpow_one]
  field_simp [hc.ne']

/-- **Quadratic double-jump norm-tail ratio decay**: if $Z \in \mathrm{RV}(\mu, \alpha)$ with
$\alpha > 1$, then $n\,\mathbb{P}(\|Z\| > n \tau)^2 / \mathbb{P}(\|Z\| > n) \to 0$ as
$n \to \infty$ for every $\tau > 0$. -/
theorem IsVaguelyRegularlyVarying.tendsto_nat_mul_norm_tail_sq_div
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : AEMeasurable Z P)
    {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P μ α) (hα : 1 < α) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) * τ < ‖Z ω‖} ^ 2 /
      P.real {ω | (n : ℝ) < ‖Z ω‖}) atTop (𝓝 0) := by
  have hrat := ((isRegularlyVarying_norm_tail hZ hRV).tendsto_div_mul_right hτ).comp
    tendsto_natCast_atTop_atTop
  have hprod := hrat.mul (hRV.tendsto_nat_mul_norm_tail_zero hZ hα hτ)
  rw [mul_zero] at hprod
  exact hprod.congr' (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_apply]; ring)

/-- **Weak law of large numbers for heavy-tailed finite-window sums**: for i.i.d. zero-mean
random vectors $Y_i \in \mathrm{RV}(\mu, \alpha)$ with $\alpha > 1$ and finite windows
$|J_n| \le C n$, $\mathbb{P}\bigl(\|\sum_{i \in J_n} Y_i\| > n \varepsilon\bigr) \to 0$. -/
theorem IsVaguelyRegularlyVarying.tendsto_finset_sum_norm_gt_zero
    (h_indep : iIndepFun Y P) (h_ident : ∀ i : ℤ, IdentDistrib (Y i) (Y 0) P P)
    (hmean0 : ∫ ω, Y 0 ω ∂P = 0) {μ : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Y 0) P μ α) (hα : 1 < α)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {J : ℕ → Finset ℤ}
    (hJ : ∀ n ≥ 1, ((J n).card : ℝ) ≤ C * (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε < ‖∑ i ∈ J n, Y i ω‖}) atTop (𝓝 0) := by
  obtain ⟨τ₀, hτ₀, htrunc_lim⟩ :=
    hRV.tendsto_trunc_finset_sum_norm_gt_div_single_norm_tail h_indep h_ident hmean0 hα hC hε
  have htail1 : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hRV.tendsto_nat_mul_norm_tail_zero (h_ident 0).aemeasurable_snd hα zero_lt_one)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [mul_one] using le_mul_of_one_le_left measureReal_nonneg
      (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hprod0 : Tendsto (fun n : ℕ ↦
      (P.real {ω | (∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ₀) ∧ (n : ℝ) * ε < ‖∑ i ∈ J n, Y i ω‖} /
        P.real {ω | (n : ℝ) < ‖Y 0 ω‖}) * P.real {ω | (n : ℝ) < ‖Y 0 ω‖} +
      C * ((n : ℝ) * P.real {ω | (n : ℝ) * τ₀ < ‖Y 0 ω‖})) atTop (𝓝 0) := by
    simpa using ((htrunc_lim hτ₀ le_rfl hJ).mul htail1).add
      ((hRV.tendsto_nat_mul_norm_tail_zero (h_ident 0).aemeasurable_snd hα hτ₀).const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hprod0
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hRV.2.1] with n hn hpos
  rw [div_mul_cancel₀ _ hpos.ne']
  have hsplit : {ω | (n : ℝ) * ε < ‖∑ i ∈ J n, Y i ω‖} ⊆
      {ω | (∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ₀) ∧ (n : ℝ) * ε < ‖∑ i ∈ J n, Y i ω‖} ∪
        ⋃ i ∈ J n, {ω | (n : ℝ) * τ₀ < ‖Y i ω‖} := fun ω hω ↦ by
    by_cases hall : ∀ i ∈ J n, ‖Y i ω‖ ≤ (n : ℝ) * τ₀
    · exact Or.inl ⟨hall, hω⟩
    · push Not at hall; obtain ⟨i, hi, hgt⟩ := hall; exact Or.inr (Set.mem_biUnion hi hgt)
  refine (measureReal_mono hsplit).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  refine (measureReal_biUnion_finset_le (J n) _).trans ?_
  have heq : ∀ i : ℤ, P.real {ω | (n : ℝ) * τ₀ < ‖Y i ω‖} =
      P.real {ω | (n : ℝ) * τ₀ < ‖Y 0 ω‖} := fun i ↦ by
    simp only [measureReal_def]; congr 1
    exact (h_ident i).measure_mem_eq (isOpen_lt continuous_const continuous_norm).measurableSet
  simp_rw [heq, Finset.sum_const, nsmul_eq_mul]
  calc ((J n).card : ℝ) * P.real {ω | (n : ℝ) * τ₀ < ‖Y 0 ω‖}
      ≤ (C * (n : ℝ)) * P.real {ω | (n : ℝ) * τ₀ < ‖Y 0 ω‖} :=
        mul_le_mul_of_nonneg_right (hJ n hn) measureReal_nonneg
    _ = C * ((n : ℝ) * P.real {ω | (n : ℝ) * τ₀ < ‖Y 0 ω‖}) := mul_assoc _ _ _

end WLLN

end ProbabilityTheory
