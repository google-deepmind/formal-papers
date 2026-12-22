module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Stochastic Fluid Processes: Trajectories, Uniformization, and Block Generators

Foundational trajectory and generator-block theory for Markov-modulated stochastic fluid
processes $(X(t), \varphi(t))_{t \ge 0}$ on $(\mathcal{S}_+ \sqcup \mathcal{S}_-) \sqcup
\mathcal{S}_0$: Skorokhod zero-reflection and exact right-hand ODEs `(SFM1)`--`(SFM2)`,
uniformized discrete-time path laws and stationary drift, nine-block generator decomposition,
fluid rate matrices, and sign-reversal duality.

## Main declarations

* `ProbabilityTheory.sfmUnboundedLevel`, `sfmRunningInf`, `sfmReflectedLevel`,
  `sfmReflectedLevel_le_of_increment_le`, `hasDerivWithinAt_sfmUnboundedLevel`,
  `hasDerivWithinAt_sfmReflectedLevel`: trajectories, minimality, `(SFM1)`/`(SFM2)` ODEs.
* `ProbabilityTheory.sfmDrift`, `sfmUnifStochastic`, `sfmUnifKernel`, `sfmUnifPathLaw`,
  `hasSum_exp_smul_sfmUnifStochastic_apply`, `invariant_sfmUnifKernel_iff`: drift & uniformization.
* `ProbabilityTheory.sfmRateVec`, `IsFluidRateSplit`, `fluidCPos`, `fluidAbsCNeg`, `sfmBlockPP`..
  `sfmBlock00`, `sfmBlockNonpos`, `sfmBlockActive`, `sfmFromActiveBlocks`, `sfmFromBlocks`,
  `sfmDualEquiv`, `sfmDualGen`: rates, nine blocks, and sign-reversal duality.

## References

* Anna Aksamit, Małgorzata M. O'Reilly, Zbigniew Palmowski, *Sensitivity analysis of Stochastic
  Fluid Models: Stationary and transient quantities with applications*, arXiv:2605.21209 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sample-path fluid trajectories, Skorokhod reflection, and uniformization -/

section SamplePathTrajectories
variable {S : Type*} (z : ℝ) (r : S → ℝ) (φ : ℝ → S)

/-- Unbounded fluid trajectory $\widetilde{X}(t) = z + \int_0^t r(\varphi(u))\,\mathrm{d}u$. -/
noncomputable def sfmUnboundedLevel (t : ℝ) : ℝ := z + ∫ u in (0 : ℝ)..t, r (φ u)

lemma sfmUnboundedLevel_def (t : ℝ) :
    sfmUnboundedLevel z r φ t = z + ∫ u in (0 : ℝ)..t, r (φ u) := rfl

@[simp, grind =] lemma sfmUnboundedLevel_zero : sfmUnboundedLevel z r φ 0 = z := by
  simp [sfmUnboundedLevel_def]

/-- Running infimum $\underline{X}(t) = \inf_{u \in [0, t]} \widetilde{X}(u)$. -/
noncomputable def sfmRunningInf (t : ℝ) : ℝ := sInf ((sfmUnboundedLevel z r φ) '' Set.Icc 0 t)

lemma sfmRunningInf_def (t : ℝ) :
    sfmRunningInf z r φ t = sInf ((sfmUnboundedLevel z r φ) '' Set.Icc 0 t) := rfl

@[simp, grind =] lemma sfmRunningInf_zero : sfmRunningInf z r φ 0 = z := by
  simp [sfmRunningInf_def, Set.Icc_self]

/-- Skorokhod zero-reflected level $X(t) = \widetilde{X}(t) - \min(0, \underline{X}(t))$. -/
noncomputable def sfmReflectedLevel (t : ℝ) : ℝ :=
  sfmUnboundedLevel z r φ t - min 0 (sfmRunningInf z r φ t)

lemma sfmReflectedLevel_def (t : ℝ) :
    sfmReflectedLevel z r φ t = sfmUnboundedLevel z r φ t - min 0 (sfmRunningInf z r φ t) := rfl

@[simp, grind =] lemma sfmReflectedLevel_zero : sfmReflectedLevel z r φ 0 = max z 0 := by
  rw [sfmReflectedLevel_def, sfmUnboundedLevel_zero, sfmRunningInf_zero]
  rcases le_total z 0 with hz | hz <;> simp [hz]

lemma sfmReflectedLevel_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    sfmReflectedLevel z r φ 0 = z := by rw [sfmReflectedLevel_zero, max_eq_left hz]

variable {z r φ}

/-- Continuity of `ProbabilityTheory.sfmUnboundedLevel` on $[0, T]$ under integrability. -/
theorem continuousOn_sfmUnboundedLevel {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable (fun u ↦ r (φ u)) volume 0 T) :
    ContinuousOn (sfmUnboundedLevel z r φ) (Set.Icc 0 T) :=
  continuousOn_const.add (by simpa only [Set.uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc)

/-- Lower bound $\underline{X}(t) \le \widetilde{X}(u)$ for all $0 \le u \le t$. -/
theorem sfmRunningInf_le_sfmUnboundedLevel {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (hint : IntervalIntegrable (fun x ↦ r (φ x)) volume 0 t) :
    sfmRunningInf z r φ t ≤ sfmUnboundedLevel z r φ u :=
  csInf_le (isCompact_Icc.image_of_continuousOn
    (continuousOn_sfmUnboundedLevel (hu.trans hut) hint)).bddBelow ⟨u, ⟨hu, hut⟩, rfl⟩

/-- Nonnegativity $X(t) \ge 0$ of the Skorokhod-reflected level for every $t \ge 0$. -/
theorem sfmReflectedLevel_nonneg {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun u ↦ r (φ u)) volume 0 t) : 0 ≤ sfmReflectedLevel z r φ t := by
  have hle : min 0 (sfmRunningInf z r φ t) ≤ sfmUnboundedLevel z r φ t :=
    (min_le_right 0 _).trans (sfmRunningInf_le_sfmUnboundedLevel ht le_rfl hint)
  rw [sfmReflectedLevel_def]; linarith

/-- **Skorokhod Reflection Minimality**: any nonnegative process $Y$ with $Y(0) \ge z$ whose
increments dominate those of $\widetilde{X}$ satisfies $X(t) \le Y(t)$ for all $t \ge 0$. -/
theorem sfmReflectedLevel_le_of_increment_le {Y : ℝ → ℝ} (hYnn : ∀ s, 0 ≤ s → 0 ≤ Y s)
    (hY0 : z ≤ Y 0) (hinc : ∀ u v, 0 ≤ u → u ≤ v →
      sfmUnboundedLevel z r φ v - sfmUnboundedLevel z r φ u ≤ Y v - Y u)
    {t : ℝ} (ht : 0 ≤ t) : sfmReflectedLevel z r φ t ≤ Y t := by
  have h0 := hinc 0 t le_rfl ht; rw [sfmUnboundedLevel_zero] at h0
  have hleInf : sfmUnboundedLevel z r φ t - Y t ≤ sfmRunningInf z r φ t := by
    refine le_csInf ⟨sfmUnboundedLevel z r φ 0, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; linarith [hinc u t hu.1 hu.2, hYnn u hu.1]
  rw [sfmReflectedLevel_def];
    linarith [le_min (by linarith : sfmUnboundedLevel z r φ t - Y t ≤ 0) hleInf]

/-- Exact affine evolution of $\widetilde{X}$ on a phase-constant right interval $[t,
  t + \delta)$. -/
theorem sfmUnboundedLevel_eq_add_of_const_on_Ico {t δ u : ℝ} {i : S}
    (h0t : IntervalIntegrable (fun x ↦ r (φ x)) volume 0 t)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) (hu : u ∈ Set.Ico t (t + δ)) :
    sfmUnboundedLevel z r φ u = sfmUnboundedLevel z r φ t + (u - t) * r i := by
  have hcon : Set.EqOn (fun x ↦ r (φ x)) (fun _ ↦ r i) (Set.uIcc t u) := fun x hx ↦ by
    rw [Set.uIcc_of_le hu.1, Set.mem_Icc] at hx; dsimp only
    rw [hconst x ⟨hx.1, hx.2.trans_lt hu.2⟩]
  have hsub := (intervalIntegrable_const (μ := volume) (c := r i)).congr
    (hcon.symm.mono Set.uIoc_subset_uIcc)
  rw [sfmUnboundedLevel_def, ← intervalIntegral.integral_add_adjacent_intervals h0t hsub,
    intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul,
    sfmUnboundedLevel_def]; ring

private lemma hasDerivWithinAt_const_add_mul {f : ℝ → ℝ} {t δ a m : ℝ} (hδ : 0 < δ) (h0 : f t = a)
    (heq : ∀ u, t ≤ u → u < t + δ → f u = a + (u - t) * m) :
    HasDerivWithinAt f m (Set.Ici t) t := by
  have hid : HasDerivWithinAt (fun u : ℝ ↦ u - t) 1 (Set.Ici t) t :=
    (hasDerivWithinAt_id t (Set.Ici t)).sub_const t
  have hd : HasDerivWithinAt (fun u : ℝ ↦ a + (u - t) * m) m (Set.Ici t) t :=
    ((hasDerivWithinAt_const t (Set.Ici t) a).add (hid.mul_const m)).congr_deriv
      ((zero_add (1 * m)).trans (one_mul m))
  refine hd.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr ?_) (by simp [h0])
  filter_upwards [eventually_lt_nhds (lt_add_of_pos_right t hδ)] with u hu hut; exact heq u hut hu

/-- **Exact Right-Hand ODE `(SFM2)`**: when $\varphi \equiv i$ on $[t, t + \delta)$,
$\frac{\mathrm{d}^+ \widetilde{X}}{\mathrm{d}t}(t) = r(i)$. -/
theorem hasDerivWithinAt_sfmUnboundedLevel {t δ : ℝ} {i : S}
    (h0t : IntervalIntegrable (fun x ↦ r (φ x)) volume 0 t) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) :
    HasDerivWithinAt (sfmUnboundedLevel z r φ) (r i) (Set.Ici t) t :=
  hasDerivWithinAt_const_add_mul hδ rfl fun _ hut hu ↦
    sfmUnboundedLevel_eq_add_of_const_on_Ico h0t hconst ⟨hut, hu⟩

/-- Exact running-infimum step identity on a phase-constant right interval $[t, t + \delta)$. -/
theorem sfmRunningInf_add_eq_min_of_const_on_Ico {t δ h : ℝ} {i : S} (ht : 0 ≤ t)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun x ↦ r (φ x)) volume 0 T)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) (hh0 : 0 ≤ h) (hhδ : h < δ) :
    sfmRunningInf z r φ (t + h) =
      min (sfmRunningInf z r φ t) (sfmUnboundedLevel z r φ t + min 0 (h * r i)) := by
  have hcon := continuousOn_sfmUnboundedLevel (z := z) (add_nonneg ht hh0)
    (hint _ (add_nonneg ht hh0))
  have hb1 : BddBelow ((sfmUnboundedLevel z r φ) '' Set.Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn
      (hcon.mono (Set.Icc_subset_Icc_right (le_add_of_nonneg_right hh0)))).bddBelow
  have hb2 : BddBelow ((sfmUnboundedLevel z r φ) '' Set.Icc t (t + h)) :=
    (isCompact_Icc.image_of_continuousOn (hcon.mono (Set.Icc_subset_Icc_left ht))).bddBelow
  have hne1 : ((sfmUnboundedLevel z r φ) '' Set.Icc 0 t).Nonempty := ⟨_, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩
  have hne2 : ((sfmUnboundedLevel z r φ) '' Set.Icc t (t + h)).Nonempty :=
    ⟨_, ⟨t, ⟨le_rfl, le_add_of_nonneg_right hh0⟩, rfl⟩⟩
  rw [sfmRunningInf_def, ← Set.Icc_union_Icc_eq_Icc ht (le_add_of_nonneg_right hh0),
    Set.image_union, csInf_union hb1 hne1 hb2 hne2]; congr 1
  refine le_antisymm ?_ (le_csInf hne2 ?_)
  · rcases le_total 0 (r i) with hr | hr
    · rw [min_eq_left (mul_nonneg hh0 hr), add_zero]
      exact csInf_le hb2 ⟨t, ⟨le_rfl, le_add_of_nonneg_right hh0⟩, rfl⟩
    · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh0 hr)]
      refine (csInf_le hb2 ⟨t + h, ⟨le_add_of_nonneg_right hh0, le_rfl⟩, rfl⟩).trans_eq ?_
      rw [sfmUnboundedLevel_eq_add_of_const_on_Ico (hint t ht) hconst (δ := δ)
        ⟨le_add_of_nonneg_right hh0, by linarith⟩]; ring
  · rintro _ ⟨u, hu, rfl⟩
    rw [sfmUnboundedLevel_eq_add_of_const_on_Ico (hint t ht) hconst (δ := δ) ⟨hu.1,
      by linarith [hu.2]⟩]
    rcases le_total 0 (r i) with hr | hr
    · linarith [min_le_left (0 : ℝ) (h * r i), mul_nonneg (sub_nonneg.mpr hu.1) hr]
    · linarith [min_le_right (0 : ℝ) (h * r i),
        mul_le_mul_of_nonpos_right (by linarith [hu.2] : u - t ≤ h) hr]

/-- Interior affine step formula for the Skorokhod-reflected level when $X(t) > 0$. -/
theorem sfmReflectedLevel_add_eq_of_pos {t δ h : ℝ} {i : S} (ht : 0 ≤ t)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun x ↦ r (φ x)) volume 0 T)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) (_hpos : 0 < sfmReflectedLevel z r φ t)
    (hh0 : 0 ≤ h) (hhlt : h < min δ (sfmReflectedLevel z r φ t / (|r i| + 1))) :
    sfmReflectedLevel z r φ (t + h) = sfmReflectedLevel z r φ t + h * r i := by
  have hhδ : h < δ := hhlt.trans_le (min_le_left _ _)
  have hhlv : h * |r i| < sfmReflectedLevel z r φ t := by
    nlinarith [(lt_div_iff₀ (show (0 : ℝ) < |r i| + 1 by positivity)).mp
      (hhlt.trans_le (min_le_right _ _)), hh0]
  have hmin : -(h * |r i|) ≤ min 0 (h * r i) :=
    le_min (by nlinarith [hh0, abs_nonneg (r i)]) (by nlinarith [neg_abs_le (r i), hh0])
  have hneg_le : min 0 (sfmRunningInf z r φ t) ≤ sfmUnboundedLevel z r φ t + min 0 (h * r i) := by
    rw [sfmReflectedLevel_def] at hhlv; linarith
  have hrun : min 0 (sfmRunningInf z r φ (t + h)) = min 0 (sfmRunningInf z r φ t) := by
    rw [sfmRunningInf_add_eq_min_of_const_on_Ico ht hint hconst hh0 hhδ, ← min_assoc]
    exact min_eq_left hneg_le
  have hub := sfmUnboundedLevel_eq_add_of_const_on_Ico (z := z) (u := t + h) (δ := δ) (hint t ht)
    hconst ⟨le_add_of_nonneg_right hh0, by linarith⟩
  rw [sfmReflectedLevel_def, hrun, hub, sfmReflectedLevel_def]; ring

/-- Boundary step formula for the Skorokhod-reflected level when $X(t) = 0$. -/
theorem sfmReflectedLevel_add_eq_of_zero {t δ h : ℝ} {i : S} (ht : 0 ≤ t)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun x ↦ r (φ x)) volume 0 T)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) (hzero : sfmReflectedLevel z r φ t = 0)
    (hh0 : 0 ≤ h) (hhδ : h < δ) : sfmReflectedLevel z r φ (t + h) = h * max 0 (r i) := by
  have hmin_eq : min 0 (sfmRunningInf z r φ t) = sfmUnboundedLevel z r φ t := by
    rw [sfmReflectedLevel_def] at hzero; linarith
  have hrun : min 0 (sfmRunningInf z r φ (t + h))
    = sfmUnboundedLevel z r φ t + min 0 (h * r i) := by
    rw [sfmRunningInf_add_eq_min_of_const_on_Ico ht hint hconst hh0 hhδ, ← min_assoc, hmin_eq]
    exact min_eq_right (by linarith [min_le_left (0 : ℝ) (h * r i)])
  have hub := sfmUnboundedLevel_eq_add_of_const_on_Ico (z := z) (u := t + h) (δ := δ) (hint t ht)
    hconst ⟨le_add_of_nonneg_right hh0, by linarith⟩
  rw [sfmReflectedLevel_def, hrun, hub]
  rcases le_total 0 (r i) with hr | hr
  · simp [min_eq_left (mul_nonneg hh0 hr), max_eq_right hr]
  · simp [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hh0 hr), max_eq_left hr]

/-- **Interior Right-Hand ODE `(SFM1)`**: if $X(t) > 0$ and $\varphi \equiv i$ on $[t, t + \delta)$,
then $\frac{\mathrm{d}^+ X}{\mathrm{d}t}(t) = r(i)$. -/
theorem hasDerivWithinAt_sfmReflectedLevel_of_pos {t δ : ℝ} {i : S} (ht : 0 ≤ t)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun x ↦ r (φ x)) volume 0 T) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) (hpos : 0 < sfmReflectedLevel z r φ t) :
    HasDerivWithinAt (sfmReflectedLevel z r φ) (r i) (Set.Ici t) t :=
  hasDerivWithinAt_const_add_mul
    (lt_min hδ (div_pos hpos (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one))) rfl
    fun u hut hu ↦ by
      simpa [add_sub_cancel] using sfmReflectedLevel_add_eq_of_pos ht hint hconst hpos
        (sub_nonneg.mpr hut) (sub_lt_iff_lt_add'.mpr hu)

/-- **Boundary Right-Hand ODE `(SFM1)`**: if $X(t) = 0$ and $\varphi \equiv i$ on $[t, t + \delta)$,
then $\frac{\mathrm{d}^+ X}{\mathrm{d}t}(t) = \max(0, r(i))$. -/
theorem hasDerivWithinAt_sfmReflectedLevel_of_zero {t δ : ℝ} {i : S} (ht : 0 ≤ t)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun x ↦ r (φ x)) volume 0 T) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) (hzero : sfmReflectedLevel z r φ t = 0) :
    HasDerivWithinAt (sfmReflectedLevel z r φ) (max 0 (r i)) (Set.Ici t) t :=
  hasDerivWithinAt_const_add_mul hδ hzero fun u hut hu ↦ by
    simpa [hzero, add_sub_cancel] using sfmReflectedLevel_add_eq_of_zero ht hint hconst hzero
      (sub_nonneg.mpr hut) (sub_lt_iff_lt_add'.mpr hu)

/-- Unified Skorokhod-reflected right-hand ODE `(SFM1)` combining interior and boundary cases. -/
theorem hasDerivWithinAt_sfmReflectedLevel {t δ : ℝ} {i : S} (ht : 0 ≤ t)
    (hint : ∀ T, 0 ≤ T → IntervalIntegrable (fun x ↦ r (φ x)) volume 0 T) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Ico t (t + δ), φ x = i) :
    HasDerivWithinAt (sfmReflectedLevel z r φ)
      (if 0 < sfmReflectedLevel z r φ t then r i else max 0 (r i)) (Set.Ici t) t := by
  split_ifs with hpos
  · exact hasDerivWithinAt_sfmReflectedLevel_of_pos ht hint hδ hconst hpos
  · exact hasDerivWithinAt_sfmReflectedLevel_of_zero ht hint hδ hconst
      (le_antisymm (not_lt.mp hpos) (sfmReflectedLevel_nonneg ht (hint t ht)))

end SamplePathTrajectories

section DriftAndUniformization
variable {S : Type*} [Fintype S]

/-- Stationary mean fluid drift $\mu(r, \nu) = \sum_{i \in S} r(i)\,\nu(i)$. -/
def sfmDrift (r ν : S → ℝ) : ℝ := ∑ i : S, r i * ν i

lemma sfmDrift_def (r ν : S → ℝ) : sfmDrift r ν = ∑ i : S, r i * ν i := rfl

@[simp, grind =] lemma sfmDrift_zero_left (ν : S → ℝ) : sfmDrift (0 : S → ℝ) ν = 0 := by
  simp [sfmDrift_def]

@[simp, grind =] lemma sfmDrift_zero_right (r : S → ℝ) : sfmDrift r (0 : S → ℝ) = 0 := by
  simp [sfmDrift_def]

lemma sfmDrift_add_right (r ν₁ ν₂ : S → ℝ) :
    sfmDrift r (ν₁ + ν₂) = sfmDrift r ν₁ + sfmDrift r ν₂ := by
  simp only [sfmDrift_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma sfmDrift_smul_right (r : S → ℝ) (c : ℝ) (ν : S → ℝ) :
    sfmDrift r (c • ν) = c * sfmDrift r ν := by
  simp only [sfmDrift_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- If $\nu \ge 0$, $\sum_i \nu_i = 1$, and $|r_i| \le M$, then $|\mu(r, \nu)| \le M$. -/
theorem abs_sfmDrift_le_of_nonneg_sum_eq_one {r ν : S → ℝ} {M : ℝ} (hnn : ∀ i, 0 ≤ ν i)
    (hsum : ∑ i, ν i = 1) (hM : ∀ i, |r i| ≤ M) : |sfmDrift r ν| ≤ M := by
  rw [sfmDrift_def]
  calc |∑ i : S, r i * ν i| ≤ ∑ i : S, |r i * ν i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : S, |r i| * ν i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hnn i)]
    _ ≤ ∑ i : S, M * ν i := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (hnn i)
    _ = M := by rw [← Finset.mul_sum, hsum, mul_one]

/-- On a nonempty finite space, $|\mu(r, \nu)| \le \max_{i} |r(i)|$ for any probability $\nu$. -/
theorem abs_sfmDrift_le_sup' [Nonempty S] {r ν : S → ℝ} (hnn : ∀ i, 0 ≤ ν i)
    (hsum : ∑ i, ν i = 1) :
    |sfmDrift r ν| ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|) :=
  abs_sfmDrift_le_of_nonneg_sum_eq_one hnn hsum fun i ↦ Finset.le_sup' (fun j ↦ |r j|) (mem_univ i)

section Uniformization
variable [DecidableEq S] {T : Matrix S S ℝ} (hT : T.IsMarkovGenerator) {q : ℝ} (hq : 0 < q)
  (hbound : ∀ i, Matrix.departureRate T i ≤ q)

/-- `ℝ≥0`-valued row-stochastic uniformized transition matrix $P_q = I + q^{-1} T$. -/
noncomputable def sfmUnifStochastic : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (T.uniformizedChain q i j), by
    have hstoch := Matrix.isStochasticMatrix_uniformizedChain hT hq hbound
    rw [Matrix.mem_rowStochastic_iff_sum]; refine ⟨fun _ _ ↦ NNReal.zero_le_coe, fun i ↦ ?_⟩
    apply NNReal.coe_injective; rw [NNReal.coe_sum, NNReal.coe_one, ← hstoch.row_sum i]
    exact Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (hstoch.nonneg i j)⟩

lemma sfmUnifStochastic_def : (sfmUnifStochastic hT hq hbound).val =
    Matrix.of fun i j ↦ Real.toNNReal (T.uniformizedChain q i j) := rfl

lemma sfmUnifStochastic_coe_apply (i j : S) :
    (sfmUnifStochastic hT hq hbound).val i j = Real.toNNReal (T.uniformizedChain q i j) := rfl

@[simp, grind =] lemma sfmUnifStochastic_toReal_apply (i j : S) :
    ((sfmUnifStochastic hT hq hbound).val i j : ℝ) = T.uniformizedChain q i j :=
  Real.coe_toNNReal _ ((Matrix.isStochasticMatrix_uniformizedChain hT hq hbound).nonneg i j)

private lemma sfmUnifStochastic_pow_toReal (n : ℕ) (i j : S) :
    (((sfmUnifStochastic hT hq hbound ^ n).val i j : ℝ≥0) : ℝ)
      = (T.uniformizedChain q ^ n) i j := by
  have hmap : (((sfmUnifStochastic hT hq hbound).val : Matrix S S ℝ≥0).map
      (NNReal.toRealHom : ℝ≥0 →+* ℝ)) = T.uniformizedChain q := by
    ext a b; simp [sfmUnifStochastic_toReal_apply]
  have hpow := congr_arg (· ^ n) hmap
  rw [← Matrix.map_pow, ← SubmonoidClass.coe_pow] at hpow; exact congr_fun (congr_fun hpow i) j

/-- Markov kernel on $S$ induced by the uniformized stochastic matrix $P_q$. -/
noncomputable def sfmUnifKernel [MeasurableSpace S] [MeasurableSingletonClass S] : Kernel S S :=
  Matrix.rowStochastic.toKernel (sfmUnifStochastic hT hq hbound)

lemma sfmUnifKernel_def [MeasurableSpace S] [MeasurableSingletonClass S] :
    sfmUnifKernel hT hq hbound
      = Matrix.rowStochastic.toKernel (sfmUnifStochastic hT hq hbound) := rfl

instance [MeasurableSpace S] [MeasurableSingletonClass S] :
    IsMarkovKernel (sfmUnifKernel hT hq hbound) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel (sfmUnifStochastic hT hq hbound)))

@[simp, grind =] lemma sfmUnifKernel_apply_singleton [MeasurableSpace S]
    [MeasurableSingletonClass S] (i j : S) :
    sfmUnifKernel hT hq hbound i {j} = ENNReal.ofReal (T.uniformizedChain q i j) := by
  rw [sfmUnifKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, sfmUnifStochastic_coe_apply,
    ENNReal.ofReal]

/-- Uniformized discrete-time Markov chain path law $\mathbf{P}^{T,
  q}_{\nu_0}$ on $S^{\mathbb{N}}$. -/
noncomputable def sfmUnifPathLaw [MeasurableSpace S] [MeasurableSingletonClass S] (ν₀ : Measure S) :
    Measure (ℕ → S) := markovChainLaw ν₀ (sfmUnifKernel hT hq hbound)

lemma sfmUnifPathLaw_def [MeasurableSpace S] [MeasurableSingletonClass S] (ν₀ : Measure S) :
    sfmUnifPathLaw hT hq hbound ν₀ = markovChainLaw ν₀ (sfmUnifKernel hT hq hbound) := rfl

/-- Exact finite-prefix cylinder probability formula for `ProbabilityTheory.sfmUnifPathLaw`. -/
theorem sfmUnifPathLaw_prefix_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν₀ : Measure S) (n : ℕ) (w : Fin (n + 1) → S) :
    ((sfmUnifPathLaw hT hq hbound ν₀).map fun ω (i : Fin (n + 1)) ↦ ω i.val) {w} =
      ν₀ {w 0} * ∏ i : Fin n, ENNReal.ofReal (T.uniformizedChain q (w i.castSucc) (w i.succ)) := by
  rw [sfmUnifPathLaw_def, markovChainLaw_map_prefix_apply_singleton];
    simp_rw [sfmUnifKernel_apply_singleton]

/-- Exact $n$-step marginal probability $\mathbf{P}^{T, q}_{\nu_0}(\{\omega : \omega_n = y\})$. -/
theorem sfmUnifPathLaw_eval_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν₀ : Measure S) (n : ℕ) (y : S) :
    sfmUnifPathLaw hT hq hbound ν₀ {ω | ω n = y} =
      ∑ x : S, ν₀ {x} * ENNReal.ofReal ((T.uniformizedChain q ^ n) x y) := by
  rw [sfmUnifPathLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp, sfmUnifKernel_def,
    ← Matrix.rowStochastic.toKernel_pow,
    Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _), lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.rowStochastic.toKernel_apply_singleton, mul_comm,
    ← sfmUnifStochastic_pow_toReal hT hq hbound n x y, ENNReal.ofReal]; simp

/-- Entrywise Poisson uniformization series for `NormedSpace.exp (t • T)`. -/
theorem hasSum_exp_smul_sfmUnifStochastic_apply (t : ℝ) (i j : S) :
    HasSum (fun n : ℕ ↦ Real.exp (-(q * t)) * ((q * t) ^ n / (n.factorial : ℝ)) *
        (((sfmUnifStochastic hT hq hbound ^ n).val i j : ℝ≥0) : ℝ))
      (NormedSpace.exp (t • T) i j) :=
  (Matrix.hasSum_exp_smul_uniformizedChain_apply T hq.ne' t i j).congr_fun fun n ↦ by
    rw [sfmUnifStochastic_pow_toReal hT hq hbound n i j]

/-- Invariance of a finite measure $\nu$ under $\kappa_{T, q}$ holds iff $\nu^\top T = 0$. -/
theorem invariant_sfmUnifKernel_iff [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsFiniteMeasure ν] :
    (sfmUnifKernel hT hq hbound).Invariant ν ↔ (fun i ↦ (ν {i}).toReal) ᵥ* T = 0 := by
  rw [sfmUnifKernel_def, Matrix.rowStochastic.invariant_toKernel_iff_vecMul,
    ← Matrix.isStationaryMeasure_uniformizedChain_iff T hq.ne' (fun i ↦ (ν {i}).toReal),
    ProbabilityTheory.isStationaryMeasure_iff]
  have hcast : ∀ f : S → ℝ≥0, ((fun i ↦ (f i : ℝ)) ᵥ* T.uniformizedChain q =
      fun i ↦ (f i : ℝ)) ↔ f ᵥ* (sfmUnifStochastic hT hq hbound).val = f := fun f ↦ by
    constructor <;> intro h <;> ext i
    · simpa [Matrix.vecMul, dotProduct, sfmUnifStochastic_toReal_apply] using congr_fun h i
    · simpa [Matrix.vecMul, dotProduct, sfmUnifStochastic_toReal_apply] using
        congr_arg (fun r : ℝ≥0 ↦ (r : ℝ)) (congr_fun h i)
  exact (hcast (fun i ↦ (ν {i}).toNNReal)).symm

end Uniformization
end DriftAndUniformization

/-! ### 2. Partitioned state space, rate matrices, nine-block projections, and duality -/

section PartitionedBlocksAndRates
variable {Spos Sneg Szero : Type*}

/-- Signed fluid-rate vector on $(\mathcal{S}_+ \oplus \mathcal{S}_-) \oplus \mathcal{S}_0$. -/
def sfmRateVec (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) : (Spos ⊕ Sneg) ⊕ Szero → ℝ
  | .inl (.inl i) => cPos i | .inl (.inr j) => cNeg j | .inr _ => 0

lemma sfmRateVec_def (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (x : (Spos ⊕ Sneg) ⊕ Szero) :
    sfmRateVec cPos cNeg x = match x with
      | .inl (.inl i) => cPos i | .inl (.inr j) => cNeg j | .inr _ => 0 := rfl

@[simp, grind =] lemma sfmRateVec_pos (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (i : Spos) :
    (@sfmRateVec Spos Sneg Szero cPos cNeg (.inl (.inl i))) = cPos i := rfl

@[simp, grind =] lemma sfmRateVec_neg (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (j : Sneg) :
    (@sfmRateVec Spos Sneg Szero cPos cNeg (.inl (.inr j))) = cNeg j := rfl

@[simp, grind =] lemma sfmRateVec_zero (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (k : Szero) :
    sfmRateVec cPos cNeg (.inr k) = 0 := rfl

/-- Expansion of `ProbabilityTheory.sfmDrift` on the partitioned phase space. -/
theorem sfmDrift_sfmRateVec [Fintype Spos] [Fintype Sneg] [Fintype Szero] (cPos : Spos → ℝ)
    (cNeg : Sneg → ℝ) (ν : (Spos ⊕ Sneg) ⊕ Szero → ℝ) :
    sfmDrift (sfmRateVec cPos cNeg) ν =
      ∑ i : Spos, cPos i * ν (.inl (.inl i)) + ∑ j : Sneg, cNeg j * ν (.inl (.inr j)) := by
  simp [sfmDrift_def, Fintype.sum_sum_type]

/-- Validity predicate requiring $c_+(i) > 0$ on $\mathcal{S}_+$ and $c_-(j) < 0$ on
  $\mathcal{S}_-$. -/
def IsFluidRateSplit (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) : Prop :=
  (∀ i, 0 < cPos i) ∧ (∀ j, cNeg j < 0)

@[simp, grind =] lemma isFluidRateSplit_iff {cPos : Spos → ℝ} {cNeg : Sneg → ℝ} :
    IsFluidRateSplit cPos cNeg ↔ (∀ i, 0 < cPos i) ∧ (∀ j, cNeg j < 0) := Iff.rfl

lemma IsFluidRateSplit.pos {cPos : Spos → ℝ} {cNeg : Sneg → ℝ} (h : IsFluidRateSplit cPos cNeg)
    (i : Spos) : 0 < cPos i := h.1 i

lemma IsFluidRateSplit.neg {cPos : Spos → ℝ} {cNeg : Sneg → ℝ} (h : IsFluidRateSplit cPos cNeg)
    (j : Sneg) : cNeg j < 0 := h.2 j

section DiagonalRateMatrices
section PosRate
variable [DecidableEq Spos] (cPos : Spos → ℝ)
/-- Diagonal positive-rate matrix $C_+ = \mathrm{diag}(c_+)$ on $\mathcal{S}_+$. -/
def fluidCPos : Matrix Spos Spos ℝ := Matrix.diagonal cPos

lemma fluidCPos_def : fluidCPos cPos = Matrix.diagonal cPos := rfl

@[simp, grind =] lemma fluidCPos_diag (i : Spos) : fluidCPos cPos i i = cPos i
  := by simp [fluidCPos_def]

@[simp, grind =] lemma fluidCPos_of_ne {i₁ i₂ : Spos} (h : i₁ ≠ i₂) :
    fluidCPos cPos i₁ i₂ = 0 := by simp [fluidCPos_def, h]

@[simp, grind =] lemma fluidCPos_map_ofReal :
    (fluidCPos cPos).map Complex.ofRealHom = Matrix.diagonal (fun i ↦ (cPos i : ℂ)) := by
  rw [fluidCPos_def, Matrix.diagonal_map (RingHom.map_zero _)]; rfl

/-- Invertibility of $C_+$ whenever $c_+(i) \ne 0$ for all $i$. -/
theorem isUnit_fluidCPos [Fintype Spos] {cPos : Spos → ℝ} (hc : ∀ i, cPos i ≠ 0) :
    IsUnit (fluidCPos cPos) := by
  rw [fluidCPos_def, Matrix.isUnit_diagonal];
    exact Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (hc i)

theorem isUnit_map_ofReal_fluidCPos [Fintype Spos] {cPos : Spos → ℝ} (hc : ∀ i, cPos i ≠ 0) :
    IsUnit ((fluidCPos cPos).map Complex.ofRealHom) := by
  rw [fluidCPos_map_ofReal, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hc i))

lemma inv_fluidCPos [Fintype Spos] {cPos : Spos → ℝ} (hc : ∀ i, cPos i ≠ 0) :
    (fluidCPos cPos)⁻¹ = Matrix.diagonal (fun i ↦ (cPos i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [fluidCPos_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, hc]

@[simp, grind =] lemma inv_fluidCPos_mul_apply [Fintype Spos] {p : Type*} {cPos : Spos → ℝ}
    (hc : ∀ i, cPos i ≠ 0) (A : Matrix Spos p ℝ) (i : Spos) (k : p) :
    ((fluidCPos cPos)⁻¹ * A) i k = (cPos i)⁻¹ * A i k := by
  rw [inv_fluidCPos hc, Matrix.diagonal_mul]

@[grind =] lemma map_ofReal_inv_fluidCPos_mul_apply [Fintype Spos] {p : Type*}
    {cPos : Spos → ℝ} (hc : ∀ i, cPos i ≠ 0) (A : Matrix Spos p ℂ) (i : Spos) (k : p) :
    (((fluidCPos cPos).map Complex.ofRealHom)⁻¹ * A) i k = ((cPos i : ℂ))⁻¹ * A i k := by
  have hinv : ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ =
      Matrix.diagonal (fun a ↦ ((cPos a : ℂ))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [fluidCPos_map_ofReal, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b <;>
      simp [hab, Matrix.one_apply, Complex.ofReal_ne_zero.mpr (hc _)]
  rw [hinv, Matrix.diagonal_mul]

/-- Entrywise nonnegativity of $C_+^{-1}$ under `IsFluidRateSplit`. -/
theorem isEntrywiseNonneg_inv_fluidCPos [Fintype Spos] {cPos : Spos → ℝ} {cNeg : Sneg → ℝ}
    (hc : IsFluidRateSplit cPos cNeg) : ((fluidCPos cPos)⁻¹).IsEntrywiseNonneg := by
  rw [inv_fluidCPos fun i ↦ (hc.pos i).ne']
  exact Matrix.IsEntrywiseNonneg.diagonal fun i ↦ inv_nonneg.mpr (hc.pos i).le
end PosRate

section NegRate
variable [DecidableEq Sneg] (cNeg : Sneg → ℝ)
/-- Diagonal negative-rate magnitude matrix $|C_-| = \mathrm{diag}(|c_-|)$ on $\mathcal{S}_-$. -/
def fluidAbsCNeg : Matrix Sneg Sneg ℝ := Matrix.diagonal (fun j ↦ |cNeg j|)

lemma fluidAbsCNeg_def : fluidAbsCNeg cNeg = Matrix.diagonal (fun j ↦ |cNeg j|) := rfl

@[simp, grind =] lemma fluidAbsCNeg_diag (j : Sneg) : fluidAbsCNeg cNeg j j = |cNeg j| := by
  simp [fluidAbsCNeg_def]

@[simp, grind =] lemma fluidAbsCNeg_of_ne {j₁ j₂ : Sneg} (h : j₁ ≠ j₂) :
    fluidAbsCNeg cNeg j₁ j₂ = 0 := by simp [fluidAbsCNeg_def, h]

@[simp, grind =] lemma fluidAbsCNeg_map_ofReal : (fluidAbsCNeg cNeg).map Complex.ofRealHom =
    Matrix.diagonal (fun j ↦ ((|cNeg j| : ℝ) : ℂ)) := by
  rw [fluidAbsCNeg_def, Matrix.diagonal_map (RingHom.map_zero _)]; rfl

/-- Invertibility of $|C_-|$ whenever $c_-(j) \ne 0$ for all $j$. -/
theorem isUnit_fluidAbsCNeg [Fintype Sneg] {cNeg : Sneg → ℝ} (hc : ∀ j, cNeg j ≠ 0) :
    IsUnit (fluidAbsCNeg cNeg) := by
  rw [fluidAbsCNeg_def, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr (abs_ne_zero.mpr (hc j))

theorem isUnit_map_ofReal_fluidAbsCNeg [Fintype Sneg] {cNeg : Sneg → ℝ} (hc : ∀ j, cNeg j ≠ 0) :
    IsUnit ((fluidAbsCNeg cNeg).map Complex.ofRealHom) := by
  rw [fluidAbsCNeg_map_ofReal, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun j ↦
    isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hc j)))

lemma inv_fluidAbsCNeg [Fintype Sneg] {cNeg : Sneg → ℝ} (hc : ∀ j, cNeg j ≠ 0) :
    (fluidAbsCNeg cNeg)⁻¹ = Matrix.diagonal (fun j ↦ |cNeg j|⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [fluidAbsCNeg_def, Matrix.diagonal_mul_diagonal]
  ext j₁ j₂; by_cases hj : j₁ = j₂ <;> simp [hj, Matrix.one_apply, hc]

@[simp, grind =] lemma inv_fluidAbsCNeg_mul_apply [Fintype Sneg] {p : Type*} {cNeg : Sneg → ℝ}
    (hc : ∀ j, cNeg j ≠ 0) (A : Matrix Sneg p ℝ) (j : Sneg) (k : p) :
    ((fluidAbsCNeg cNeg)⁻¹ * A) j k = |cNeg j|⁻¹ * A j k := by
  rw [inv_fluidAbsCNeg hc, Matrix.diagonal_mul]

@[grind =] lemma map_ofReal_inv_fluidAbsCNeg_mul_apply [Fintype Sneg] {p : Type*}
    {cNeg : Sneg → ℝ} (hc : ∀ j, cNeg j ≠ 0) (A : Matrix Sneg p ℂ) (j : Sneg) (k : p) :
    (((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ * A) j k = (((|cNeg j| : ℝ) : ℂ))⁻¹ * A j k := by
  have hinv : ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ =
      Matrix.diagonal (fun a ↦ (((|cNeg a| : ℝ) : ℂ))⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [fluidAbsCNeg_map_ofReal, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b <;>
      simp [hab, Matrix.one_apply, Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hc _))]
  rw [hinv, Matrix.diagonal_mul]

/-- Entrywise nonnegativity of $|C_-|^{-1}$. -/
theorem isEntrywiseNonneg_inv_fluidAbsCNeg [Fintype Sneg] :
    ((fluidAbsCNeg cNeg)⁻¹).IsEntrywiseNonneg := by
  by_cases hc : ∀ j, cNeg j ≠ 0
  · rw [inv_fluidAbsCNeg hc];
    exact Matrix.IsEntrywiseNonneg.diagonal fun j ↦ inv_nonneg.mpr (abs_nonneg _)
  · have hnu : ¬IsUnit (fluidAbsCNeg cNeg).det := by
      rw [fluidAbsCNeg_def, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not,
        Finset.prod_eq_zero_iff]
      push Not at hc; obtain ⟨j, hj⟩ := hc; exact ⟨j, mem_univ j, by simp [hj]⟩
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnu]; exact Matrix.isEntrywiseNonneg_zero
end NegRate
end DiagonalRateMatrices

section NineBlocks
variable {R R' : Type*} (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R)
/-- $\mathcal{S}_+ \times \mathcal{S}_+$ block $M_{++}$. -/
def sfmBlockPP : Matrix Spos Spos R := Matrix.of fun i j ↦ M (.inl (.inl i)) (.inl (.inl j))

/-- $\mathcal{S}_+ \times \mathcal{S}_-$ block $M_{+-}$. -/
def sfmBlockPM : Matrix Spos Sneg R := Matrix.of fun i j ↦ M (.inl (.inl i)) (.inl (.inr j))

/-- $\mathcal{S}_+ \times \mathcal{S}_0$ block $M_{+0}$. -/
def sfmBlockP0 : Matrix Spos Szero R := Matrix.of fun i j ↦ M (.inl (.inl i)) (.inr j)

/-- $\mathcal{S}_- \times \mathcal{S}_+$ block $M_{-+}$. -/
def sfmBlockMP : Matrix Sneg Spos R := Matrix.of fun i j ↦ M (.inl (.inr i)) (.inl (.inl j))

/-- $\mathcal{S}_- \times \mathcal{S}_-$ block $M_{--}$. -/
def sfmBlockMM : Matrix Sneg Sneg R := Matrix.of fun i j ↦ M (.inl (.inr i)) (.inl (.inr j))

/-- $\mathcal{S}_- \times \mathcal{S}_0$ block $M_{-0}$. -/
def sfmBlockM0 : Matrix Sneg Szero R := Matrix.of fun i j ↦ M (.inl (.inr i)) (.inr j)

/-- $\mathcal{S}_0 \times \mathcal{S}_+$ block $M_{0+}$. -/
def sfmBlock0P : Matrix Szero Spos R := Matrix.of fun i j ↦ M (.inr i) (.inl (.inl j))

/-- $\mathcal{S}_0 \times \mathcal{S}_-$ block $M_{0-}$. -/
def sfmBlock0M : Matrix Szero Sneg R := Matrix.of fun i j ↦ M (.inr i) (.inl (.inr j))

/-- $\mathcal{S}_0 \times \mathcal{S}_0$ block $M_{00}$. -/
def sfmBlock00 : Matrix Szero Szero R := Matrix.of fun i j ↦ M (.inr i) (.inr j)

/-- Nonpositive-phase square block $M_{\le 0, \le 0}$ on $\mathcal{S}_- \oplus \mathcal{S}_0$. -/
def sfmBlockNonpos : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) R :=
  Matrix.fromBlocks (sfmBlockMM M) (sfmBlockM0 M) (sfmBlock0M M) (sfmBlock00 M)

/-- Column block $M_{\le 0, +}$ from $\mathcal{S}_- \oplus \mathcal{S}_0$ to $\mathcal{S}_+$. -/
def sfmBlockNonposToPos : Matrix (Sneg ⊕ Szero) Spos R
  := Matrix.fromRows (sfmBlockMP M) (sfmBlock0P M)

/-- Row block $M_{+, \le 0}$ from $\mathcal{S}_+$ to $\mathcal{S}_- \oplus \mathcal{S}_0$. -/
def sfmBlockPosToNonpos : Matrix Spos (Sneg ⊕ Szero) R
  := Matrix.fromCols (sfmBlockPM M) (sfmBlockP0 M)

/-- Active-phase square block $M_{\pm, \pm}$ on $\mathcal{S}_+ \oplus \mathcal{S}_-$. -/
def sfmBlockActive : Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) R :=
  Matrix.fromBlocks (sfmBlockPP M) (sfmBlockPM M) (sfmBlockMP M) (sfmBlockMM M)

/-- Active-to-zero block $M_{\pm, 0}$. -/
def sfmBlockActiveToZero : Matrix (Spos ⊕ Sneg) Szero R
  := Matrix.fromRows (sfmBlockP0 M) (sfmBlockM0 M)

/-- Zero-to-active block $M_{0, \pm}$. -/
def sfmBlockZeroToActive : Matrix Szero (Spos ⊕ Sneg) R
  := Matrix.fromCols (sfmBlock0P M) (sfmBlock0M M)

/-- Reassemble a matrix from its active/zero $2 \times 2$ block partition. -/
def sfmFromActiveBlocks (A : Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) R)
    (B : Matrix (Spos ⊕ Sneg) Szero R) (C : Matrix Szero (Spos ⊕ Sneg) R)
    (D : Matrix Szero Szero R) : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R :=
  Matrix.fromBlocks A B C D

/-- Reassemble a matrix on $(\mathcal{S}_+ \oplus \mathcal{S}_-) \oplus \mathcal{S}_0$ from its
nine individual blocks. -/
def sfmFromBlocks (Mpp : Matrix Spos Spos R) (Mpm : Matrix Spos Sneg R) (Mp0 : Matrix Spos Szero R)
    (Mmp : Matrix Sneg Spos R) (Mmm : Matrix Sneg Sneg R) (Mm0 : Matrix Sneg Szero R)
    (M0p : Matrix Szero Spos R) (M0m : Matrix Szero Sneg R) (M00 : Matrix Szero Szero R) :
    Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R :=
  sfmFromActiveBlocks (Matrix.fromBlocks Mpp Mpm Mmp Mmm) (Matrix.fromRows Mp0 Mm0)
    (Matrix.fromCols M0p M0m) M00

section BlockAPI
variable (f : R → R')
lemma sfmBlockPP_def : sfmBlockPP M = Matrix.of fun i j ↦ M (.inl (.inl i)) (.inl (.inl j)) := rfl

lemma sfmBlockPM_def : sfmBlockPM M = Matrix.of fun i j ↦ M (.inl (.inl i)) (.inl (.inr j)) := rfl

lemma sfmBlockP0_def : sfmBlockP0 M = Matrix.of fun i j ↦ M (.inl (.inl i)) (.inr j) := rfl

lemma sfmBlockMP_def : sfmBlockMP M = Matrix.of fun i j ↦ M (.inl (.inr i)) (.inl (.inl j)) := rfl

lemma sfmBlockMM_def : sfmBlockMM M = Matrix.of fun i j ↦ M (.inl (.inr i)) (.inl (.inr j)) := rfl

lemma sfmBlockM0_def : sfmBlockM0 M = Matrix.of fun i j ↦ M (.inl (.inr i)) (.inr j) := rfl

lemma sfmBlock0P_def : sfmBlock0P M = Matrix.of fun i j ↦ M (.inr i) (.inl (.inl j)) := rfl

lemma sfmBlock0M_def : sfmBlock0M M = Matrix.of fun i j ↦ M (.inr i) (.inl (.inr j)) := rfl

lemma sfmBlock00_def : sfmBlock00 M = Matrix.of fun i j ↦ M (.inr i) (.inr j) := rfl

lemma sfmBlockNonpos_def : sfmBlockNonpos M =
    Matrix.fromBlocks (sfmBlockMM M) (sfmBlockM0 M) (sfmBlock0M M) (sfmBlock00 M) := rfl

lemma sfmBlockNonposToPos_def :
    sfmBlockNonposToPos M = Matrix.fromRows (sfmBlockMP M) (sfmBlock0P M) := rfl

lemma sfmBlockPosToNonpos_def :
    sfmBlockPosToNonpos M = Matrix.fromCols (sfmBlockPM M) (sfmBlockP0 M) := rfl

lemma sfmBlockActive_def : sfmBlockActive M =
    Matrix.fromBlocks (sfmBlockPP M) (sfmBlockPM M) (sfmBlockMP M) (sfmBlockMM M) := rfl

lemma sfmBlockActiveToZero_def :
    sfmBlockActiveToZero M = Matrix.fromRows (sfmBlockP0 M) (sfmBlockM0 M) := rfl

lemma sfmBlockZeroToActive_def :
    sfmBlockZeroToActive M = Matrix.fromCols (sfmBlock0P M) (sfmBlock0M M) := rfl

lemma sfmFromActiveBlocks_def (A : Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) R)
    (B : Matrix (Spos ⊕ Sneg) Szero R) (C : Matrix Szero (Spos ⊕ Sneg) R) (D : Matrix Szero Szero
      R) :
    sfmFromActiveBlocks A B C D = Matrix.fromBlocks A B C D := rfl

@[simp, grind =] lemma sfmBlockPP_apply (i j : Spos) :
    sfmBlockPP M i j = M (.inl (.inl i)) (.inl (.inl j)) := rfl

@[simp, grind =] lemma sfmBlockPM_apply (i : Spos) (j : Sneg) :
    sfmBlockPM M i j = M (.inl (.inl i)) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlockP0_apply (i : Spos) (k : Szero) :
    sfmBlockP0 M i k = M (.inl (.inl i)) (.inr k) := rfl

@[simp, grind =] lemma sfmBlockMP_apply (i : Sneg) (j : Spos) :
    sfmBlockMP M i j = M (.inl (.inr i)) (.inl (.inl j)) := rfl

@[simp, grind =] lemma sfmBlockMM_apply (i j : Sneg) :
    sfmBlockMM M i j = M (.inl (.inr i)) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlockM0_apply (i : Sneg) (k : Szero) :
    sfmBlockM0 M i k = M (.inl (.inr i)) (.inr k) := rfl

@[simp, grind =] lemma sfmBlock0P_apply (k : Szero) (j : Spos) :
    sfmBlock0P M k j = M (.inr k) (.inl (.inl j)) := rfl

@[simp, grind =] lemma sfmBlock0M_apply (k : Szero) (j : Sneg) :
    sfmBlock0M M k j = M (.inr k) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlock00_apply (k l : Szero) : sfmBlock00 M k l
  = M (.inr k) (.inr l) := rfl

@[simp, grind =] lemma sfmBlockNonpos_apply_inl_inl (j₁ j₂ : Sneg) :
    sfmBlockNonpos M (.inl j₁) (.inl j₂) = M (.inl (.inr j₁)) (.inl (.inr j₂)) := rfl

@[simp, grind =] lemma sfmBlockNonpos_apply_inl_inr (j : Sneg) (k : Szero) :
    sfmBlockNonpos M (.inl j) (.inr k) = M (.inl (.inr j)) (.inr k) := rfl

@[simp, grind =] lemma sfmBlockNonpos_apply_inr_inl (k : Szero) (j : Sneg) :
    sfmBlockNonpos M (.inr k) (.inl j) = M (.inr k) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlockNonpos_apply_inr_inr (k l : Szero) :
    sfmBlockNonpos M (.inr k) (.inr l) = M (.inr k) (.inr l) := rfl

@[simp, grind =] lemma sfmBlockNonposToPos_apply_inl (j : Sneg) (i : Spos) :
    sfmBlockNonposToPos M (.inl j) i = M (.inl (.inr j)) (.inl (.inl i)) := rfl

@[simp, grind =] lemma sfmBlockNonposToPos_apply_inr (k : Szero) (i : Spos) :
    sfmBlockNonposToPos M (.inr k) i = M (.inr k) (.inl (.inl i)) := rfl

@[simp, grind =] lemma sfmBlockPosToNonpos_apply_inl (i : Spos) (j : Sneg) :
    sfmBlockPosToNonpos M i (.inl j) = M (.inl (.inl i)) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlockPosToNonpos_apply_inr (i : Spos) (k : Szero) :
    sfmBlockPosToNonpos M i (.inr k) = M (.inl (.inl i)) (.inr k) := rfl

@[simp, grind =] lemma sfmBlockActive_apply_inl_inl (i₁ i₂ : Spos) :
    sfmBlockActive M (.inl i₁) (.inl i₂) = M (.inl (.inl i₁)) (.inl (.inl i₂)) := rfl

@[simp, grind =] lemma sfmBlockActive_apply_inl_inr (i : Spos) (j : Sneg) :
    sfmBlockActive M (.inl i) (.inr j) = M (.inl (.inl i)) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlockActive_apply_inr_inl (j : Sneg) (i : Spos) :
    sfmBlockActive M (.inr j) (.inl i) = M (.inl (.inr j)) (.inl (.inl i)) := rfl

@[simp, grind =] lemma sfmBlockActive_apply_inr_inr (j₁ j₂ : Sneg) :
    sfmBlockActive M (.inr j₁) (.inr j₂) = M (.inl (.inr j₁)) (.inl (.inr j₂)) := rfl

@[simp, grind =] lemma sfmBlockActiveToZero_apply_inl (i : Spos) (k : Szero) :
    sfmBlockActiveToZero M (.inl i) k = M (.inl (.inl i)) (.inr k) := rfl

@[simp, grind =] lemma sfmBlockActiveToZero_apply_inr (j : Sneg) (k : Szero) :
    sfmBlockActiveToZero M (.inr j) k = M (.inl (.inr j)) (.inr k) := rfl

@[simp, grind =] lemma sfmBlockZeroToActive_apply_inl (k : Szero) (i : Spos) :
    sfmBlockZeroToActive M k (.inl i) = M (.inr k) (.inl (.inl i)) := rfl

@[simp, grind =] lemma sfmBlockZeroToActive_apply_inr (k : Szero) (j : Sneg) :
    sfmBlockZeroToActive M k (.inr j) = M (.inr k) (.inl (.inr j)) := rfl

@[simp, grind =] lemma sfmBlockPP_map : sfmBlockPP (M.map f) = (sfmBlockPP M).map f := rfl

@[simp, grind =] lemma sfmBlockPM_map : sfmBlockPM (M.map f) = (sfmBlockPM M).map f := rfl

@[simp, grind =] lemma sfmBlockP0_map : sfmBlockP0 (M.map f) = (sfmBlockP0 M).map f := rfl

@[simp, grind =] lemma sfmBlockMP_map : sfmBlockMP (M.map f) = (sfmBlockMP M).map f := rfl

@[simp, grind =] lemma sfmBlockMM_map : sfmBlockMM (M.map f) = (sfmBlockMM M).map f := rfl

@[simp, grind =] lemma sfmBlockM0_map : sfmBlockM0 (M.map f) = (sfmBlockM0 M).map f := rfl

@[simp, grind =] lemma sfmBlock0P_map : sfmBlock0P (M.map f) = (sfmBlock0P M).map f := rfl

@[simp, grind =] lemma sfmBlock0M_map : sfmBlock0M (M.map f) = (sfmBlock0M M).map f := rfl

@[simp, grind =] lemma sfmBlock00_map : sfmBlock00 (M.map f) = (sfmBlock00 M).map f := rfl

@[simp, grind =] lemma sfmBlockNonpos_map :
    sfmBlockNonpos (M.map f) = (sfmBlockNonpos M).map f := by ext (_ | _) (_ | _) <;> rfl

@[simp, grind =] lemma sfmBlockNonposToPos_map :
    sfmBlockNonposToPos (M.map f) = (sfmBlockNonposToPos M).map f := by ext (_ | _) _ <;> rfl

@[simp, grind =] lemma sfmBlockPosToNonpos_map :
    sfmBlockPosToNonpos (M.map f) = (sfmBlockPosToNonpos M).map f := by ext _ (_ | _) <;> rfl

@[simp, grind =] lemma sfmBlockActive_map :
    sfmBlockActive (M.map f) = (sfmBlockActive M).map f := by ext (_ | _) (_ | _) <;> rfl

@[simp, grind =] lemma sfmBlockActiveToZero_map :
    sfmBlockActiveToZero (M.map f) = (sfmBlockActiveToZero M).map f := by ext (_ | _) _ <;> rfl

@[simp, grind =] lemma sfmBlockZeroToActive_map :
    sfmBlockZeroToActive (M.map f) = (sfmBlockZeroToActive M).map f := by ext _ (_ | _) <;> rfl

@[simp, grind =] lemma sfmFromBlocks_sfmBlocks :
    sfmFromBlocks (sfmBlockPP M) (sfmBlockPM M) (sfmBlockP0 M) (sfmBlockMP M) (sfmBlockMM M)
      (sfmBlockM0 M) (sfmBlock0P M) (sfmBlock0M M) (sfmBlock00 M) = M := by
  ext ((_ | _) | _) ((_ | _) | _) <;> rfl

@[simp, grind =] lemma sfmFromActiveBlocks_blocks :
    sfmFromActiveBlocks (sfmBlockActive M) (sfmBlockActiveToZero M) (sfmBlockZeroToActive M)
      (sfmBlock00 M) = M := by ext ((_ | _) | _) ((_ | _) | _) <;> rfl

section FromBlocksExtract
variable (A : Matrix (Spos ⊕ Sneg) (Spos ⊕ Sneg) R) (B : Matrix (Spos ⊕ Sneg) Szero R)
  (C : Matrix Szero (Spos ⊕ Sneg) R) (D : Matrix Szero Szero R)
  (Mpp : Matrix Spos Spos R) (Mpm : Matrix Spos Sneg R) (Mp0 : Matrix Spos Szero R)
  (Mmp : Matrix Sneg Spos R) (Mmm : Matrix Sneg Sneg R) (Mm0 : Matrix Sneg Szero R)
  (M0p : Matrix Szero Spos R) (M0m : Matrix Szero Sneg R) (M00 : Matrix Szero Szero R)
lemma sfmFromBlocks_def : sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00 =
    sfmFromActiveBlocks (Matrix.fromBlocks Mpp Mpm Mmp Mmm) (Matrix.fromRows Mp0 Mm0)
      (Matrix.fromCols M0p M0m) M00 := rfl

@[simp, grind =] lemma sfmFromActiveBlocks_map :
    (sfmFromActiveBlocks A B C D).map f =
      sfmFromActiveBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by ext (_ | _) (_ | _) <;> rfl

@[simp, grind =] lemma sfmFromBlocks_map :
    (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00).map f =
      sfmFromBlocks (Mpp.map f) (Mpm.map f) (Mp0.map f) (Mmp.map f) (Mmm.map f) (Mm0.map f)
        (M0p.map f) (M0m.map f) (M00.map f) := by ext ((_ | _) | _) ((_ | _) | _) <;> rfl

@[simp, grind =] lemma sfmBlockActive_sfmFromActiveBlocks :
    sfmBlockActive (sfmFromActiveBlocks A B C D) = A := by ext (_ | _) (_ | _) <;> rfl

@[simp, grind =] lemma sfmBlockActiveToZero_sfmFromActiveBlocks :
    sfmBlockActiveToZero (sfmFromActiveBlocks A B C D) = B := by ext (_ | _) _ <;> rfl

@[simp, grind =] lemma sfmBlockZeroToActive_sfmFromActiveBlocks :
    sfmBlockZeroToActive (sfmFromActiveBlocks A B C D) = C := by ext _ (_ | _) <;> rfl

@[simp, grind =] lemma sfmBlock00_sfmFromActiveBlocks :
    sfmBlock00 (sfmFromActiveBlocks A B C D) = D := rfl

@[simp, grind =] lemma sfmBlockPP_sfmFromBlocks :
    sfmBlockPP (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = Mpp := rfl

@[simp, grind =] lemma sfmBlockPM_sfmFromBlocks :
    sfmBlockPM (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = Mpm := rfl

@[simp, grind =] lemma sfmBlockP0_sfmFromBlocks :
    sfmBlockP0 (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = Mp0 := rfl

@[simp, grind =] lemma sfmBlockMP_sfmFromBlocks :
    sfmBlockMP (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = Mmp := rfl

@[simp, grind =] lemma sfmBlockMM_sfmFromBlocks :
    sfmBlockMM (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = Mmm := rfl

@[simp, grind =] lemma sfmBlockM0_sfmFromBlocks :
    sfmBlockM0 (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = Mm0 := rfl

@[simp, grind =] lemma sfmBlock0P_sfmFromBlocks :
    sfmBlock0P (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = M0p := rfl

@[simp, grind =] lemma sfmBlock0M_sfmFromBlocks :
    sfmBlock0M (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = M0m := rfl

@[simp, grind =] lemma sfmBlock00_sfmFromBlocks :
    sfmBlock00 (sfmFromBlocks Mpp Mpm Mp0 Mmp Mmm Mm0 M0p M0m M00) = M00 := rfl
end FromBlocksExtract
end BlockAPI

section GeneratorBlocks
variable [Fintype Spos] [Fintype Sneg] [Fintype Szero]
  {T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
lemma sfmBlockPM_isEntrywiseNonneg (hT : T.IsMarkovGenerator) : (sfmBlockPM T).IsEntrywiseNonneg :=
  fun _ _ ↦ hT.offDiag (by simp)

lemma sfmBlockP0_isEntrywiseNonneg (hT : T.IsMarkovGenerator) : (sfmBlockP0 T).IsEntrywiseNonneg :=
  fun _ _ ↦ hT.offDiag (by simp)

lemma sfmBlockMP_isEntrywiseNonneg (hT : T.IsMarkovGenerator) : (sfmBlockMP T).IsEntrywiseNonneg :=
  fun _ _ ↦ hT.offDiag (by simp)

lemma sfmBlockM0_isEntrywiseNonneg (hT : T.IsMarkovGenerator) : (sfmBlockM0 T).IsEntrywiseNonneg :=
  fun _ _ ↦ hT.offDiag (by simp)

lemma sfmBlock0P_isEntrywiseNonneg (hT : T.IsMarkovGenerator) : (sfmBlock0P T).IsEntrywiseNonneg :=
  fun _ _ ↦ hT.offDiag (by simp)

lemma sfmBlock0M_isEntrywiseNonneg (hT : T.IsMarkovGenerator) : (sfmBlock0M T).IsEntrywiseNonneg :=
  fun _ _ ↦ hT.offDiag (by simp)

lemma sfmBlockPP_isMetzler (hT : T.IsMarkovGenerator) : (sfmBlockPP T).IsMetzler :=
  fun _ _ h ↦ hT.offDiag (by simp [h])

lemma sfmBlockMM_isMetzler (hT : T.IsMarkovGenerator) : (sfmBlockMM T).IsMetzler :=
  fun _ _ h ↦ hT.offDiag (by simp [h])

lemma sfmBlock00_isMetzler (hT : T.IsMarkovGenerator) : (sfmBlock00 T).IsMetzler :=
  fun _ _ h ↦ hT.offDiag (by simp [h])

lemma sfmBlockNonpos_isMetzler (hT : T.IsMarkovGenerator) : (sfmBlockNonpos T).IsMetzler := by
  rintro (_ | _) (_ | _) h <;> exact hT.offDiag (by simp_all)

lemma sfmBlockActive_isMetzler (hT : T.IsMarkovGenerator) : (sfmBlockActive T).IsMetzler := by
  rintro (_ | _) (_ | _) h <;> exact hT.offDiag (by simp_all)

lemma sfmBlockPP_diag_nonpos (hT : T.IsMarkovGenerator) (i : Spos) : sfmBlockPP T i i ≤ 0 :=
  hT.diag_nonpos (.inl (.inl i))

lemma sfmBlockMM_diag_nonpos (hT : T.IsMarkovGenerator) (j : Sneg) : sfmBlockMM T j j ≤ 0 :=
  hT.diag_nonpos (.inl (.inr j))

lemma sfmBlock00_diag_nonpos (hT : T.IsMarkovGenerator) (k : Szero) : sfmBlock00 T k k ≤ 0 :=
  hT.diag_nonpos (.inr k)

/-- Conservative row-sum identity on $\mathcal{S}_+$. -/
theorem sfmBlockPP_mulVec_one_add (hT : T.IsMarkovGenerator) :
    sfmBlockPP T *ᵥ 1 + sfmBlockPM T *ᵥ 1 + sfmBlockP0 T *ᵥ 1 = 0 := by
  ext i; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc] using
    hT.row_sum (.inl (.inl i))

/-- Conservative row-sum identity on $\mathcal{S}_-$. -/
theorem sfmBlockMP_mulVec_one_add (hT : T.IsMarkovGenerator) :
    sfmBlockMP T *ᵥ 1 + sfmBlockMM T *ᵥ 1 + sfmBlockM0 T *ᵥ 1 = 0 := by
  ext j; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc] using
    hT.row_sum (.inl (.inr j))

/-- Conservative row-sum identity on $\mathcal{S}_0$. -/
theorem sfmBlock0P_mulVec_one_add (hT : T.IsMarkovGenerator) :
    sfmBlock0P T *ᵥ 1 + sfmBlock0M T *ᵥ 1 + sfmBlock00 T *ᵥ 1 = 0 := by
  ext k; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    add_assoc] using hT.row_sum (.inr k)
end GeneratorBlocks
end NineBlocks

section SignReversalDuality
/-- Sign-reversal involution swapping positive and negative phases while fixing $\mathcal{S}_0$. -/
def sfmDualEquiv (Spos Sneg Szero : Type*) : (Sneg ⊕ Spos) ⊕ Szero ≃ (Spos ⊕ Sneg) ⊕ Szero where
  toFun := Sum.elim (Sum.elim (fun j ↦ .inl (.inr j)) (fun i ↦ .inl (.inl i))) Sum.inr
  invFun := Sum.elim (Sum.elim (fun i ↦ .inl (.inr i)) (fun j ↦ .inl (.inl j))) Sum.inr
  left_inv x := by rcases x with (_ | _) | _ <;> rfl
  right_inv x := by rcases x with (_ | _) | _ <;> rfl

lemma sfmDualEquiv_def (Spos Sneg Szero : Type*) : ⇑(sfmDualEquiv Spos Sneg Szero) =
    Sum.elim (Sum.elim (fun j ↦ .inl (.inr j)) (fun i ↦ .inl (.inl i))) Sum.inr := rfl

@[simp, grind =] lemma sfmDualEquiv_pos (Spos Sneg Szero : Type*) (j : Sneg) :
    sfmDualEquiv Spos Sneg Szero (.inl (.inl j)) = .inl (.inr j) := rfl

@[simp, grind =] lemma sfmDualEquiv_neg (Spos Sneg Szero : Type*) (i : Spos) :
    sfmDualEquiv Spos Sneg Szero (.inl (.inr i)) = .inl (.inl i) := rfl

@[simp, grind =] lemma sfmDualEquiv_zero (Spos Sneg Szero : Type*) (k : Szero) :
    sfmDualEquiv Spos Sneg Szero (.inr k) = .inr k := rfl

@[simp, grind =] lemma sfmDualEquiv_symm_pos (Spos Sneg Szero : Type*) (i : Spos) :
    (sfmDualEquiv Spos Sneg Szero).symm (.inl (.inl i)) = .inl (.inr i) := rfl

@[simp, grind =] lemma sfmDualEquiv_symm_neg (Spos Sneg Szero : Type*) (j : Sneg) :
    (sfmDualEquiv Spos Sneg Szero).symm (.inl (.inr j)) = .inl (.inl j) := rfl

@[simp, grind =] lemma sfmDualEquiv_symm_zero (Spos Sneg Szero : Type*) (k : Szero) :
    (sfmDualEquiv Spos Sneg Szero).symm (.inr k) = .inr k := rfl

/-- Sign-reversed matrix $M^\sharp$ conjugated by `sfmDualEquiv`. -/
def sfmDualGen {Spos Sneg Szero R : Type*}
    (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    Matrix ((Sneg ⊕ Spos) ⊕ Szero) ((Sneg ⊕ Spos) ⊕ Szero) R :=
  M.submatrix (sfmDualEquiv Spos Sneg Szero) (sfmDualEquiv Spos Sneg Szero)

lemma sfmDualGen_def {Spos Sneg Szero R : Type*}
    (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) : sfmDualGen M =
      M.submatrix (sfmDualEquiv Spos Sneg Szero) (sfmDualEquiv Spos Sneg Szero) := rfl

@[simp, grind =] lemma sfmDualGen_apply {Spos Sneg Szero R : Type*}
    (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) (x y : (Sneg ⊕ Spos) ⊕ Szero) :
    sfmDualGen M x y = M (sfmDualEquiv Spos Sneg Szero x) (sfmDualEquiv Spos Sneg Szero y) := rfl

@[simp, grind =] lemma sfmDualGen_sfmDualGen {Spos Sneg Szero R : Type*}
    (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmDualGen (sfmDualGen M) = M := by
  ext ((_ | _) | _) ((_ | _) | _) <;> rfl

@[simp, grind =] lemma sfmDualGen_map {Spos Sneg Szero R R' : Type*}
    (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) (f : R → R') :
    sfmDualGen (M.map f) = (sfmDualGen M).map f := rfl

section DualBlocks
variable {R : Type*} (M : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R)
@[simp, grind =] lemma sfmBlockPP_sfmDualGen : sfmBlockPP (sfmDualGen M) = sfmBlockMM M := rfl

@[simp, grind =] lemma sfmBlockPM_sfmDualGen : sfmBlockPM (sfmDualGen M) = sfmBlockMP M := rfl

@[simp, grind =] lemma sfmBlockP0_sfmDualGen : sfmBlockP0 (sfmDualGen M) = sfmBlockM0 M := rfl

@[simp, grind =] lemma sfmBlockMP_sfmDualGen : sfmBlockMP (sfmDualGen M) = sfmBlockPM M := rfl

@[simp, grind =] lemma sfmBlockMM_sfmDualGen : sfmBlockMM (sfmDualGen M) = sfmBlockPP M := rfl

@[simp, grind =] lemma sfmBlockM0_sfmDualGen : sfmBlockM0 (sfmDualGen M) = sfmBlockP0 M := rfl

@[simp, grind =] lemma sfmBlock0P_sfmDualGen : sfmBlock0P (sfmDualGen M) = sfmBlock0M M := rfl

@[simp, grind =] lemma sfmBlock0M_sfmDualGen : sfmBlock0M (sfmDualGen M) = sfmBlock0P M := rfl

@[simp, grind =] lemma sfmBlock00_sfmDualGen : sfmBlock00 (sfmDualGen M) = sfmBlock00 M := rfl
end DualBlocks

/-- Sign-reversal conjugation preserves Markov generators. -/
theorem isMarkovGenerator_sfmDualGen_iff [Fintype Spos] [Fintype Sneg] [Fintype Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) :
    (sfmDualGen T).IsMarkovGenerator ↔ T.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff,
    Matrix.isMetzler_iff]
  refine ⟨fun ⟨hoff, hrow⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩, fun ⟨hoff, hrow⟩ ↦
    ⟨fun x y hxy ↦ hoff _ _ ((sfmDualEquiv Spos Sneg Szero).injective.ne hxy), fun x ↦ ?_⟩⟩
  · simpa [sfmDualGen_apply] using hoff ((sfmDualEquiv Spos Sneg Szero).symm x)
      ((sfmDualEquiv Spos Sneg Szero).symm y) ((sfmDualEquiv Spos Sneg Szero).symm.injective.ne hxy)
  · have h := hrow ((sfmDualEquiv Spos Sneg Szero).symm x)
    simp only [sfmDualGen_apply, Equiv.apply_symm_apply] at h
    rwa [(sfmDualEquiv Spos Sneg Szero).sum_comp (T x)] at h
  · simpa only [sfmDualGen_apply, (sfmDualEquiv Spos Sneg Szero).sum_comp
      (T (sfmDualEquiv Spos Sneg Szero x))] using hrow (sfmDualEquiv Spos Sneg Szero x)

/-- Sign-reversed positive fluid rate $c_+^\sharp(j) = |c_-(j)|$ on $\mathcal{S}_-$. -/
def sfmDualCPos (cNeg : Sneg → ℝ) : Sneg → ℝ := fun j ↦ |cNeg j|

/-- Sign-reversed negative fluid rate $c_-^\sharp(i) = -c_+(i)$ on $\mathcal{S}_+$. -/
def sfmDualCNeg (cPos : Spos → ℝ) : Spos → ℝ := fun i ↦ -cPos i

lemma sfmDualCPos_def (cNeg : Sneg → ℝ) : sfmDualCPos cNeg = fun j ↦ |cNeg j| := rfl

lemma sfmDualCNeg_def (cPos : Spos → ℝ) : sfmDualCNeg cPos = fun i ↦ -cPos i := rfl

@[simp, grind =] lemma sfmDualCPos_apply (cNeg : Sneg → ℝ) (j : Sneg) :
    sfmDualCPos cNeg j = |cNeg j| := rfl

@[simp, grind =] lemma sfmDualCNeg_apply (cPos : Spos → ℝ) (i : Spos) :
    sfmDualCNeg cPos i = -cPos i := rfl

lemma fluidCPos_sfmDualCPos [DecidableEq Sneg] (cNeg : Sneg → ℝ) :
    fluidCPos (sfmDualCPos cNeg) = fluidAbsCNeg cNeg := rfl

lemma fluidAbsCNeg_sfmDualCNeg [DecidableEq Spos] {cPos : Spos → ℝ} (hc : ∀ i, 0 ≤ cPos i) :
    fluidAbsCNeg (sfmDualCNeg cPos) = fluidCPos cPos := by
  ext i₁ i₂; by_cases hi : i₁ = i₂ <;> simp [hi, abs_of_nonneg (hc _)]

lemma IsFluidRateSplit.dual {cPos : Spos → ℝ} {cNeg : Sneg → ℝ} (h : IsFluidRateSplit cPos cNeg) :
    IsFluidRateSplit (sfmDualCPos cNeg) (sfmDualCNeg cPos) :=
  isFluidRateSplit_iff.mpr ⟨fun j ↦ abs_pos.mpr (h.neg j).ne, fun i ↦ neg_lt_zero.mpr (h.pos i)⟩

lemma sfmRateVec_dual {cPos : Spos → ℝ} {cNeg : Sneg → ℝ} (h : IsFluidRateSplit cPos cNeg)
    (x : (Sneg ⊕ Spos) ⊕ Szero) : sfmRateVec (sfmDualCPos cNeg) (sfmDualCNeg cPos) x =
      -sfmRateVec cPos cNeg (sfmDualEquiv Spos Sneg Szero x) := by
  rcases x with (j | i) | k <;> simp [abs_of_neg (h.neg _)]
end SignReversalDuality
end PartitionedBlocksAndRates


end ProbabilityTheory
