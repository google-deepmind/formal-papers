/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConservationLaw.YoungMeasureCompactness
public import PaperLib.Analysis.PDE.ScalarConservationCauchy

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Entropy Defect Measures and Vitali Vanishing Scaling

Constructs localized nonnegative entropy defect measures on space-time boxes for bounded
measurable functions satisfying a boundary Kružkov entropy inequality against an initial Young
measure trace, and establishes the Vitali covering scaling lemma for sequences of finite measures
on $(0, \infty) \times \mathbb{R}$, proved under standard Lean axioms.

## Main results

* `PaperLib.ScalarConservation.exists_entropyDefectMeasure_on_box`: Riesz–Markov representation of
  the space-time boundary Kružkov entropy defect functional on $(-1, 1) \times (-R_0, R_0)$ as a
  finite nonnegative measure vanishing on $\{t < 0\}$ and $\{0\} \times [-R_0, R_0]$.
* `PaperLib.ScalarConservation.exists_seq_scaling_tendsto_measure_div_zero`: existence of a
  strictly decreasing sequence $r_j \downarrow 0$ along which
  $\mu_n((0, r_j(T+1)) \times B(x_0, r_j(R+1))) / r_j \to 0$ for Lebesgue-almost every
  $x_0 \in (-R_0, R_0)$ and all $n, T, R \in \mathbb{N}$.

## References

* G.-Q. Chen and M. Rascle, "Initial layers and uniqueness of weak entropy solutions to hyperbolic
  conservation laws", *Arch. Ration. Mech. Anal.* **153** (2000).
* E. Yu. Panov, "Existence of strong traces for generalized solutions of multidimensional scalar
  conservation laws", *J. Hyperbolic Differ. Equ.* **2** (2005).
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Chapter 6.
-/

public section

noncomputable section

open ScalarConservation

namespace PaperLib.ScalarConservation

open Set Filter Topology MeasureTheory TauCeti.PDE
open scoped ContDiff ENNReal

section EntropyDefectHelpers

private abbrev posHalf : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ

private abbrev youngAbs (ν : ℝ → Measure ℝ) (k x : ℝ) : ℝ := youngPairing (ν x) (fun y ↦ |y - k|)

private abbrev entropyTerm (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (k : ℝ) (Φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
    kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2

private def entropyDefectFun (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) (k : ℝ)
    (Φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ p in posHalf, entropyTerm f u k Φ p) + ∫ x : ℝ, youngAbs ν k x * Φ (0, x)

private lemma prod_bump_isSpacetimeTest {ct cx : ℝ} (bt : ContDiffBump ct) (bx : ContDiffBump cx) :
    IsSpacetimeTest (fun p : ℝ × ℝ ↦ bt p.1 * bx p.2) :=
  isSpacetimeTest_iff.mpr ⟨(bt.contDiff.comp contDiff_fst).mul (bx.contDiff.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact (bt.hasCompactSupport.isCompact.prod
      bx.hasCompactSupport.isCompact) fun _ hp ↦ ⟨subset_tsupport _ (mul_ne_zero_iff.mp hp).1,
      subset_tsupport _ (mul_ne_zero_iff.mp hp).2⟩⟩

private lemma hasDerivAt_fst_slice {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ Φ (s, p.2)) (fderiv ℝ Φ p (1, 0)) p.1 :=
  ((hΦ.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

private lemma hasDerivAt_snd_slice {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ Φ (p.1, y)) (fderiv ℝ Φ p (0, 1)) p.2 :=
  ((hΦ.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma eventuallyZero_notMem_tsupport {E : Type*} [TopologicalSpace E] {Φ : E → ℝ}
    {p : E} (hp : p ∉ tsupport Φ) : Φ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
  Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp)
    fun _ hq ↦ image_eq_zero_of_notMem_tsupport hq

private lemma exists_kruzkovFlux_bound {f : ℝ → ℝ} (hf : Continuous f) (B k : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, |v| ≤ B → |kruzkovFlux f k v| ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M₀ 0 + |f k|, by positivity, fun v hv ↦ ?_⟩
  have hfv : |f v| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ v (abs_le.mp hv)
  rw [kruzkovFlux_apply]; split_ifs <;>
    linarith [abs_sub (f v) (f k), abs_sub (f k) (f v), le_max_left M₀ 0]

private lemma measurable_kruzkovFlux {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) :
    Measurable (kruzkovFlux f k) := by
  rw [show kruzkovFlux f k = fun v ↦ if k ≤ v then f v - f k else f k - f v from
    funext (kruzkovFlux_apply f k)]
  exact Measurable.ite measurableSet_Ici (hf.measurable.sub measurable_const)
    (measurable_const.sub hf.measurable)

private lemma integrableOn_entropy_term {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u)) (hu_bdd : ∀ t x, |u t x| ≤ B)
    (k : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ) :
    IntegrableOn (entropyTerm f u k Φ) posHalf volume := by
  have hfd : ∀ v : ℝ × ℝ,
      Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ Φ p v) (volume.restrict posHalf) :=
    fun v ↦ (((hΦ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      hΦ.hasCompactSupport.isCompact fun p hp ↦ by
        by_contra hn; exact hp (by simp [(eventuallyZero_notMem_tsupport hn).fderiv_eq]))).restrict
  obtain ⟨M, _, hM⟩ := exists_kruzkovFlux_bound hf B k
  rw [IntegrableOn, show entropyTerm f u k Φ = fun p ↦ |u p.1 p.2 - k| * fderiv ℝ Φ p (1, 0) +
      kruzkovFlux f k (u p.1 p.2) * fderiv ℝ Φ p (0, 1) from funext fun p ↦ by
      dsimp only [entropyTerm]
      rw [(hasDerivAt_fst_slice hΦ.contDiff p).deriv, (hasDerivAt_snd_slice hΦ.contDiff p).deriv]]
  exact ((hfd (1, 0)).bdd_mul (c := B + |k|) (continuous_abs.measurable.comp
    (hu_meas.sub measurable_const)).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      change ‖|u p.1 p.2 - k|‖ ≤ B + |k|; rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (u p.1 p.2) k, hu_bdd p.1 p.2])).add ((hfd (0, 1)).bdd_mul (c := M)
    ((measurable_kruzkovFlux hf k).comp hu_meas).aestronglyMeasurable (Eventually.of_forall
      fun p ↦ by rw [Real.norm_eq_abs]; exact hM _ (hu_bdd p.1 p.2)))

private lemma integrable_young_slice {B : ℝ} {ν : ℝ → Measure ℝ}
    (hν : IsBoundedYoungMeasure volume ν B) (k : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ) :
    Integrable (fun x ↦ youngAbs ν k x * Φ (0, x)) volume := by
  refine ((hΦ.contDiff.continuous.comp (continuous_const.prodMk
    continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (hΦ.hasCompactSupport.isCompact.image continuous_snd)
      fun _ hx ↦ ⟨(0, _), subset_tsupport Φ hx, rfl⟩)).bdd_mul (c := B + |k|)
    (hν.isYoungMeasure.stronglyMeasurable_youngPairing (continuous_abs.comp
      (continuous_id.sub continuous_const)).stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards [hν.ae_abs_youngPairing_le (p := fun y ↦ |y - k|) (M := B + |k|) fun y hy ↦ by
    rw [abs_abs]; linarith [abs_sub y k, abs_le.mpr hy]] with _ hx; rwa [Real.norm_eq_abs]

private lemma entropyDefectFun_add {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u)) (hu_bdd : ∀ t x, |u t x| ≤ B)
    {ν : ℝ → Measure ℝ} (hν : IsBoundedYoungMeasure volume ν B) (k : ℝ)
    {Φ Ψ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ) (hΨ : IsSpacetimeTest Ψ) :
    entropyDefectFun f u ν k (fun p ↦ Φ p + Ψ p) =
      entropyDefectFun f u ν k Φ + entropyDefectFun f u ν k Ψ := by
  unfold entropyDefectFun; have hbulk : entropyTerm f u k (fun p ↦ Φ p + Ψ p) =
      fun p ↦ entropyTerm f u k Φ p + entropyTerm f u k Ψ p := by
    ext p; dsimp only [entropyTerm]
    have h1 := deriv_add (hasDerivAt_fst_slice hΦ.contDiff p).differentiableAt
      (hasDerivAt_fst_slice hΨ.contDiff p).differentiableAt
    have h2 := deriv_add (hasDerivAt_snd_slice hΦ.contDiff p).differentiableAt
      (hasDerivAt_snd_slice hΨ.contDiff p).differentiableAt
    change _ * deriv ((fun s ↦ Φ (s, p.2)) + (fun s ↦ Ψ (s, p.2))) p.1 +
      _ * deriv ((fun y ↦ Φ (p.1, y)) + (fun y ↦ Ψ (p.1, y))) p.2 = _; rw [h1, h2]; ring
  rw [hbulk, integral_add (integrableOn_entropy_term hf hu_meas hu_bdd k hΦ)
    (integrableOn_entropy_term hf hu_meas hu_bdd k hΨ), show (fun x ↦ youngAbs ν k x *
      (Φ (0, x) + Ψ (0, x))) = fun x ↦ youngAbs ν k x * Φ (0, x) + youngAbs ν k x * Ψ (0, x)
      from funext fun _ ↦ by ring,
    integral_add (integrable_young_slice hν k hΦ) (integrable_young_slice hν k hΨ)]; ring

private lemma entropyDefectFun_smul (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) (k c : ℝ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ) :
    entropyDefectFun f u ν k (fun p ↦ c * Φ p) = c * entropyDefectFun f u ν k Φ := by
  unfold entropyDefectFun
  rw [show entropyTerm f u k (fun p ↦ c * Φ p) = fun p ↦ c * entropyTerm f u k Φ p from
      funext fun p ↦ by dsimp only [entropyTerm]; rw [deriv_const_mul _
        (hasDerivAt_fst_slice hΦ.contDiff p).differentiableAt, deriv_const_mul _
        (hasDerivAt_snd_slice hΦ.contDiff p).differentiableAt]; ring, integral_const_mul,
    show (fun x : ℝ ↦ youngAbs ν k x * (c * Φ (0, x))) = fun x ↦ c * (youngAbs ν k x * Φ (0, x))
      from funext fun _ ↦ by ring, integral_const_mul]; ring

private lemma entropyDefectFun_eq_zero_of_tsupport_Iio {f : ℝ → ℝ} (u : ℝ → ℝ → ℝ)
    (ν : ℝ → Measure ℝ) (k : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ)
    (hsub : tsupport Φ ⊆ Iio (0 : ℝ) ×ˢ univ) : entropyDefectFun f u ν k Φ = 0 := by
  unfold entropyDefectFun; have h1 : ∀ p ∈ posHalf, entropyTerm f u k Φ p = 0 := fun p hp ↦ by
    have hf0 : fderiv ℝ Φ p = 0 := by
      rw [(eventuallyZero_notMem_tsupport fun hm ↦ not_lt_of_gt hp.1 (hsub hm).1).fderiv_eq]; simp
    dsimp only [entropyTerm]
    rw [(hasDerivAt_fst_slice hΦ.contDiff p).deriv, (hasDerivAt_snd_slice hΦ.contDiff p).deriv,
      hf0]; simp
  have h2 : ∀ x : ℝ, youngAbs ν k x * Φ (0, x) = 0 := fun x ↦ by
    rw [eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge le_rfl (hsub hm).1, mul_zero]
  rw [setIntegral_eq_zero_of_forall_eq_zero h1, integral_eq_zero_of_ae (Eventually.of_forall h2),
    zero_add]

end EntropyDefectHelpers

section RieszDefectMeasure

private def defectBox (R₀ : ℝ) : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-R₀ - 3) (R₀ + 3)

private def boxBt : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩

private def boxBx (R₀ : ℝ) (hR₀ : 1 ≤ R₀) : ContDiffBump (0 : ℝ) :=
  ⟨R₀ + 1, R₀ + 2, by linarith, by linarith⟩

private def boxCutoff (R₀ : ℝ) (hR₀ : 1 ≤ R₀) : ℝ × ℝ → ℝ := fun p ↦ boxBt p.1 * boxBx R₀ hR₀ p.2

private lemma boxCutoff_nonneg_test (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    IsNonnegSpacetimeTest (boxCutoff R₀ hR₀) :=
  isNonnegSpacetimeTest_iff.mpr ⟨prod_bump_isSpacetimeTest boxBt (boxBx R₀ hR₀),
    fun _ ↦ mul_nonneg boxBt.nonneg (boxBx R₀ hR₀).nonneg⟩

private lemma boxCutoff_eq_one_on {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-R₀ - 1) (R₀ + 1)) : boxCutoff R₀ hR₀ p = 1 := by
  have h1 : p.1 ∈ Metric.closedBall (0 : ℝ) boxBt.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]; exact hp.1
  have h2 : p.2 ∈ Metric.closedBall (0 : ℝ) (boxBx R₀ hR₀).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp [boxBx]; linarith [hp.2.1], by dsimp [boxBx]; linarith [hp.2.2]⟩
  rw [boxCutoff, boxBt.one_of_mem_closedBall h1, (boxBx R₀ hR₀).one_of_mem_closedBall h2, mul_one]

private lemma tsupport_boxCutoff_subset (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    tsupport (boxCutoff R₀ hR₀) ⊆ defectBox R₀ := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_Icc.prod isClosed_Icc)
  have h1 := subset_tsupport _ (mul_ne_zero_iff.mp hp).1
  have h2 := subset_tsupport _ (mul_ne_zero_iff.mp hp).2
  rw [boxBt.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h1
  rw [(boxBx R₀ hR₀).tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_le] at h2; dsimp only [boxBt, boxBx] at h1 h2
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

private lemma boxCutoff_mul_isSpacetimeTest {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) : IsSpacetimeTest (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) :=
  let hχ := (boxCutoff_nonneg_test R₀ hR₀).isSpacetimeTest
  isSpacetimeTest_iff.mpr ⟨hχ.contDiff.mul hΦ, HasCompactSupport.of_support_subset_isCompact
    hχ.hasCompactSupport.isCompact fun _ hp ↦ subset_tsupport _ (mul_ne_zero_iff.mp hp).1⟩

private def smoothRestrictionSubalg (K : Set (ℝ × ℝ)) :
    Subalgebra ℝ C(K, ℝ) where
  carrier := {g : C(K, ℝ) | ∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ p : K, g p = Φ p.val}
  mul_mem' := fun {_ _} ⟨_, h₁, e₁⟩ ⟨_, h₂, e₂⟩ ↦ ⟨_, h₁.mul h₂, fun p ↦ by simp [e₁ p, e₂ p]⟩
  one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := fun {_ _} ⟨_, h₁, e₁⟩ ⟨_, h₂, e₂⟩ ↦ ⟨_, h₁.add h₂, fun p ↦ by simp [e₁ p, e₂ p]⟩
  zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩

private lemma boxCutoff_nonneg_of_nonnegOn {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {ν : ℝ → Measure ℝ}
    (hbdry : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest Φ → 0 ≤ entropyDefectFun f u ν k Φ)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (k : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ_nn : ∀ p ∈ defectBox R₀, 0 ≤ Φ p) :
    0 ≤ entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) := by
  refine hbdry k _ (isNonnegSpacetimeTest_iff.mpr
    ⟨boxCutoff_mul_isSpacetimeTest hR₀ hΦ, fun p ↦ ?_⟩)
  by_cases hp : p ∈ defectBox R₀
  · exact mul_nonneg ((boxCutoff_nonneg_test R₀ hR₀).nonneg p) (hΦ_nn p hp)
  · rw [eq_zero_of_notMem_tsupport fun hm ↦ hp (tsupport_boxCutoff_subset R₀ hR₀ hm), zero_mul]

private lemma exists_defect_dual {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ}
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u)) (hu_bdd : ∀ t x, |u t x| ≤ B)
    {ν : ℝ → Measure ℝ} (hν : IsBoundedYoungMeasure volume ν B)
    (hbdry : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest Φ → 0 ≤ entropyDefectFun f u ν k Φ)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (k : ℝ) [CompactSpace (defectBox R₀)] :
    ∃ L : StrongDual ℝ C(defectBox R₀, ℝ), (∀ g : C(defectBox R₀, ℝ), 0 ≤ g → 0 ≤ L g) ∧
      ∀ Φ : ℝ × ℝ → ℝ, (hΦ : ContDiff ℝ ∞ Φ) →
        L ⟨fun p : defectBox R₀ ↦ Φ p.val, (ContDiff.continuous hΦ).comp continuous_subtypeVal⟩ =
          entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) := by
  let K := defectBox R₀; let A := smoothRestrictionSubalg K
  let L₀_fn : A.toSubmodule → ℝ := fun g ↦
    entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * (Classical.choose g.property) p)
  have hL₀_eq : ∀ (g : A.toSubmodule) {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ →
      (∀ p : K, (g : C(K, ℝ)) p = Φ p.val) →
      L₀_fn g = entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) :=
    fun g Φ _ heq ↦ congrArg (entropyDefectFun f u ν k) (funext fun p ↦ by
      by_cases hp : p ∈ K
      · rw [← (Classical.choose_spec g.property).2 ⟨p, hp⟩, heq ⟨p, hp⟩]
      · rw [eq_zero_of_notMem_tsupport fun hm ↦ hp (tsupport_boxCutoff_subset R₀ hR₀ hm),
          zero_mul, zero_mul])
  let L₀_lin : A.toSubmodule →ₗ[ℝ] ℝ :=
    { toFun := L₀_fn
      map_add' := fun g₁ g₂ ↦ by
        obtain ⟨Φ₁, h₁, e₁⟩ := g₁.property; obtain ⟨Φ₂, h₂, e₂⟩ := g₂.property
        rw [hL₀_eq (g₁ + g₂) (h₁.add h₂) (fun p ↦ by simp [e₁ p, e₂ p]), hL₀_eq g₁ h₁ e₁,
          hL₀_eq g₂ h₂ e₂]; simp_rw [mul_add]
        exact entropyDefectFun_add hf_cont hu_meas hu_bdd hν k
          (boxCutoff_mul_isSpacetimeTest hR₀ h₁) (boxCutoff_mul_isSpacetimeTest hR₀ h₂)
      map_smul' := fun c g ↦ by
        obtain ⟨Φ, hΦ, heq⟩ := g.property
        rw [RingHom.id_apply, hL₀_eq (c • g) ((contDiff_const (c := c)).mul hΦ)
          (fun p ↦ by simp [heq p]), hL₀_eq g hΦ heq, smul_eq_mul]
        simp_rw [mul_left_comm (boxCutoff R₀ hR₀ _) c]
        exact entropyDefectFun_smul f u ν k c (boxCutoff_mul_isSpacetimeTest hR₀ hΦ) }
  let L₀ := L₀_lin.mkContinuous (entropyDefectFun f u ν k (boxCutoff R₀ hR₀)) fun g ↦ by
    obtain ⟨Φ, hΦ, heq⟩ := g.property; change |L₀_fn g| ≤ _; rw [hL₀_eq g hΦ heq]
    let M : ℝ := ‖(g : C(K, ℝ))‖; have hχ := (boxCutoff_nonneg_test R₀ hR₀).isSpacetimeTest
    have hΨ := boxCutoff_mul_isSpacetimeTest hR₀ hΦ; have hb : ∀ p ∈ K, |Φ p| ≤ M := fun p hp ↦
      heq ⟨p, hp⟩ ▸ Real.norm_eq_abs _ ▸ (g : C(K, ℝ)).norm_coe_le_norm ⟨p, hp⟩
    have hlin : ∀ c : ℝ, entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * (M + c * Φ p)) =
        M * entropyDefectFun f u ν k (boxCutoff R₀ hR₀) +
        c * entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) := fun c ↦ by
      rw [show (fun p ↦ boxCutoff R₀ hR₀ p * (M + c * Φ p)) = fun p ↦ M * boxCutoff R₀ hR₀ p +
          c * (boxCutoff R₀ hR₀ p * Φ p) by ext; ring, entropyDefectFun_add hf_cont hu_meas hu_bdd
          hν k (hχ.const_mul M) (hΨ.const_mul c), entropyDefectFun_smul f u ν k M hχ,
        entropyDefectFun_smul f u ν k c hΨ]
    have h1 := boxCutoff_nonneg_of_nonnegOn hbdry hR₀ k
      ((contDiff_const (c := M)).add ((contDiff_const (c := (-1 : ℝ))).mul hΦ)) fun p hp ↦ by
      linarith [(le_abs_self _).trans (hb p hp)]
    have h2 := boxCutoff_nonneg_of_nonnegOn hbdry hR₀ k
      ((contDiff_const (c := M)).add ((contDiff_const (c := (1 : ℝ))).mul hΦ)) fun p hp ↦ by
      linarith [neg_abs_le (Φ p), hb p hp]
    rw [hlin (-1)] at h1; rw [hlin 1] at h2
    change _ ≤ _ * M; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcl : closure (A : Set C(K, ℝ)) = univ := eq_univ_iff_forall.mpr fun g ↦ by
    rw [← Subalgebra.topologicalClosure_coe]
    refine ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _
      (fun x y hxy ↦ ?_) g
    have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    by_cases h1 : x.val.1 = y.val.1
    · exact ⟨_, ⟨⟨fun p : K ↦ p.val.2, continuous_snd.comp continuous_subtypeVal⟩,
        ⟨Prod.snd, contDiff_snd, fun _ ↦ rfl⟩, rfl⟩, fun h ↦ hne (Prod.ext h1 h)⟩
    · exact ⟨_, ⟨⟨fun p : K ↦ p.val.1, continuous_fst.comp continuous_subtypeVal⟩,
        ⟨Prod.fst, contDiff_fst, fun _ ↦ rfl⟩, rfl⟩, h1⟩
  let L : StrongDual ℝ C(K, ℝ) := L₀.extend A.toSubmodule.subtypeL
  have hL_smooth : ∀ Φ : ℝ × ℝ → ℝ, (hΦ : ContDiff ℝ ∞ Φ) →
      L ⟨fun p : K ↦ Φ p.val, (ContDiff.continuous hΦ).comp continuous_subtypeVal⟩ =
        entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) := fun Φ hΦ ↦ by
    let gK : C(K, ℝ) := ⟨fun p : K ↦ Φ p.val, (ContDiff.continuous hΦ).comp continuous_subtypeVal⟩
    change L (A.toSubmodule.subtypeL ⟨gK, ⟨Φ, hΦ, fun _ ↦ rfl⟩⟩) = _
    rw [ContinuousLinearMap.extend_eq L₀ (Dense.denseRange_subtypeVal
        (dense_iff_closure_eq.mpr hcl))
      ⟨rfl⟩ ⟨gK, ⟨Φ, hΦ, fun _ ↦ rfl⟩⟩]; exact hL₀_eq ⟨gK, _⟩ hΦ (fun _ ↦ rfl)
  refine ⟨L, fun g hg ↦ ?_, hL_smooth⟩; by_contra hneg; let ε : ℝ := (-L g) / (2 * (‖L‖ + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr (not_le.mp hneg)) (by positivity)
  obtain ⟨h, hhA, hdist⟩ := Metric.mem_closure_iff.mp (hcl ▸ mem_univ g) ε hε
  rw [dist_comm, dist_eq_norm] at hdist; obtain ⟨Φ, hΦ, heq⟩ := A.add_mem hhA (A.algebraMap_mem ε)
  have hLhpos : 0 ≤ L (h + ContinuousMap.const K ε) := by
    rw [show h + ContinuousMap.const K ε = ⟨fun p : K ↦ Φ p.val,
        hΦ.continuous.comp continuous_subtypeVal⟩ from ContinuousMap.ext heq, hL_smooth Φ hΦ]
    refine boxCutoff_nonneg_of_nonnegOn hbdry hR₀ k hΦ fun p hp ↦ ?_
    have h1 := (abs_le.mp (((Real.norm_eq_abs _ ▸ (h - g).norm_coe_le_norm ⟨p, hp⟩)).trans
      hdist.le)).1; change -ε ≤ h ⟨p, hp⟩ - g ⟨p, hp⟩ at h1
    have h2 : 0 ≤ g ⟨p, hp⟩ := hg ⟨p, hp⟩; rw [← heq ⟨p, hp⟩]; change 0 ≤ h ⟨p, hp⟩ + ε; linarith
  have hdiff : |L (h + ContinuousMap.const K ε) - L g| ≤ ‖L‖ * (2 * ε) := by
    rw [← map_sub, ← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    rw [show h + ContinuousMap.const K ε - g = (h - g) + ContinuousMap.const K ε by
      ext p; simp; ring]
    have hc : ‖ContinuousMap.const K ε‖ ≤ ε := (ContinuousMap.norm_le _ hε.le).mpr fun _ ↦ by
      rw [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos hε]
    linarith [norm_add_le (h - g) (ContinuousMap.const K ε), hc]
  have h1 : 2 * (‖L‖ + 1) * ε = -L g := mul_div_cancel₀ _ (by positivity)
  nlinarith [norm_nonneg L, (abs_le.mp hdiff).2]

private lemma measure_Iio_box_eq_zero {f : ℝ → ℝ} (u : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) (k : ℝ)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hrep : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ →
      ∫ p : ℝ × ℝ, Φ p ∂μ = entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p)) :
    μ (Iio (0 : ℝ) ×ˢ Ioo (-R₀ - 1) (R₀ + 1)) = 0 := by
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (-(n : ℝ) - 1) (-(1 / ((n : ℝ) + 2))) ×ˢ
    Icc (-R₀ - 1 + 1 / ((n : ℝ) + 2)) (R₀ + 1 - 1 / ((n : ℝ) + 2))
  have hcov : Iio (0 : ℝ) ×ˢ Ioo (-R₀ - 1) (R₀ + 1) ⊆ ⋃ n : ℕ, S n := by
    rintro ⟨t, x⟩ ⟨ht, hx1, hx2⟩; let m : ℝ := min (-t) (min (x - (-R₀ - 1)) ((R₀ + 1) - x))
    have hm_pos : 0 < m := lt_min (neg_pos.mpr ht) (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2))
    obtain ⟨N, hN⟩ := exists_nat_gt (max (-t) (1 / m))
    have hm : 1 / ((N : ℝ) + 2) ≤ m := (div_le_iff₀ (by positivity)).mpr <| by
      have h1 : 1 / m < (N : ℝ) + 2 := ((le_max_right _ _).trans_lt hN).trans (by linarith)
      rw [div_lt_iff₀ hm_pos] at h1; linarith
    exact mem_iUnion.mpr ⟨N, ⟨⟨by linarith [(le_max_left _ _).trans_lt hN],
      by linarith [hm.trans (min_le_left _ _)]⟩, ⟨by linarith [hm.trans ((min_le_right _ _).trans
        (min_le_left _ _))], by linarith [hm.trans ((min_le_right _ _).trans
        (min_le_right _ _))]⟩⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
  let δ : ℝ := 1 / ((n : ℝ) + 2); have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let ct : ℝ := (-(n : ℝ) - 1 + (-δ)) / 2; let rtIn : ℝ := (-δ - (-(n : ℝ) - 1)) / 2
  let bt : ContDiffBump ct := ⟨rtIn, rtIn + δ / 2,
    by dsimp only [rtIn]; linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
  let bx : ContDiffBump (0 : ℝ) := ⟨R₀ + 1 - δ, R₀ + 1 - δ / 2, by linarith, by linarith⟩
  let Φ : ℝ × ℝ → ℝ := fun p ↦ bt p.1 * bx p.2; have hΦ_test := prod_bump_isSpacetimeTest bt bx
  have hΦ_sub : tsupport Φ ⊆ Iio (0 : ℝ) ×ˢ univ := (closure_minimal (fun _ hp ↦ mem_prod.mpr
    ⟨subset_tsupport _ (mul_ne_zero_iff.mp hp).1, trivial⟩) (isClosed_closure.prod
    isClosed_univ)).trans fun p ⟨hp1, _⟩ ↦ by
      rw [bt.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hp1
      have h1 : p.1 ≤ ct + (rtIn + δ / 2) := sub_le_iff_le_add'.mp hp1.2
      have h2 : ct + (rtIn + δ / 2) = -(δ / 2) := by dsimp only [ct, rtIn]; ring
      rw [h2] at h1; exact ⟨h1.trans_lt (neg_lt_zero.mpr (half_pos hδ_pos)), trivial⟩
  have hint0 : ∫ p : ℝ × ℝ, Φ p ∂μ = 0 := by
    rw [hrep Φ hΦ_test.contDiff]; exact entropyDefectFun_eq_zero_of_tsupport_Iio u ν k
      (boxCutoff_mul_isSpacetimeTest hR₀ hΦ_test.contDiff)
      ((tsupport_mul_subset_right (f := boxCutoff R₀ hR₀) (g := Φ)).trans hΦ_sub)
  have hint_ind : ∫ p : ℝ × ℝ, (S n).indicator (fun _ ↦ (1 : ℝ)) p ∂μ ≤ ∫ p : ℝ × ℝ, Φ p ∂μ := by
    refine integral_mono ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_const (hs := measure_ne_top μ _)))
      (hΦ_test.contDiff.continuous.integrable_of_hasCompactSupport hΦ_test.hasCompactSupport)
      fun p ↦ ?_
    by_cases hp : p ∈ S n
    · have h1 : p.1 ∈ Metric.closedBall ct bt.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [bt, ct, rtIn, δ]
        exact ⟨by linarith [hp.1.1, hp.1.2], by linarith [hp.1.1, hp.1.2]⟩
      have h2 : p.2 ∈ Metric.closedBall (0 : ℝ) bx.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        dsimp only [bx, δ]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      rw [indicator_of_mem hp]; simp [Φ, bt.one_of_mem_closedBall h1, bx.one_of_mem_closedBall h2]
    · rw [indicator_of_notMem hp]; exact mul_nonneg bt.nonneg bx.nonneg
  rw [hint0, integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
    smul_eq_mul, mul_one] at hint_ind
  exact (measureReal_eq_zero_iff).mp (le_antisymm hint_ind ENNReal.toReal_nonneg)

private def rampTent (α : ℝ → ℝ) (δ t : ℝ) : ℝ := α ((t + δ) / δ) * (1 - α (t / δ))

private lemma measure_slice_zero_eq_zero {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ}
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u)) (hu_bdd : ∀ t x, |u t x| ≤ B)
    {ν : ℝ → Measure ℝ} {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α) (hα_d_nn : ∀ s, 0 ≤ deriv α s)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1)
    (htrace : ∀ (k : ℝ) (h : ℝ → ℝ), Integrable h volume →
      Tendsto (fun ε : ℝ ↦ ∫ p in posHalf, (ε⁻¹ * deriv α (p.1 / ε)) * |u p.1 p.2 - k| * h p.2)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x : ℝ, youngAbs ν k x * h x)))
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (k : ℝ) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hrep : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ →
      ∫ p : ℝ × ℝ, Φ p ∂μ = entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p)) :
    μ ({(0 : ℝ)} ×ˢ Icc (-R₀) R₀) = 0 := by
  let βx : ContDiffBump (0 : ℝ) := ⟨R₀, R₀ + 1 / 2, by linarith, by linarith⟩
  have hβ_int : Integrable (βx : ℝ → ℝ) volume :=
    βx.continuous.integrable_of_hasCompactSupport βx.hasCompactSupport
  have hα_mono : Monotone α := monotone_of_deriv_nonneg (hα_cd.differentiable (by simp)) hα_d_nn
  have hα_rng : ∀ s : ℝ, 0 ≤ α s ∧ α s ≤ 1 := fun s ↦
    ⟨if h : s ≤ 0 then (hα0 s h).ge else hα0 0 le_rfl ▸ hα_mono (le_of_not_ge h),
     if h : 1 ≤ s then (hα1 s h).le else hα1 1 le_rfl ▸ hα_mono (le_of_not_ge h)⟩
  let Φ : ℝ → ℝ × ℝ → ℝ := fun δ p ↦ rampTent α δ p.1 * βx p.2
  have hΦ_cd : ∀ {δ : ℝ}, 0 < δ → ContDiff ℝ ∞ (Φ δ) := fun {δ} _ ↦ (((hα_cd.comp
    ((contDiff_id.add contDiff_const).div_const δ)).mul (contDiff_const.sub (hα_cd.comp
      (contDiff_id.div_const δ)))).comp contDiff_fst).mul (βx.contDiff.comp contDiff_snd)
  have hΦ_box : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      tsupport (Φ δ) ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-R₀ - 1) (R₀ + 1) := fun {δ} hδ _ ↦ by
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_Icc.prod isClosed_Icc)
    have h1 : p.1 ∈ Icc (-δ) δ := by
      by_contra hnot; dsimp only [Φ, rampTent] at hp; rcases not_and_or.mp hnot with hlt | hgt
      · exact hp (by dsimp only; rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
          zero_mul, zero_mul])
      · exact hp (by dsimp only; rw [hα1 (p.1 / δ) ((one_le_div hδ).mpr (by linarith)), sub_self,
          mul_zero, zero_mul])
    have h2 := subset_tsupport _ (mul_ne_zero_iff.mp hp).2; rw [βx.tsupport_eq,
      Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h2; dsimp only [βx] at h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hμ_le : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      μ.real ({(0 : ℝ)} ×ˢ Icc (-R₀) R₀) ≤ entropyDefectFun f u ν k (Φ δ) := fun {δ} hδ hδh ↦ by
    have hΦ_eq : (fun p ↦ boxCutoff R₀ hR₀ p * Φ δ p) = Φ δ := by
      ext p; by_cases hp : p ∈ tsupport (Φ δ)
      · rw [boxCutoff_eq_one_on hR₀ (hΦ_box hδ hδh hp), one_mul]
      · rw [eq_zero_of_notMem_tsupport hp, mul_zero]
    have hi : ∫ p : ℝ × ℝ, ({(0 : ℝ)} ×ˢ Icc (-R₀) R₀).indicator (fun _ ↦ (1 : ℝ)) p ∂μ ≤
        ∫ p : ℝ × ℝ, Φ δ p ∂μ := by
      refine integral_mono ((integrable_indicator_iff ((measurableSet_singleton 0).prod
        measurableSet_Icc)).mpr (integrableOn_const (hs := measure_ne_top μ _)))
        ((hΦ_cd hδ).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
            fun _ hp ↦ hΦ_box hδ hδh (subset_tsupport _ hp))) fun p ↦ ?_
      by_cases hp : p ∈ ({(0 : ℝ)} ×ˢ Icc (-R₀) R₀)
      · rw [indicator_of_mem hp]; dsimp only [Φ, rampTent]
        rw [hp.1, zero_add, div_self hδ.ne', zero_div, hα1 1 le_rfl, hα0 0 le_rfl,
          βx.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right,
            Real.norm_eq_abs, abs_le]; exact hp.2)]; norm_num
      · rw [indicator_of_notMem hp]
        exact mul_nonneg (mul_nonneg (hα_rng _).1 (sub_nonneg.mpr (hα_rng _).2)) βx.nonneg
    rwa [integral_indicator ((measurableSet_singleton 0).prod measurableSet_Icc),
      setIntegral_const, smul_eq_mul, mul_one, hrep (Φ δ) (hΦ_cd hδ), hΦ_eq] at hi
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_kruzkovFlux_bound hf_cont B k
  have hdβ_cont : Continuous (deriv βx) := (contDiff_infty_iff_deriv.mp βx.contDiff).2.continuous
  have hdβ_supp : ∀ x ∉ Icc (-R₀ - 1 / 2) (R₀ + 1 / 2), deriv βx x = 0 := fun x hx ↦ by
    simpa using (eventuallyZero_notMem_tsupport fun hm ↦ by
      rw [βx.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hm
      dsimp only [βx] at hm; exact hx ⟨by linarith [hm.1], by linarith [hm.2]⟩).deriv_eq
  obtain ⟨Mdβ, hMdβ⟩ := (isCompact_Icc (a := -R₀ - 1 / 2)
    (b := R₀ + 1 / 2)).exists_bound_of_continuousOn hdβ_cont.continuousOn
  let M_dx : ℝ := max Mdβ 0; have hdβ_le : ∀ x, |deriv βx x| ≤ M_dx := fun x ↦ by
    by_cases hx : x ∈ Icc (-R₀ - 1 / 2) (R₀ + 1 / 2)
    · exact (by simpa [Real.norm_eq_abs] using hMdβ x hx : |deriv βx x| ≤
        Mdβ).trans (le_max_left _ _)
    · rw [hdβ_supp x hx, abs_zero]; exact le_max_right _ _
  let F : ℝ → ℝ × ℝ → ℝ := fun δ p ↦
    kruzkovFlux f k (u p.1 p.2) * (1 - α (p.1 / δ)) * deriv βx p.2
  let rect : ℝ → Set (ℝ × ℝ) := fun δ ↦ Icc (0 : ℝ) δ ×ˢ Icc (-R₀ - 1 / 2) (R₀ + 1 / 2)
  have hdom : ∀ δ : ℝ, IntegrableOn ((rect δ).indicator fun _ ↦ Mf * M_dx) posHalf volume := fun δ ↦
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr (integrableOn_const
      (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))).integrableOn
  have hbd : ∀ {δ : ℝ}, 0 < δ → ∀ p ∈ posHalf,
      ‖F δ p‖ ≤ (rect δ).indicator (fun _ ↦ Mf * M_dx) p := fun {δ} hδ p hp ↦ by
    rw [Real.norm_eq_abs]; by_cases hpr : p ∈ rect δ
    · rw [indicator_of_mem hpr, abs_mul, abs_mul]; have h2 : |1 - α (p.1 / δ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hα_rng (p.1 / δ)).2)]; linarith [(hα_rng (p.1 / δ)).1]
      exact (mul_le_mul (mul_le_mul (hMf _ (hu_bdd p.1 p.2)) h2 (abs_nonneg _) hMf_nn)
        (hdβ_le p.2) (abs_nonneg _) (mul_nonneg hMf_nn zero_le_one)).trans_eq (by ring)
    · have hz : F δ p = 0 := by
        rcases not_and_or.mp hpr with hp1 | hp2
        · simp [F, hα1 _ ((one_le_div hδ).mpr (le_of_not_ge fun hle ↦ hp1 ⟨hp.1.le, hle⟩))]
        · simp [F, hdβ_supp p.2 hp2]
      rw [hz, abs_zero]; exact indicator_nonneg (fun _ _ ↦ mul_nonneg hMf_nn (le_max_right _ _)) p
  have hF_int : ∀ {δ : ℝ}, 0 < δ → IntegrableOn (F δ) posHalf volume := fun hδ ↦
    (hdom _).integrable.mono ((((measurable_kruzkovFlux hf_cont k).comp hu_meas).mul
      (measurable_const.sub (hα_cd.continuous.measurable.comp (measurable_fst.div_const _)))).mul
      (hdβ_cont.measurable.comp measurable_snd)).aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mpr (Eventually.of_forall
        fun p hp ↦ by rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ mul_nonneg hMf_nn
          (le_max_right _ _)) p)]; exact hbd hδ p hp))
  have hsplit : ∀ {δ : ℝ}, 0 < δ → entropyDefectFun f u ν k (Φ δ) =
      ((∫ x : ℝ, youngAbs ν k x * βx x) - ∫ p in posHalf,
        (δ⁻¹ * deriv α (p.1 / δ)) * |u p.1 p.2 - k| * βx p.2) +
        ∫ p in posHalf, F δ p := fun {δ} hδ ↦ by
    unfold entropyDefectFun; let μR := volume.restrict posHalf
    have hbdry : (fun x : ℝ ↦ youngAbs ν k x * Φ δ (0, x)) = fun x ↦ youngAbs ν k x * βx x :=
      funext fun x ↦ by simp [Φ, rampTent, hδ.ne', hα1 1 le_rfl, hα0 0 le_rfl]
    have hbulk : EqOn (entropyTerm f u k (Φ δ))
        (fun p : ℝ × ℝ ↦ F δ p - (δ⁻¹ * deriv α (p.1 / δ)) * |u p.1 p.2 - k| * βx p.2)
        posHalf := fun p hp ↦ by
      have hev : rampTent α δ =ᶠ[𝓝 p.1] fun s ↦ 1 - α (s / δ) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hp.1) fun s hs ↦ by
          dsimp only [rampTent]; rw [hα1 _ ((one_le_div hδ).mpr (by linarith [hs.out])), one_mul]
      have hhas : HasDerivAt (fun s ↦ 1 - α (s / δ)) (-(δ⁻¹ * deriv α (p.1 / δ))) p.1 := by
        simpa [one_div, mul_comm] using (((hα_cd.differentiable (by simp))
          (p.1 / δ)).hasDerivAt.comp p.1 ((hasDerivAt_id p.1).div_const δ)).const_sub 1
      have hd_t : deriv (fun s ↦ Φ δ (s, p.2)) p.1 = -(δ⁻¹ * deriv α (p.1 / δ)) * βx p.2 :=
        ((hev.hasDerivAt_iff.mpr hhas).mul_const (βx p.2)).deriv
      have hd_x : deriv (fun y ↦ Φ δ (p.1, y)) p.2 = (1 - α (p.1 / δ)) * deriv βx p.2 := by
        dsimp only [Φ]
        rw [(((by exact βx.contDiff : ContDiff ℝ 1 βx).differentiable (by simp) p.2
          ).hasDerivAt.const_mul (rampTent α δ p.1)).deriv, hev.eq_of_nhds]
      dsimp only [entropyTerm, F]; rw [hd_t, hd_x]; ring
    let g : ℝ × ℝ → ℝ := fun p ↦ (δ⁻¹ * deriv α (p.1 / δ)) * βx p.2
    have hg_supp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := 0) (b := δ)).prod βx.hasCompactSupport.isCompact) fun p hp ↦ by
      refine ⟨?_, subset_tsupport _ (mul_ne_zero_iff.mp hp).2⟩; by_contra hn
      exact hp (by simp [g, eq_zero_of_notMem_tsupport (x := p.1 / δ) fun hm ↦ hn
        ⟨by linarith [(lt_div_iff₀ hδ).mp (hα_ts hm).1],
         by linarith [(div_lt_one hδ).mp (hα_ts hm).2]⟩])
    have hg_int : Integrable g μR := (((continuous_const.mul ((contDiff_infty_iff_deriv.mp
      hα_cd).2.continuous.comp (continuous_fst.div_const δ))).mul
      (βx.continuous.comp continuous_snd)).integrable_of_hasCompactSupport hg_supp).restrict
    have ha_int : Integrable (fun p : ℝ × ℝ ↦ (δ⁻¹ * deriv α (p.1 / δ)) * |u p.1 p.2 - k| *
        βx p.2) μR := by
      rw [show (fun p : ℝ × ℝ ↦ (δ⁻¹ * deriv α (p.1 / δ)) * |u p.1 p.2 - k| * βx p.2) =
          fun p ↦ |u p.1 p.2 - k| * g p by ext p; dsimp only [g]; ring]
      exact hg_int.bdd_mul (c := B + |k|) (continuous_abs.measurable.comp
        (hu_meas.sub measurable_const)).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
          change ‖|u p.1 p.2 - k|‖ ≤ B + |k|
          rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (u p.1 p.2) k, hu_bdd p.1 p.2])
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hbulk,
      integral_sub (hF_int hδ) ha_int, hbdry]; ring
  have hflux : Tendsto (fun δ : ℝ ↦ ∫ p in posHalf, F δ p) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    let Cbox : ℝ := Mf * M_dx * (2 * R₀ + 1); refine squeeze_zero_norm' ?_ (by
      simpa using ((continuous_id.const_mul Cbox).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hvol : volume.real (rect δ) = δ * (2 * R₀ + 1) := by
      simp only [rect, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - 0),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ R₀ + 1 / 2 - (-R₀ - 1 / 2))]; ring
    refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hF_int hδ).norm
      (hdom δ) (measurableSet_Ioi.prod MeasurableSet.univ) (hbd hδ))).trans (by
      rw [setIntegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
        smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) (mul_nonneg hMf_nn
        (le_max_right _ _))).trans_eq (by rw [hvol]; dsimp only [Cbox]; ring))
  have hdef : Tendsto (fun δ : ℝ ↦ entropyDefectFun f u ν k (Φ δ)) (nhdsWithin 0 (Ioi 0)) (𝓝 0)
    := by
    have htr := (tendsto_const_nhds (x := ∫ x : ℝ, youngAbs ν k x * βx x).sub
      (htrace k βx hβ_int)).add hflux
    rw [sub_self, zero_add] at htr
    exact htr.congr' (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (hsplit hδ).symm)
  exact (measureReal_eq_zero_iff).mp (le_antisymm (ge_of_tendsto hdef (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ ⟨h0, hh⟩
    exact hμ_le h0 hh)) ENNReal.toReal_nonneg)

end RieszDefectMeasure

/-- **Existence of Entropy Defect Measure on a Space-Time Box**: for a bounded measurable
function $u$ and bounded initial Young measure $\nu$ satisfying the boundary Kružkov entropy
inequality and the smooth initial-trace limit along a cutoff ramp $\alpha$, the defect functional
on $(-1, 1) \times (-R_0, R_0)$ is represented by a finite nonnegative Radon measure vanishing on
$\{t < 0\} \cap \mathbb{R} \times (-R_0 - 1, R_0 + 1)$ and on $\{0\} \times [-R_0, R_0]$. -/
theorem exists_entropyDefectMeasure_on_box
    {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ}
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u)) (hu_bdd : ∀ t x, |u t x| ≤ B)
    {ν : ℝ → Measure ℝ} (hν : IsBoundedYoungMeasure volume ν B)
    (hbdry : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest Φ →
      0 ≤ (∫ p in Ioi (0 : ℝ) ×ˢ univ, (|u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        ∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * Φ (0, x))
    {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α) (hα_d_nn : ∀ s, 0 ≤ deriv α s)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1)
    (htrace : ∀ (k : ℝ) (h : ℝ → ℝ), Integrable h volume →
      Tendsto (fun ε : ℝ ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (ε⁻¹ * deriv α (p.1 / ε)) * |u p.1 p.2 - k| * h p.2)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * h x)))
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (k : ℝ) :
    ∃ μ : Measure (ℝ × ℝ), IsFiniteMeasure μ ∧
      μ (Iio (0 : ℝ) ×ˢ Ioo (-R₀ - 1) (R₀ + 1)) = 0 ∧ μ ({(0 : ℝ)} ×ˢ Icc (-R₀) R₀) = 0 ∧
      (∀ Φ : ℝ × ℝ → ℝ, IsSpacetimeTest Φ → tsupport Φ ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-R₀) R₀ →
        (∫ p in Ioi (0 : ℝ) ×ˢ univ, (|u p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
          (∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * Φ (0, x)) =
          ∫ p : ℝ × ℝ, Φ p ∂μ) := by
  have : CompactSpace (defectBox R₀) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L, hL_nn, hL_smooth⟩ := exists_defect_dual hf_cont hu_meas hu_bdd hν hbdry hR₀ k
  let ρ := signedRieszMarkovEquiv L; have hρ_nn := (signedRieszMarkovEquiv_nonneg_iff L).mpr hL_nn
  let μ := ρ.toSignedMeasure.toJordanDecomposition.posPart.map Subtype.val
  have hrep : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → ∫ p : ℝ × ℝ, Φ p ∂μ =
      entropyDefectFun f u ν k (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) := fun Φ hΦ ↦ by
    let gΦ : C(defectBox R₀, ℝ) := ⟨fun p ↦ Φ p.val, hΦ.continuous.comp continuous_subtypeVal⟩
    rw [integral_map continuous_subtypeVal.measurable.aemeasurable
      hΦ.continuous.aestronglyMeasurable]
    have h0 := signedRieszMarkovEquiv_apply_integral L gΦ
    rw [RadonSignedMeasure.negPart_eq_zero_of_nonneg hρ_nn, integral_zero_measure, sub_zero] at h0
    change ∫ x : defectBox R₀, gΦ x ∂_ = _; rw [← h0]; exact hL_smooth Φ hΦ
  refine ⟨μ, inferInstance, measure_Iio_box_eq_zero u ν k hR₀ hrep, measure_slice_zero_eq_zero
    hf_cont hu_meas hu_bdd hα_cd hα_d_nn hα0 hα1 hα_ts htrace hR₀ k hrep, fun Φ hΦ hs ↦ ?_⟩
  have hmul : (fun p ↦ boxCutoff R₀ hR₀ p * Φ p) = Φ := funext fun p ↦ by
    by_cases hp : p ∈ tsupport Φ
    · have hp' := hs hp; rw [boxCutoff_eq_one_on hR₀ ⟨⟨hp'.1.1.le, hp'.1.2.le⟩,
        ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩⟩, one_mul]
    · rw [eq_zero_of_notMem_tsupport hp, mul_zero]
  exact (hmul ▸ hrep Φ hΦ.contDiff).symm

section VitaliScalingHelpers

private lemma exists_scaling_step (μ : ℕ → Measure (ℝ × ℝ)) (hμ_fin : ∀ n, IsFiniteMeasure (μ n))
    (j : ℕ) {r_prev : ℝ} (hr_prev : 0 < r_prev) :
    ∃ r_next : ℝ, 0 < r_next ∧ r_next < r_prev / 2 ∧ r_next < 1 / ((j : ℝ) + 2) ∧
      ∀ n ≤ j + 1, ∀ T ≤ j + 1,
        (μ n (Ioo (0 : ℝ) (r_next * ((T : ℝ) + 1)) ×ˢ univ)).toReal ≤
          (4 : ℝ) ^ (-(j + 1 : ℤ)) := by
  have hM : ∀ n : ℕ, ∃ M : ℕ, (μ n (Ioo (0 : ℝ) (1 / ((M : ℝ) + 1)) ×ˢ univ)).toReal ≤
      (4 : ℝ) ^ (-(j + 1 : ℤ)) := fun n ↦ by
    let A : ℕ → Set (ℝ × ℝ) := fun m ↦ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)) ×ˢ univ
    have hA : (⋂ m : ℕ, A m) = ∅ := by
      ext ⟨t, x⟩; simp only [mem_iInter, mem_prod, mem_Ioo, mem_univ, and_true,
        mem_empty_iff_false, iff_false, A]; intro hm
      obtain ⟨m, hlt⟩ := exists_nat_one_div_lt (hm 0).1
      exact not_lt_of_ge (by simpa [Nat.cast_add, Nat.cast_one] using hlt.le) (hm m).2
    have hμt := tendsto_measure_iInter_atTop (s := A) (fun _ ↦ (measurableSet_Ioo.prod
      MeasurableSet.univ).nullMeasurableSet) (fun m₁ m₂ hm ↦ Set.prod_mono
        (Ioo_subset_Ioo_right (one_div_le_one_div_of_le (by positivity) (by gcongr))) Subset.rfl)
      ⟨0, measure_ne_top (μ n) _⟩
    rw [hA, measure_empty] at hμt; obtain ⟨M, hM_le⟩ := (((ENNReal.continuousAt_toReal
      ENNReal.zero_ne_top).tendsto.comp hμt).eventually (gt_mem_nhds
        (by positivity : (0 : ℝ) < (4 : ℝ) ^ (-(j + 1 : ℤ))))).exists; exact ⟨M, hM_le.le⟩
  choose M_fn hM_fn using hM; let M : ℕ := (Finset.range (j + 2)).sup M_fn
  let r_next : ℝ :=
    min (r_prev / 3) (min (1 / ((j : ℝ) + 3)) (1 / (((M : ℝ) + 1) * ((j : ℝ) + 2))))
  refine ⟨r_next, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))),
    fun n hn T hT ↦ ?_⟩
  have hT_le : (T : ℝ) + 1 ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.succ_le_succ hT
  have hprod : r_next * ((T : ℝ) + 1) ≤ 1 / ((M_fn n : ℝ) + 1) := calc
    r_next * ((T : ℝ) + 1) ≤ (1 / (((M : ℝ) + 1) * ((j : ℝ) + 2))) * ((j : ℝ) + 2) :=
      mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) hT_le (by positivity) (by positivity)
    _ = 1 / ((M : ℝ) + 1) := by field_simp
    _ ≤ 1 / ((M_fn n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
      linarith [(Nat.cast_le (α := ℝ)).mpr
        (Finset.le_sup (Finset.mem_range.mpr (by omega)) : M_fn n ≤ M)])
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.prod_mono
    (Ioo_subset_Ioo_right hprod) Subset.rfl))).trans (hM_fn n)

private lemma exists_scaling_sequence (μ : ℕ → Measure (ℝ × ℝ))
    (hμ_fin : ∀ n, IsFiniteMeasure (μ n)) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ (∀ j, r j ≤ 1 / ((j : ℝ) + 1)) ∧
      Tendsto r atTop (𝓝 0) ∧ ∀ j n T : ℕ, 1 ≤ j → n ≤ j → T ≤ j →
        (μ n (Ioo (0 : ℝ) (r j * ((T : ℝ) + 1)) ×ˢ univ)).toReal ≤ (4 : ℝ) ^ (-(j : ℤ)) := by
  let seq : ℕ → {r : ℝ // 0 < r} := Nat.rec ⟨1 / 2, by norm_num⟩ fun j x ↦
    ⟨Classical.choose (exists_scaling_step μ hμ_fin j x.property),
      (Classical.choose_spec (exists_scaling_step μ hμ_fin j x.property)).1⟩
  let r : ℕ → ℝ := fun j ↦ (seq j).val; have hr_pos : ∀ j, 0 < r j := fun j ↦ (seq j).property
  have hstep : ∀ j, r (j + 1) < r j / 2 ∧ r (j + 1) < 1 / ((j : ℝ) + 2) ∧ ∀ n ≤ j + 1,
      ∀ T ≤ j + 1, (μ n (Ioo (0 : ℝ) (r (j + 1) * ((T : ℝ) + 1)) ×ˢ univ)).toReal ≤
        (4 : ℝ) ^ (-(j + 1 : ℤ)) := fun j ↦
    (Classical.choose_spec (exists_scaling_step μ hμ_fin j (seq j).property)).2
  have hr_le : ∀ j, r j ≤ 1 / ((j : ℝ) + 1) := fun j ↦ by
    cases j with | zero => simp [r, seq]; norm_num | succ k =>
      push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; exact (hstep k).2.1.le
  refine ⟨r, strictAnti_nat_of_succ_lt fun j ↦ (hstep j).1.trans (half_lt_self (hr_pos j)), hr_pos,
    hr_le, squeeze_zero (fun j ↦ (hr_pos j).le) hr_le tendsto_one_div_add_atTop_nhds_zero_nat,
    fun j n T hj hn hT ↦ ?_⟩
  cases j with | zero => exact absurd hj (by omega) | succ k => exact (hstep k).2.2 n hn T hT

private lemma measure_limsup_scaling_bad_eq_zero {R₀ : ℝ} (μ : ℕ → Measure (ℝ × ℝ))
    (hμ_fin : ∀ n, IsFiniteMeasure (μ n)) {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j)
    (hr_le : ∀ j, r j ≤ 1) (hr_bd : ∀ j n T : ℕ, 1 ≤ j → n ≤ j → T ≤ j →
      (μ n (Ioo (0 : ℝ) (r j * ((T : ℝ) + 1)) ×ˢ univ)).toReal ≤ (4 : ℝ) ^ (-(j : ℤ)))
    (n T R m : ℕ) :
    volume (limsup (fun j ↦ if j < max n T + 1 then ∅ else
      {x₀ ∈ Ioo (-R₀) R₀ | (1 / ((m : ℝ) + 1)) * r j < (μ n (Ioo 0 (r j * ((T : ℝ) + 1)) ×ˢ
        Metric.ball x₀ (r j * ((R : ℝ) + 1)))).toReal}) atTop) = 0 := by
  let δ : ℝ := 1 / ((m : ℝ) + 1); let C : ℝ := 8 * ((R : ℝ) + 1) / δ
  let S : ℕ → Set ℝ := fun j ↦ if j < max n T + 1 then ∅ else {x₀ ∈ Ioo (-R₀) R₀ |
    δ * r j < (μ n (Ioo 0 (r j * ((T : ℝ) + 1)) ×ˢ
      Metric.ball x₀ (r j * ((R : ℝ) + 1)))).toReal}
  have hS_bound : ∀ j : ℕ, volume (S j) ≤ ENNReal.ofReal (C * (4 : ℝ) ^ (-(j : ℤ))) := fun j ↦ by
    by_cases hj : j < max n T + 1
    · dsimp only [S]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), measure_empty]; exact bot_le
    · have hj_ge : max n T + 1 ≤ j := not_lt.mp hj
      let rad : ℝ := r j * ((R : ℝ) + 1); let It : Set ℝ := Ioo 0 (r j * ((T : ℝ) + 1))
      have hrad_pos : 0 < rad := mul_pos (hr_pos j) (by positivity)
      obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_ball (S j) id (fun _ ↦ rad) rad
          (fun _ _ ↦ le_rfl) 4 (by norm_num)
      have hSj : S j = {x₀ ∈ Ioo (-R₀) R₀ |
          δ * r j < (μ n (It ×ˢ Metric.ball x₀ rad)).toReal} := by
        dsimp only [S, It, rad]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      have hu_fin : u.Finite := by
        by_contra hu_inf; let box := Ioo (-R₀ - (R + 1)) (R₀ + (R + 1))
        obtain ⟨N, hN⟩ := exists_nat_gt ((volume box).toReal / (2 * rad))
        obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hu_inf N
        have hsum : ∑ b ∈ s, volume (Metric.ball b rad) ≤ volume box := by
          rw [← measure_biUnion_finset (by simpa only [id_eq] using hu_disj.subset hs_sub)
            (fun _ _ ↦ measurableSet_ball)]
          refine measure_mono (iUnion₂_subset fun b hb y hy ↦ ?_)
          have hbm := hu_sub (hs_sub hb); rw [hSj] at hbm; rw [Metric.mem_ball, Real.dist_eq,
            abs_lt] at hy; have hrl : rad ≤ (R : ℝ) + 1 := mul_le_of_le_one_left (by positivity)
            (hr_le j); exact ⟨by linarith [hbm.1.1, hy.1, hrl], by linarith [hbm.1.2, hy.2, hrl]⟩
        have hbox_lt_top : volume box ≠ ⊤ := by
          dsimp only [box]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        have h1 := ENNReal.toReal_mono hbox_lt_top (by simpa only [Real.volume_ball,
          Finset.sum_const, hs_card, nsmul_eq_mul] using hsum)
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
        linarith [(div_lt_iff₀ (by positivity)).mp hN]
      let uf := hu_fin.toFinset
      have hμ_sum : ∑ b ∈ uf, μ n (It ×ˢ Metric.ball b rad) ≤ μ n (It ×ˢ univ) := by
        have hdisj : (uf : Set ℝ).PairwiseDisjoint fun b ↦ It ×ˢ Metric.ball b rad :=
          fun a ha b hb hab ↦ disjoint_prod.mpr (Or.inr (by
            simpa only [id_eq] using hu_disj (hu_fin.mem_toFinset.mp ha)
              (hu_fin.mem_toFinset.mp hb) hab))
        rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo.prod measurableSet_ball)]
        exact measure_mono (iUnion₂_subset fun _ _ ↦ Set.prod_mono Subset.rfl (subset_univ _))
      have hcard : (uf.card : ℝ) * (δ * r j) ≤ (4 : ℝ) ^ (-(j : ℤ)) := by
        have h1 : (uf.card : ℝ) * (δ * r j) ≤
            (∑ b ∈ uf, μ n (It ×ˢ Metric.ball b rad)).toReal := by
          rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun b hb ↦ by
            have hm := hu_sub (hu_fin.mem_toFinset.mp hb); rw [hSj] at hm; exact hm.2.le
        exact h1.trans ((ENNReal.toReal_mono (measure_ne_top _ _) hμ_sum).trans
          (hr_bd j n T (by omega) (by omega) (by omega)))
      have hvol : volume (S j) ≤ (uf.card : ℝ≥0∞) * ENNReal.ofReal (8 * rad) :=
        (measure_mono fun x hx ↦ let ⟨b, hb, hs⟩ := hu_cov x hx
          mem_iUnion₂.mpr ⟨b, hu_fin.mem_toFinset.mpr hb, hs (Metric.mem_ball_self hrad_pos)⟩).trans
          ((measure_biUnion_finset_le uf (fun b ↦ Metric.ball b (4 * rad))).trans_eq (by
            simp_rw [Real.volume_ball, show 2 * (4 * rad) = 8 * rad by ring, Finset.sum_const,
              nsmul_eq_mul]))
      exact hvol.trans (by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), show (uf.card : ℝ) *
          (8 * rad) = C * ((uf.card : ℝ) * (δ * r j)) by dsimp only [rad, C, δ]; field_simp]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcard
          (by dsimp only [C, δ]; positivity)))
  have hsum : Summable (fun j : ℕ ↦ C * (4 : ℝ) ^ (-(j : ℤ))) := by
    rw [show (fun j : ℕ ↦ C * (4 : ℝ) ^ (-(j : ℤ))) = fun j : ℕ ↦ C * (1 / 4 : ℝ) ^ j from
      funext fun j ↦ by rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  exact measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
    simpa only [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum]
      using tsum_le_tsum hS_bound))

end VitaliScalingHelpers

/-- **Vitali Vanishing Scaling for Sequences of Finite Measures**: given any sequence of finite
measures $\mu_n$ on $\mathbb{R}^2$, there exists a strictly decreasing sequence $r_j \downarrow 0$
such that for Lebesgue-almost every $x_0 \in (-R_0, R_0)$ and every $n, T, R \in \mathbb{N}$,
$\mu_n((0, r_j(T+1)) \times B(x_0, r_j(R+1))) / r_j \to 0$ as $j \to \infty$. -/
theorem exists_seq_scaling_tendsto_measure_div_zero
    (R₀ : ℝ) (μ : ℕ → Measure (ℝ × ℝ))
    (hμ_fin : ∀ n, IsFiniteMeasure (μ n)) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᵐ x₀ ∂volume.restrict (Ioo (-R₀) R₀), ∀ n T R : ℕ,
        Tendsto (fun j ↦ (μ n (Ioo (0 : ℝ) (r j * ((T : ℝ) + 1)) ×ˢ
          Metric.ball x₀ (r j * ((R : ℝ) + 1)))).toReal / r j) atTop (𝓝 0) := by
  obtain ⟨r, hanti, hr_pos, hr_le, htend, hr_bd⟩ := exists_scaling_sequence μ hμ_fin
  have hr_le1 : ∀ j, r j ≤ 1 := fun j ↦
    (hr_le j).trans (by rw [div_le_one (by positivity)]; linarith)
  refine ⟨r, hanti, hr_pos, htend, ?_⟩
  have hnull : ∀ᵐ x₀ ∂volume.restrict (Ioo (-R₀) R₀), ∀ p : ℕ × ℕ × ℕ × ℕ,
      x₀ ∉ limsup (fun j ↦ if j < max p.1 p.2.1 + 1 then ∅ else
        {x₀ ∈ Ioo (-R₀) R₀ | (1 / ((p.2.2.2 : ℝ) + 1)) * r j < (μ p.1 (Ioo (0 : ℝ)
          (r j * ((p.2.1 : ℝ) + 1)) ×ˢ Metric.ball x₀ (r j * ((p.2.2.1 : ℝ) + 1)))).toReal})
        atTop := ae_all_iff.mpr fun ⟨n, T, R, m⟩ ↦ ae_iff.mpr (measure_mono_null (fun _ hx ↦ by
    simpa using hx) (le_antisymm ((Measure.restrict_le_self _).trans_eq
    (measure_limsup_scaling_bad_eq_zero μ hμ_fin hr_pos hr_le1 hr_bd n T R m)) bot_le))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with x₀ hx₀ hnot n T R
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hnot_m := hnot (n, T, R, m); simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter,
    iSup_eq_iUnion, mem_iInter, mem_iUnion, not_forall, not_exists] at hnot_m
  obtain ⟨J, hJ⟩ := hnot_m; refine ⟨max J (max n T + 1), fun j hj ↦ ?_⟩
  have hnm := hJ j ((le_max_left _ _).trans hj)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ((le_max_right _ _).trans hj)))] at hnm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (hr_pos j).le)]
  exact ((div_le_iff₀ (hr_pos j)).mpr (not_lt.mp fun hlt ↦ hnm ⟨hx₀, hlt⟩)).trans_lt
    (by simpa [Nat.cast_add, Nat.cast_one] using hm)

end PaperLib.ScalarConservation
