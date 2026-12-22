/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Heat-Kernel Rayleigh Difference Quotient and Convex-Domain Zero-Trace Theorem

Monotonicity and continuity of the heat-kernel Rayleigh difference quotient
`Q_t(v) = t⁻¹ (‖v‖² - ⟪v, P_t v⟫)` on `(0, ∞)` for the heat semigroup `P_t` on `L²(E)`, together
with the convex-domain zero-trace theorem: every `u ∈ W^{1,2}(E)` vanishing almost everywhere
outside a nonempty bounded convex open set `Ω ⊆ E` restricts to `W^{1,2}_0(Ω)`.

## Main declarations

* `Spectral.heatRayleighForm`, `Spectral.heatRayleighForm_def`,
  `Spectral.heatRayleighForm_nonneg`, `Spectral.heatRayleighForm_eq_integral`,
  `Spectral.continuousOn_heatRayleighForm`, `Spectral.heatRayleighForm_antitoneOn`: definition,
  nonnegativity, integral kernel representation, continuity, and antitonicity on `(0, ∞)` of
  the heat-kernel Rayleigh difference quotient.
* `Spectral.mem_w1p0Submodule_of_convex_zero_outside`: if `Ω ⊆ E` is nonempty, bounded, open,
  and convex, and `u ∈ W^{1,2}(E)` vanishes almost everywhere outside `Ω`, then
  `W1p.restrictL le_top u ∈ w1p0Submodule volume Ω 2`.

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.Semigroups TopologicalSpace Topology
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal

section HeatRayleighForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The heat-kernel Rayleigh difference quotient
`Q_t(v) = t⁻¹ (‖v‖² - ⟪v, P_t v⟫)` on `L²(E)`. -/
def heatRayleighForm (t : ℝ) (v : Lp ℝ 2 (volume : Measure E)) : ℝ :=
  t⁻¹ * (‖v‖ ^ 2 -
    ⟪v, (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t v⟫_ℝ)

/-- Defining formula for `Spectral.heatRayleighForm`. -/
theorem heatRayleighForm_def (t : ℝ) (v : Lp ℝ 2 (volume : Measure E)) :
    heatRayleighForm t v =
      t⁻¹ * (‖v‖ ^ 2 -
        ⟪v, (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t v⟫_ℝ) := by
  rfl

/-- The heat-kernel Rayleigh difference quotient `Q_t(v)` is nonnegative for all `t : ℝ`. -/
theorem heatRayleighForm_nonneg (t : ℝ) (v : Lp ℝ 2 (volume : Measure E)) :
    0 ≤ heatRayleighForm t v := by
  rw [heatRayleighForm_def]
  let P := (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t
  rcases le_or_gt t 0 with ht | ht
  · change 0 ≤ t⁻¹ * (‖v‖ ^ 2 - ⟪v, P v⟫_ℝ)
    rw [StronglyContinuousSemigroup.realOperator_of_nonpos_apply _ ht,
      real_inner_self_eq_norm_sq, sub_self, mul_zero]
  · have hnorm : ‖P v‖ ≤ ‖v‖ := by
      simpa only [one_mul] using (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).contracting_real t)
        (norm_nonneg v))
    have hinner : ⟪v, P v⟫_ℝ ≤ ‖v‖ ^ 2 := (real_inner_le_norm v _).trans <| by
      simpa only [sq] using mul_le_mul_of_nonneg_left hnorm (norm_nonneg v)
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 hinner)

private lemma heatSemigroup_realOperator_eq_of_pos {t : ℝ} (ht : 0 < t) :
    (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t =
      heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num) ⟨t, ht.le⟩ :=
  (heatSemigroup (E := E) (F := ℝ) (p := 2)
    (by norm_num)).toStronglyContinuousSemigroup.realOperator_coe ⟨t, ht.le⟩

private lemma inner_heatSemigroup_realOperator_eq_integral {t : ℝ} (ht : 0 < t)
    (u w : Lp ℝ 2 (volume : Measure E)) :
    ⟪(heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t u, w⟫_ℝ =
      ∫ x : E, ∫ y : E, heatKernel t (x - y) * u y * w x := by
  have ht_ne : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := ne_of_apply_ne NNReal.toReal ht.ne'
  rw [heatSemigroup_realOperator_eq_of_pos ht, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [heatSemigroup_ae_eq_convolution_coeFn (E := E) (F := ℝ) (p := 2)
    (by norm_num) ht_ne u] with x hx
  rw [hx, convolution_lsmul]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  change w x * (∫ y : E, heatKernel t y * u (x - y)) = ∫ y : E, heatKernel t (x - y) * u y * w x
  rw [mul_comm, ← integral_mul_const, ← integral_sub_left_eq_self (μ := (volume : Measure E))
    (fun y ↦ (heatKernel t y * u (x - y)) * w x) x]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])

/-- Integral-kernel representation of `Spectral.heatRayleighForm` for `t > 0`. -/
theorem heatRayleighForm_eq_integral {t : ℝ} (ht : 0 < t) (v : Lp ℝ 2 (volume : Measure E)) :
    heatRayleighForm t v =
      (1 / t) * ((∫ x : E, (v : E → ℝ) x ^ 2) -
        ∫ x : E, ∫ y : E, heatKernel t (x - y) * v x * v y) := by
  have hinner :
      ⟪v, (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t v⟫_ℝ =
        ∫ x : E, ∫ y : E, heatKernel t (x - y) * v x * v y := by
    rw [real_inner_comm, inner_heatSemigroup_realOperator_eq_integral ht v v]
    exact integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ by ring))
  have hnorm : ‖v‖ ^ 2 = ∫ x : E, (v : E → ℝ) x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [heatRayleighForm_def, one_div, hinner, hnorm]

/-- Continuity of `t ↦ heatRayleighForm t v` on `(0, ∞)`. -/
theorem continuousOn_heatRayleighForm (v : Lp ℝ 2 (volume : Measure E)) :
    ContinuousOn (fun t ↦ heatRayleighForm t v) (Set.Ioi 0) := by
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun _ ht ↦ ne_of_gt ht
  have hdiff : Continuous fun t : ℝ ↦
      ‖v‖ ^ 2 -
        ⟪v, (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t v⟫_ℝ :=
    continuous_const.sub <| continuous_const.inner
      ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).continuous_realOperator_apply v)
  exact (hinv.mul hdiff.continuousOn).congr fun t _ ↦ (heatRayleighForm_def t v).symm

private def shearReflEquiv : E × E ≃ᵐ E × E where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)

private lemma measurePreserving_shearReflEquiv :
    MeasurePreserving (shearReflEquiv (E := E)) (volume.prod volume) (volume.prod volume) := by
  classical
  refine ⟨shearReflEquiv.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply shearReflEquiv.measurable (hs.prod ht),
    Measure.prod_apply ((hs.prod ht).preimage shearReflEquiv.measurable)]
  have hpre (z : E) : Prod.mk z ⁻¹' ((shearReflEquiv (E := E)) ⁻¹' (s ×ˢ t)) =
      if z ∈ s then (z - ·) ⁻¹' t else ∅ := by
    ext x; by_cases hzs : z ∈ s <;> simp [shearReflEquiv, hzs]
  have hsub (z : E) : MeasurePreserving (fun x : E ↦ z - x) volume volume := by
    convert (measurePreserving_add_left (volume : Measure E) z).comp
      (Measure.measurePreserving_neg (volume : Measure E)) using 1
    ext x; simp [sub_eq_add_neg]
  calc ∫⁻ z, volume (Prod.mk z ⁻¹' ((shearReflEquiv (E := E)) ⁻¹' (s ×ˢ t)))
      = ∫⁻ z, s.indicator (fun _ ↦ volume t) z := lintegral_congr fun z ↦ by
          rw [hpre z]
          by_cases hzs : z ∈ s
          · simp [hzs, (hsub z).measure_preimage ht.nullMeasurableSet]
          · simp [hzs]
    _ = volume s * volume t := by rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma integrable_heatKernel_mul_fst_sq {t : ℝ} (ht : 0 < t)
    (w : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ heatKernel t (p.1 - p.2) * w p.1 ^ 2) (volume.prod volume) := by
  have h0 : Integrable (fun z : E × E ↦ w z.1 ^ 2 * heatKernel t z.2) (volume.prod volume) :=
    (Lp.memLp w).integrable_sq.mul_prod (integrable_heatKernel ht)
  have h1 := (measurePreserving_shearReflEquiv (E := E)).integrable_comp_emb
    shearReflEquiv.measurableEmbedding |>.2 h0
  refine h1.congr (.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply, shearReflEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  ring

private lemma integrable_heatKernel_mul_prod {t : ℝ} (ht : 0 < t)
    (u w : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ heatKernel t (p.1 - p.2) * u p.2 * w p.1)
      (volume.prod volume) := by
  have hu : Integrable (fun p : E × E ↦ heatKernel t (p.1 - p.2) * u p.2 ^ 2)
      (volume.prod volume) := by
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure E))
      (ν := (volume : Measure E))).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.2 (integrable_heatKernel_mul_fst_sq ht u)
    refine hswap.congr (.of_forall fun p ↦ ?_)
    change heatKernel t (p.2 - p.1) * u p.2 ^ 2 = heatKernel t (p.1 - p.2) * u p.2 ^ 2
    rw [← heatKernel_neg t (p.2 - p.1), neg_sub]
  have hm : AEStronglyMeasurable (fun p : E × E ↦ heatKernel t (p.1 - p.2) * u p.2 * w p.1)
      (volume.prod volume) :=
    (((contDiff_heatKernel (k := ⊤) t).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul
      ((Lp.aestronglyMeasurable w).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  refine ((hu.add (integrable_heatKernel_mul_fst_sq ht w)).div_const 2).mono' hm
    (.of_forall fun p ↦ ?_)
  have hk := (heatKernel_pos ht (p.1 - p.2)).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk, Pi.add_apply, ← sub_nonneg]
  have hsq : (heatKernel t (p.1 - p.2) * u p.2 ^ 2 + heatKernel t (p.1 - p.2) * w p.1 ^ 2) / 2 -
      heatKernel t (p.1 - p.2) * |u p.2| * |w p.1| =
      heatKernel t (p.1 - p.2) * ((|u p.2| - |w p.1|) ^ 2 / 2) := by
    rw [← sq_abs (u p.2), ← sq_abs (w p.1)]; ring
  rw [hsq]
  exact mul_nonneg hk (by positivity)

private lemma isSelfAdjoint_heatSemigroup_realOperator (t : ℝ) :
    IsSelfAdjoint
      ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [StronglyContinuousSemigroup.realOperator_of_nonpos _ ht]; exact IsSelfAdjoint.one _
  · refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun u w ↦ ?_
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_heatSemigroup_realOperator_eq_integral ht u w,
      real_inner_comm, inner_heatSemigroup_realOperator_eq_integral ht w u,
      integral_integral_swap (integrable_heatKernel_mul_prod ht u w)]
    refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only; rw [← heatKernel_neg t (x - y), neg_sub]; ring

private lemma nonneg_heatSemigroup_realOperator {t : ℝ} (ht : 0 ≤ t) :
    (0 : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) ≤
      (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_heatSemigroup_realOperator t, fun v ↦ ?_⟩
  let S := (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).toStronglyContinuousSemigroup
  have hcomp : S.realOperator t = (S.realOperator (t / 2)).comp (S.realOperator (t / 2)) := by
    simpa only [add_halves] using
      S.realOperator_add (t / 2) (t / 2) (by positivity) (by positivity)
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_heatSemigroup_realOperator (E := E) (t / 2))
  calc 0 ≤ ‖S.realOperator (t / 2) v‖ ^ 2 := sq_nonneg _
    _ = ⟪S.realOperator (t / 2) v, S.realOperator (t / 2) v⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ⟪S.realOperator (t / 2) (S.realOperator (t / 2) v), v⟫_ℝ :=
      (hsym (S.realOperator (t / 2) v) v).symm
    _ = ⟪S.realOperator t v, v⟫_ℝ := by rw [hcomp, ContinuousLinearMap.comp_apply]

private lemma heatSemigroup_realOperator_le_one (t : ℝ) :
    (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨(IsSelfAdjoint.one _).sub (isSelfAdjoint_heatSemigroup_realOperator t), fun v ↦ ?_⟩
  let P := (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t
  have hnorm : ‖P v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).contracting_real t)
      (norm_nonneg v))
  have hinner : ⟪P v, v⟫_ℝ ≤ ‖v‖ ^ 2 := (real_inner_le_norm (P v) v).trans <| by
    simpa only [sq] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
  simpa only [sub_apply, one_apply_eq_self, inner_sub_left,
    real_inner_self_eq_norm_sq, sub_nonneg] using hinner

private lemma heatSemigroup_realOperator_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator t ^ n =
      (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator (n * t) := by
  let S := (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).toStronglyContinuousSemigroup
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, S.realOperator_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ih, ContinuousLinearMap.mul_def, Nat.cast_succ, add_mul, one_mul,
      ← S.realOperator_add (n * t) t (mul_nonneg (Nat.cast_nonneg n) ht) ht]

private lemma mul_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k m : ℕ} (hkm : k ≤ m) :
    (k : ℝ) * (1 - x ^ m) ≤ (m : ℝ) * (1 - x ^ k) := by
  have hgeom (n : ℕ) : (1 - x) * ∑ j ∈ Finset.range n, x ^ j = 1 - x ^ n := by
    rw [← neg_sub x 1, neg_mul, mul_comm, geom_sum_mul, neg_sub]
  rw [← hgeom m, ← hgeom k, mul_left_comm (k : ℝ), mul_left_comm (m : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hx1)
  have hsplit := (Finset.sum_range_add_sum_Ico (fun j ↦ x ^ j) hkm).symm
  have hIco : ∑ j ∈ Finset.Ico k m, x ^ j ≤ ((m - k : ℕ) : ℝ) * x ^ k := by
    calc ∑ j ∈ Finset.Ico k m, x ^ j
        ≤ ∑ _j ∈ Finset.Ico k m, x ^ k :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_of_le_one hx0 hx1 (Finset.mem_Ico.1 hj).1
      _ = ((m - k : ℕ) : ℝ) * x ^ k := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hrange : (k : ℝ) * x ^ k ≤ ∑ i ∈ Finset.range k, x ^ i := by
    calc (k : ℝ) * x ^ k
        = ∑ _i ∈ Finset.range k, x ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, x ^ i :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hx0 hx1 (Finset.mem_range.1 hi).le
  have hmk : (k : ℝ) + ((m - k : ℕ) : ℝ) = m := by rw [Nat.cast_sub hkm]; ring
  calc (k : ℝ) * ∑ j ∈ Finset.range m, x ^ j
      = (k : ℝ) * ∑ i ∈ Finset.range k, x ^ i + (k : ℝ) * ∑ j ∈ Finset.Ico k m, x ^ j := by
        rw [hsplit, mul_add]
    _ ≤ (k : ℝ) * ∑ i ∈ Finset.range k, x ^ i + ((m - k : ℕ) : ℝ) * ((k : ℝ) * x ^ k) := by
        linarith [mul_le_mul_of_nonneg_left hIco (Nat.cast_nonneg k)]
    _ ≤ (k : ℝ) * ∑ i ∈ Finset.range k, x ^ i + ((m - k : ℕ) : ℝ) * ∑ i ∈ Finset.range k, x ^ i :=
        add_le_add_right (mul_le_mul_of_nonneg_left hrange (Nat.cast_nonneg _)) _
    _ = (m : ℝ) * ∑ i ∈ Finset.range k, x ^ i := by rw [← add_mul, hmk]

private lemma heatRayleighForm_nat_mul_le {δ : ℝ} (hδ : 0 < δ) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (v : Lp ℝ 2 (volume : Measure E)) :
    heatRayleighForm (m * δ) v ≤ heatRayleighForm (k * δ) v := by
  let Q (s : ℝ) := (heatSemigroup (E := E) (F := ℝ) (p := 2) (by norm_num)).realOperator s
  let P := Q δ
  have hSA : IsSelfAdjoint P := isSelfAdjoint_heatSemigroup_realOperator δ
  have hspec : ∀ x ∈ spectrum ℝ P, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦
    ⟨spectrum_nonneg_of_nonneg (nonneg_heatSemigroup_realOperator hδ.le) hx,
      (CFC.le_one_iff P hSA).1 (heatSemigroup_realOperator_le_one δ) x hx⟩
  have hcfc (c : ℝ) (n : ℕ) : cfc (fun x : ℝ ↦ c * (1 - x ^ n)) P = c • (1 - P ^ n) := by
    rw [cfc_const_mul c _ P (by fun_prop),
      cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ n) P (by fun_prop) (by fun_prop),
      cfc_const_one (R := ℝ) P, cfc_pow_id (R := ℝ) P n]
  have hle_op : (k : ℝ) • (1 - P ^ m) ≤ (m : ℝ) • (1 - P ^ k) := by
    rw [← hcfc (k : ℝ) m, ← hcfc (m : ℝ) k]
    exact cfc_mono (fun x hx ↦ mul_one_sub_pow_le (hspec x hx).1 (hspec x hx).2 hkm)
      (by fun_prop) (by fun_prop)
  have hpos : 0 ≤ ⟪((m : ℝ) • (1 - P ^ k) - (k : ℝ) • (1 - P ^ m)) v, v⟫_ℝ :=
    (ContinuousLinearMap.le_def.1 hle_op).inner_nonneg_left v
  change 0 ≤ ⟪((m : ℝ) • (1 - P ^ k) - (k : ℝ) • (1 - P ^ m)) v, v⟫_ℝ at hpos
  rw [heatSemigroup_realOperator_pow hδ.le m, heatSemigroup_realOperator_pow hδ.le k] at hpos
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial] at hpos
  have hk_symm : ⟪Q (k * δ) v, v⟫_ℝ = ⟪v, Q (k * δ) v⟫_ℝ := real_inner_comm v _
  have hm_symm : ⟪Q (m * δ) v, v⟫_ℝ = ⟪v, Q (m * δ) v⟫_ℝ := real_inner_comm v _
  have hkm_ineq : (k : ℝ) * (‖v‖ ^ 2 - ⟪v, Q (m * δ) v⟫_ℝ) ≤
      (m : ℝ) * (‖v‖ ^ 2 - ⟪v, Q (k * δ) v⟫_ℝ) := by
    change _ ≤ _ at hpos
    rw [hk_symm, hm_symm] at hpos
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (hk.trans hkm)
  have hden : 0 < (k : ℝ) * (m : ℝ) * δ := by positivity
  rw [heatRayleighForm_def, heatRayleighForm_def]
  have hdiv := div_le_div_of_nonneg_right hkm_ineq hden.le
  calc (m * δ)⁻¹ * (‖v‖ ^ 2 - ⟪v, Q (m * δ) v⟫_ℝ)
      = ((k : ℝ) * (‖v‖ ^ 2 - ⟪v, Q (m * δ) v⟫_ℝ)) / ((k : ℝ) * (m : ℝ) * δ) := by
        field_simp [hk_pos.ne', hm_pos.ne', hδ.ne']
    _ ≤ ((m : ℝ) * (‖v‖ ^ 2 - ⟪v, Q (k * δ) v⟫_ℝ)) / ((k : ℝ) * (m : ℝ) * δ) := hdiv
    _ = (k * δ)⁻¹ * (‖v‖ ^ 2 - ⟪v, Q (k * δ) v⟫_ℝ) := by
        field_simp [hk_pos.ne', hm_pos.ne', hδ.ne']

private lemma heatRayleighForm_rat_le {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (v : Lp ℝ 2 (volume : Measure E)) :
    heatRayleighForm (q₂ : ℝ) v ≤ heatRayleighForm (q₁ : ℝ) v := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  let d : ℕ := q₁.den * q₂.den
  let k : ℕ := q₁.num.toNat * q₂.den
  let m : ℕ := q₂.num.toNat * q₁.den
  have hd_pos : 0 < d := mul_pos q₁.pos q₂.pos
  have hk_pos : 1 ≤ k := mul_pos (Int.lt_toNat.2 (Rat.num_pos.2 hq₁)) q₂.pos
  have hnum₁ : ((q₁.num.toNat : ℕ) : ℚ) = (q₁.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hq₁).le
  have hnum₂ : ((q₂.num.toNat : ℕ) : ℚ) = (q₂.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hq₂).le
  have hq₁_eq : (q₁ : ℝ) = (k : ℝ) * (1 / (d : ℝ)) := by
    have hq' : q₁ = (k : ℚ) / (d : ℚ) := by
      dsimp only [k, d]; push_cast
      rw [hnum₁, mul_div_mul_right _ _ (by exact_mod_cast q₂.pos.ne'), Rat.num_div_den]
    rw [hq']; push_cast; ring
  have hq₂_eq : (q₂ : ℝ) = (m : ℝ) * (1 / (d : ℝ)) := by
    have hq' : q₂ = (m : ℚ) / (d : ℚ) := by
      dsimp only [m, d]; push_cast
      rw [hnum₂, mul_comm (q₂.num : ℚ) q₁.den,
        mul_div_mul_left _ _ (by exact_mod_cast q₁.pos.ne'), Rat.num_div_den]
    rw [hq']; push_cast; ring
  have hkm : k ≤ m := by
    have hle : ((k : ℝ) * (1 / (d : ℝ))) ≤ ((m : ℝ) * (1 / (d : ℝ))) := by
      rw [← hq₁_eq, ← hq₂_eq]; exact_mod_cast hq
    exact_mod_cast (mul_le_mul_iff_left₀ (one_div_pos.2 (Nat.cast_pos.2 hd_pos))).1 hle
  rw [hq₁_eq, hq₂_eq]
  exact heatRayleighForm_nat_mul_le (one_div_pos.2 (Nat.cast_pos.2 hd_pos)) hk_pos hkm v

/-- Antitonicity of `t ↦ heatRayleighForm t v` on `(0, ∞)`. -/
theorem heatRayleighForm_antitoneOn (v : Lp ℝ 2 (volume : Measure E)) :
    AntitoneOn (fun t ↦ heatRayleighForm t v) (Set.Ioi 0) := by
  intro τ hτ s hs hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have ha_ex (n : ℕ) : ∃ a : ℚ, max (τ / 2) (τ - 1 / ((n : ℝ) + 1)) < a ∧ (a : ℝ) < τ :=
    exists_rat_btwn (max_lt (half_lt_self hτ) (sub_lt_self τ (by positivity)))
  have hb_ex (n : ℕ) : ∃ b : ℚ, s < b ∧ (b : ℝ) < s + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (lt_add_of_pos_right s (by positivity))
  choose a ha using ha_ex
  choose b hb using hb_ex
  have ha_tend : Tendsto (fun n ↦ (a n : ℝ)) atTop (𝓝 τ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds (fun n ↦ (le_max_right _ _).trans (ha n).1.le) (fun n ↦ (ha n).2.le)
  have hb_tend : Tendsto (fun n ↦ (b n : ℝ)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hb n).1.le) (fun n ↦ (hb n).2.le)
  have hQ_a : Tendsto (fun n ↦ heatRayleighForm (a n : ℝ) v) atTop (𝓝 (heatRayleighForm τ v)) :=
    ((continuousOn_heatRayleighForm v).continuousAt (Ioi_mem_nhds hτ)).tendsto.comp ha_tend
  have hQ_b : Tendsto (fun n ↦ heatRayleighForm (b n : ℝ) v) atTop (𝓝 (heatRayleighForm s v)) :=
    ((continuousOn_heatRayleighForm v).continuousAt (Ioi_mem_nhds hs)).tendsto.comp hb_tend
  refine le_of_tendsto_of_tendsto' hQ_b hQ_a fun n ↦ ?_
  have ha_pos : 0 < a n := by
    exact_mod_cast lt_of_lt_of_le (half_pos hτ) ((le_max_left _ _).trans (ha n).1.le)
  have hab : a n ≤ b n := by
    exact_mod_cast ((ha n).2.trans hlt).trans (hb n).1 |>.le
  exact heatRayleighForm_rat_le ha_pos hab v

end HeatRayleighForm

section ConvexZeroTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def dilateAt (x₀ : E) (r : ℝ) (x : E) : E :=
  r • (x - x₀) + x₀

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_continuous (x₀ : E) (r : ℝ) : Continuous (dilateAt x₀ r) :=
  (continuous_const.smul (continuous_id.sub continuous_const)).add continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_hasFDerivAt (x₀ : E) (r : ℝ) (x : E) :
    HasFDerivAt (dilateAt x₀ r) (r • ContinuousLinearMap.id ℝ E) x :=
  (((hasFDerivAt_id x).sub_const x₀).const_smul r).add_const x₀

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_dilateAt (x₀ : E) (r : ℝ) (x : E) :
    fderiv ℝ (dilateAt x₀ r) x = r • ContinuousLinearMap.id ℝ E :=
  (dilateAt_hasFDerivAt x₀ r x).fderiv

omit [MeasurableSpace E] [BorelSpace E] in
private lemma adjoint_fderiv_dilateAt (x₀ : E) (r : ℝ) (x : E) :
    (fderiv ℝ (dilateAt x₀ r) x).adjoint = r • ContinuousLinearMap.id ℝ E := by
  rw [fderiv_dilateAt]
  exact ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ by
    simp [real_inner_smul_left, real_inner_smul_right]).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_injOn (x₀ : E) {r : ℝ} (hr : r ≠ 0) :
    Set.InjOn (dilateAt x₀ r) Set.univ := by
  intro x _ y _ hxy
  dsimp only [dilateAt] at hxy
  have hsub : r • (x - x₀) = r • (y - x₀) := add_right_cancel hxy
  exact sub_left_inj.1 ((smul_right_inj hr).1 hsub)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_fderiv_dilateAt_le (x₀ : E) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (x : E) :
    ‖fderiv ℝ (dilateAt x₀ r) x‖ ≤ 2 := by
  rw [fderiv_dilateAt, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 ContinuousLinearMap.norm_id_le).trans hr2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma one_le_abs_det_fderiv_dilateAt (x₀ : E) {r : ℝ} (hr1 : 1 ≤ r) (x : E) :
    1 ≤ |(fderiv ℝ (dilateAt x₀ r) x).det| := by
  rw [fderiv_dilateAt, ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one]
  have hr_pow : 1 ≤ r ^ Module.finrank ℝ E := one_le_pow₀ hr1
  rwa [abs_of_nonneg (zero_le_one.trans hr_pow)]

private lemma map_volume_dilateAt_le (x₀ : E) {r : ℝ} (hr1 : 1 ≤ r) :
    Measure.map (dilateAt x₀ r) (volume : Measure E) ≤ (1 : ℝ≥0∞) • (volume : Measure E) := by
  have h := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn
    (volume : Measure E) isOpen_univ
    (fun x _ ↦ (dilateAt_hasFDerivAt x₀ r x).differentiableAt.differentiableWithinAt)
    (dilateAt_injOn x₀ (by positivity)) (mapsTo_univ _ _) zero_lt_one
    (fun x _ ↦ one_le_abs_det_fderiv_dilateAt x₀ hr1 x)
  simpa only [Measure.restrict_univ, ENNReal.ofReal_one, inv_one] using h

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCompact_preimage_dilateAt_closure {Omega : Opens E}
    (hBdd : Bornology.IsBounded (Omega : Set E)) (x₀ : E) {r : ℝ} (hr : r ≠ 0) :
    IsCompact (dilateAt x₀ r ⁻¹' closure (Omega : Set E)) := by
  have hpre : dilateAt x₀ r ⁻¹' closure (Omega : Set E) =
      dilateAt x₀ r⁻¹ '' closure (Omega : Set E) := by
    ext x
    refine ⟨fun hx ↦ ⟨dilateAt x₀ r x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · simp only [dilateAt, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr, one_smul,
        sub_add_cancel]
    · rw [← hyx]
      change dilateAt x₀ r (dilateAt x₀ r⁻¹ y) ∈ closure (Omega : Set E)
      simpa only [dilateAt, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hr, one_smul,
        sub_add_cancel] using hy
  rw [hpre]
  exact hBdd.isCompact_closure.image (dilateAt_continuous x₀ r⁻¹)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma preimage_dilateAt_closure_subset {Omega : Opens E}
    (hConv : Convex ℝ (Omega : Set E)) {x₀ : E} (hx₀ : x₀ ∈ (Omega : Set E))
    {r : ℝ} (hr : 1 < r) :
    dilateAt x₀ r ⁻¹' closure (Omega : Set E) ⊆ (Omega : Set E) := by
  intro x hx
  have hx_eq : x = x₀ + r⁻¹ • (dilateAt x₀ r x - x₀) := by
    simp only [dilateAt, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (by positivity : r ≠ 0),
      one_smul, add_sub_cancel]
  have hr_mem : r⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.2 (zero_lt_one.trans hr), inv_lt_one_of_one_lt₀ hr⟩
  have hseg : x ∈ openSegment ℝ x₀ (dilateAt x₀ r x) := by
    rw [openSegment_eq_image']
    exact ⟨r⁻¹, hr_mem, hx_eq.symm⟩
  have hx₀_int : x₀ ∈ interior (Omega : Set E) := by
    rwa [Omega.isOpen.interior_eq]
  have hsub := hConv.openSegment_interior_closure_subset_interior hx₀_int hx
  rw [← Omega.isOpen.interior_eq]
  exact hsub hseg

private def clampOneTwo (r : ℝ) : ℝ :=
  min (max r 1) 2

private lemma one_le_clampOneTwo (r : ℝ) : 1 ≤ clampOneTwo r :=
  le_min (le_max_right r 1) (by norm_num)

private lemma clampOneTwo_le_two (r : ℝ) : clampOneTwo r ≤ 2 :=
  min_le_right _ _

private lemma clampOneTwo_eq_self {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) 2) :
    clampOneTwo r = r := by
  rw [clampOneTwo, max_eq_left hr.1.le, min_eq_left hr.2.le]

private lemma tendsto_clampOneTwo_nhdsGT :
    Tendsto clampOneTwo (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have hcont : Continuous clampOneTwo :=
    (continuous_id.max continuous_const).min continuous_const
  have h1 : clampOneTwo 1 = 1 := by norm_num [clampOneTwo]
  exact (h1 ▸ hcont.tendsto 1).mono_left nhdsWithin_le_nhds

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_clamp_diffOn (x₀ : E) (r : ℝ) :
    DifferentiableOn ℝ (dilateAt x₀ (clampOneTwo r)) Set.univ :=
  fun x _ ↦ (dilateAt_hasFDerivAt x₀ (clampOneTwo r) x).differentiableAt.differentiableWithinAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_clamp_injOn (x₀ : E) (r : ℝ) :
    Set.InjOn (dilateAt x₀ (clampOneTwo r)) Set.univ :=
  dilateAt_injOn x₀ (by linarith [one_le_clampOneTwo r])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_clamp_lip (x₀ : E) (r : ℝ) :
    ∀ x ∈ (Set.univ : Set E), ‖fderiv ℝ (dilateAt x₀ (clampOneTwo r)) x‖ ≤ 2 :=
  fun x _ ↦ norm_fderiv_dilateAt_le x₀
    (zero_le_one.trans (one_le_clampOneTwo r)) (clampOneTwo_le_two r) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dilateAt_clamp_det (x₀ : E) (r : ℝ) :
    ∀ x ∈ (Set.univ : Set E), 1 ≤ |(fderiv ℝ (dilateAt x₀ (clampOneTwo r)) x).det| :=
  fun x _ ↦ one_le_abs_det_fderiv_dilateAt x₀ (one_le_clampOneTwo r) x

private def dilateW1p (x₀ : E) (r : ℝ) :
    W1p volume (⊤ : Opens E) 2 →L[ℝ] W1p volume (⊤ : Opens E) 2 :=
  W1p.compL (dilateAt x₀ (clampOneTwo r)) (by norm_num) (dilateAt_clamp_diffOn x₀ r)
    (dilateAt_clamp_injOn x₀ r) (mapsTo_univ _ _) (L := 2) (dilateAt_clamp_lip x₀ r)
    (c := 1) zero_lt_one (dilateAt_clamp_det x₀ r)

private lemma dilateW1p_value_ae (x₀ : E) (r : ℝ) (u : W1p volume (⊤ : Opens E) 2) :
    W1p.value (dilateW1p x₀ r u) =ᵐ[volume]
      fun x ↦ W1p.value u (dilateAt x₀ (clampOneTwo r) x) := by
  have h := W1p.value_compL_ae (mu := (volume : Measure E)) (U := ⊤) (V := ⊤) (p := 2)
    (dilateAt x₀ (clampOneTwo r)) (by norm_num) (dilateAt_clamp_diffOn x₀ r)
    (dilateAt_clamp_injOn x₀ r) (mapsTo_univ _ _) (L := 2) (dilateAt_clamp_lip x₀ r)
    (c := 1) zero_lt_one (dilateAt_clamp_det x₀ r) u
  simpa only [dilateW1p, Opens.coe_top, Measure.restrict_univ] using h

private lemma dilateW1p_gradient_ae (x₀ : E) (r : ℝ) (u : W1p volume (⊤ : Opens E) 2) :
    W1p.gradient (dilateW1p x₀ r u) =ᵐ[volume]
      fun x ↦ clampOneTwo r • W1p.gradient u (dilateAt x₀ (clampOneTwo r) x) := by
  have h := W1p.gradient_compL_ae (mu := (volume : Measure E)) (U := ⊤) (V := ⊤) (p := 2)
    (dilateAt x₀ (clampOneTwo r)) (by norm_num) (dilateAt_clamp_diffOn x₀ r)
    (dilateAt_clamp_injOn x₀ r) (mapsTo_univ _ _) (L := 2) (dilateAt_clamp_lip x₀ r)
    (c := 1) zero_lt_one (dilateAt_clamp_det x₀ r) u
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [dilateW1p]
  rwa [adjoint_fderiv_dilateAt, smul_apply, ContinuousLinearMap.id_apply] at hx

private lemma norm_dilateW1p_le (x₀ : E) (r : ℝ) (u : W1p volume (⊤ : Opens E) 2) :
    ‖dilateW1p x₀ r u‖ ≤ 2 * ‖u‖ := by
  have h := W1p.norm_compL_le (mu := (volume : Measure E)) (U := ⊤) (V := ⊤) (p := 2)
    (dilateAt x₀ (clampOneTwo r)) (by norm_num) (dilateAt_clamp_diffOn x₀ r)
    (dilateAt_clamp_injOn x₀ r) (mapsTo_univ _ _) (L := 2) (dilateAt_clamp_lip x₀ r)
    (c := 1) zero_lt_one (dilateAt_clamp_det x₀ r) u
  have hconst : max (1 : ℝ) 2 * (1 : ℝ)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = 2 := by norm_num
  simpa only [dilateW1p, hconst] using h

private lemma restrictL_dilateW1p_mem_w1p0 {Omega : Opens E}
    (hConv : Convex ℝ (Omega : Set E)) (hBdd : Bornology.IsBounded (Omega : Set E))
    {x₀ : E} (hx₀ : x₀ ∈ (Omega : Set E)) {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) 2)
    {u : W1p volume (⊤ : Opens E) 2}
    (hZero : ∀ᵐ x ∂volume, x ∉ (Omega : Set E) → W1p.value u x = 0) :
    W1p.restrictL le_top (dilateW1p x₀ r u) ∈ w1p0Submodule volume Omega 2 := by
  let K := dilateAt x₀ r ⁻¹' closure (Omega : Set E)
  have hK_cpt : IsCompact K := isCompact_preimage_dilateAt_closure hBdd x₀ (by linarith [hr.1])
  have hK_sub : K ⊆ (Omega : Set E) := preimage_dilateAt_closure_subset hConv hx₀ hr.1
  have hval_comp :
      W1p.value (dilateW1p x₀ r u) =ᵐ[volume] fun x ↦ W1p.value u (dilateAt x₀ r x) := by
    simpa only [clampOneTwo_eq_self hr] using dilateW1p_value_ae x₀ r u
  have hmap_ac : Measure.map (dilateAt x₀ r) (volume : Measure E) ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul (map_volume_dilateAt_le x₀ hr.1.le)
  have hzero_comp : ∀ᵐ x ∂volume, x ∉ K → W1p.value u (dilateAt x₀ r x) = 0 := by
    have h := ae_comp_of_map_absolutelyContinuous
      (dilateAt_continuous x₀ r).aemeasurable hmap_ac hZero
    filter_upwards [h] with x hx hnx
    exact hx fun hmem ↦ hnx (subset_closure hmem)
  have hzero_rest : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      x ∉ K → W1p.value (W1p.restrictL (U := Omega) le_top (dilateW1p x₀ r u)) x = 0 := by
    have h1 := W1p.value_restrictL_ae (U := Omega) (Omega := ⊤) le_top (dilateW1p x₀ r u)
    have h2 := ae_restrict_of_ae (μ := (volume : Measure E)) (s := (Omega : Set E)) hval_comp
    have h3 := ae_restrict_of_ae (μ := (volume : Measure E)) (s := (Omega : Set E)) hzero_comp
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hnx
    rw [hx1, hx2, hx3 hnx]
  exact W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hK_cpt hK_sub hzero_rest

omit [MeasurableSpace E] [BorelSpace E] in
private lemma testFunction_and_gradient_zero_outside_closedBall (x₀ : E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ R : ℝ, ∀ y : E, y ∉ closedBall x₀ R → (φ : E → ℝ) y = 0 ∧ ∇ (φ : E → ℝ) y = 0 := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall x₀
  refine ⟨R, fun y hy ↦ ?_⟩
  have hev : (φ : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
    exact image_eq_zero_of_notMem_tsupport fun hzt ↦ hz (hR hzt)
  have hfderiv : fderiv ℝ (φ : E → ℝ) y = 0 :=
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv
  exact ⟨hev.eq_of_nhds, by simp only [gradient, hfderiv, map_zero]⟩

private lemma tendsto_eLpNorm_dilate_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : E) (R : ℝ) (g : E → F) (hcont : Continuous g)
    (hzero : ∀ y : E, y ∉ closedBall x₀ R → g y = 0) (s : ℝ → ℝ)
    (hs_tend : Tendsto s (𝓝[>] 1) (𝓝 1)) (hs_bound : ∀ r : ℝ, |s r| ≤ 2) :
    Tendsto (fun r ↦ eLpNorm
      ((fun x ↦ s r • g (dilateAt x₀ (clampOneTwo r) x)) - g) 2 (volume : Measure E))
      (𝓝[>] 1) (𝓝 0) := by
  have hB_cpt : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  have : IsFiniteMeasure (volume.restrict (closedBall x₀ R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hB_cpt.measure_lt_top⟩
  let bound : E → ℝ := (closedBall x₀ R).indicator (fun _ ↦ 1)
  have hbound_mem : MemLp bound 2 (volume : Measure E) :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 (memLp_const 1)
  obtain ⟨M, hM⟩ := hB_cpt.exists_bound_of_continuousOn hcont.continuousOn
  have hM_all (y : E) : ‖g y‖ ≤ max M 0 := by
    by_cases hy : y ∈ closedBall x₀ R
    · exact (hM y hy).trans (le_max_left M 0)
    · rw [hzero y hy, norm_zero]; exact le_max_right M 0
  have hdil_out : ∀ r : ℝ, ∀ x : E, x ∉ closedBall x₀ R →
      dilateAt x₀ (clampOneTwo r) x ∉ closedBall x₀ R := by
    intro r x hx hmem
    apply hx
    rw [mem_closedBall] at hmem ⊢
    have hr1 : 1 ≤ clampOneTwo r := one_le_clampOneTwo r
    have hdist : dist (dilateAt x₀ (clampOneTwo r) x) x₀ = clampOneTwo r * dist x x₀ := by
      simp only [dilateAt, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hr1)]
    exact (le_mul_of_one_le_left dist_nonneg hr1).trans (hdist ▸ hmem)
  have htend (x : E) : Tendsto (fun r ↦ dilateAt x₀ (clampOneTwo r) x) (𝓝[>] 1) (𝓝 x) := by
    have h1 : dilateAt x₀ 1 x = x := by simp [dilateAt]
    have hc : Continuous fun t : ℝ ↦ dilateAt x₀ t x :=
      (continuous_id.smul continuous_const).add continuous_const
    simpa only [Function.comp_def, h1] using (hc.tendsto 1).comp tendsto_clampOneTwo_nhdsGT
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
    (Eventually.of_forall fun r ↦ (continuous_const.smul
      (hcont.comp (dilateAt_continuous x₀ (clampOneTwo r)))).aestronglyMeasurable)
    hbound_mem (C := (3 * max M 0).toNNReal)
    (Eventually.of_forall fun r ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ by
      simpa only [Function.comp_def, one_smul] using
        hs_tend.smul ((hcont.tendsto x).comp (htend x)))
  by_cases hx : x ∈ closedBall x₀ R
  · have hsmul : ‖s r • g (dilateAt x₀ (clampOneTwo r) x)‖ ≤ 2 * max M 0 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hs_bound r) (hM_all _) (norm_nonneg _) (by norm_num)
    have hnorm : ‖s r • g (dilateAt x₀ (clampOneTwo r) x) - g x‖ ≤ 3 * max M 0 :=
      (norm_sub_le _ _).trans <| by linarith [hsmul, hM_all x]
    have hbx : ‖bound x‖ₑ = 1 := by simp [bound, hx]
    rw [hbx, mul_one, ← ofReal_norm, ENNReal.ofNNReal_toNNReal]
    exact ENNReal.ofReal_le_ofReal hnorm
  · rw [hzero _ (hdil_out r x hx), hzero _ hx, smul_zero, sub_self, eNorm_zero]
    exact bot_le

private lemma tendsto_dilateW1p_testFunction (x₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun r ↦ dilateW1p x₀ r (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
      (𝓝[>] (1 : ℝ)) (𝓝 (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let u := W1p.ofTestFunctionₗ volume ⊤ 2 φ
  rw [W1p.tendsto_iff_value_gradient]
  obtain ⟨R, hR_zero⟩ := testFunction_and_gradient_zero_outside_closedBall x₀ φ
  have hmap_ac (r : ℝ) :
      Measure.map (dilateAt x₀ (clampOneTwo r)) (volume : Measure E) ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul (map_volume_dilateAt_le x₀ (one_le_clampOneTwo r))
  have hval : Tendsto (fun r ↦ W1p.value (dilateW1p x₀ r u)) (𝓝[>] 1) (𝓝 (W1p.value u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    simp only [Opens.coe_top, Measure.restrict_univ]
    have heq (r : ℝ) :
        eLpNorm (⇑(W1p.value (dilateW1p x₀ r u)) - ⇑(W1p.value u)) 2 (volume : Measure E) =
          eLpNorm ((fun x ↦ (1 : ℝ) • (φ : E → ℝ) (dilateAt x₀ (clampOneTwo r) x)) - ⇑φ)
            2 volume := by
      refine eLpNorm_congr_ae ?_
      have h2 := ae_comp_of_map_absolutelyContinuous
        (dilateAt_continuous x₀ (clampOneTwo r)).aemeasurable (hmap_ac r)
        (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) φ)
      have h3 := W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) φ
      filter_upwards [dilateW1p_value_ae x₀ r u, h2, h3] with x hx1 hx2 hx3
      simp only [Pi.sub_apply, one_smul]
      rw [hx1, hx2, hx3]
    simp_rw [heq]
    exact tendsto_eLpNorm_dilate_sub x₀ R (φ : E → ℝ) φ.continuous (fun y hy ↦ (hR_zero y hy).1)
      (fun _ ↦ 1) tendsto_const_nhds (fun _ ↦ by norm_num)
  have hgrad :
      Tendsto (fun r ↦ W1p.gradient (dilateW1p x₀ r u)) (𝓝[>] 1) (𝓝 (W1p.gradient u)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hcont_grad : Continuous fun y : E ↦ ∇ (φ : E → ℝ) y :=
      TauCeti.continuous_gradient_testFunction φ
    have heq (r : ℝ) :
        eLpNorm (⇑(W1p.gradient (dilateW1p x₀ r u)) - ⇑(W1p.gradient u)) 2 (volume : Measure E) =
          eLpNorm ((fun x ↦ clampOneTwo r • ∇ (φ : E → ℝ) (dilateAt x₀ (clampOneTwo r) x)) -
            fun x ↦ ∇ (φ : E → ℝ) x) 2 volume := by
      refine eLpNorm_congr_ae ?_
      have h2 := ae_comp_of_map_absolutelyContinuous
        (dilateAt_continuous x₀ (clampOneTwo r)).aemeasurable (hmap_ac r)
        (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) φ)
      have h3 := W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure E)) (p := 2) φ
      filter_upwards [dilateW1p_gradient_ae x₀ r u, h2, h3] with x hx1 hx2 hx3
      simp only [Pi.sub_apply]
      rw [hx1, hx2, hx3]
    simp_rw [heq]
    exact tendsto_eLpNorm_dilate_sub x₀ R (fun y ↦ ∇ (φ : E → ℝ) y) hcont_grad
      (fun y hy ↦ (hR_zero y hy).2) clampOneTwo tendsto_clampOneTwo_nhdsGT fun r ↦ by
        rw [abs_of_nonneg (zero_le_one.trans (one_le_clampOneTwo r))]; exact clampOneTwo_le_two r
  exact ⟨hval, hgrad⟩

private lemma tendsto_dilateW1p (x₀ : E) (u : W1p volume (⊤ : Opens E) 2) :
    Tendsto (fun r ↦ dilateW1p x₀ r u) (𝓝[>] (1 : ℝ)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
    (by norm_num)
  have hu_mem : u ∈ closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2)) := by
    rw [hdense.closure_range]; trivial
  obtain ⟨v, ⟨φ, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 hu_mem (ε / 6) (by positivity)
  let u₀ := W1p.ofTestFunctionₗ (volume : Measure E) ⊤ 2 φ
  have hv_tend : ∀ᶠ r in 𝓝[>] (1 : ℝ), dist (dilateW1p x₀ r u₀) u₀ < ε / 2 :=
    Metric.tendsto_nhds.1 (tendsto_dilateW1p_testFunction x₀ φ) (ε / 2) (by positivity)
  filter_upwards [hv_tend] with r hr
  rw [dist_eq_norm] at hv hr ⊢
  have hsplit : dilateW1p x₀ r u - u =
      dilateW1p x₀ r (u - u₀) + (dilateW1p x₀ r u₀ - u₀) + (u₀ - u) := by
    rw [map_sub]; abel
  have htri : ‖dilateW1p x₀ r u - u‖ ≤
      ‖dilateW1p x₀ r (u - u₀)‖ + ‖dilateW1p x₀ r u₀ - u₀‖ + ‖u₀ - u‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hnorm_sub : ‖u₀ - u‖ = ‖u - u₀‖ := norm_sub_rev _ _
  linarith [norm_dilateW1p_le x₀ r (u - u₀), hnorm_sub]

/-- **Convex-domain zero-trace theorem**: if `Ω ⊆ E` is a nonempty bounded convex open set and
`u ∈ W^{1,2}(E)` vanishes almost everywhere outside `Ω`, then the restriction of `u` to `Ω` lies
in `W^{1,2}_0(Ω)`. -/
theorem mem_w1p0Submodule_of_convex_zero_outside {Omega : Opens E}
    (hConv : Convex ℝ (Omega : Set E)) (hNe : (Omega : Set E).Nonempty)
    (hBdd : Bornology.IsBounded (Omega : Set E)) {u : W1p volume (⊤ : Opens E) 2}
    (hZero : ∀ᵐ x ∂volume, x ∉ (Omega : Set E) → W1p.value u x = 0) :
    W1p.restrictL le_top u ∈ w1p0Submodule volume Omega 2 := by
  obtain ⟨x₀, hx₀⟩ := hNe
  have htend :
      Tendsto (fun r ↦ W1p.restrictL le_top (dilateW1p x₀ r u))
        (𝓝[>] (1 : ℝ)) (𝓝 (W1p.restrictL le_top u)) :=
    ((W1p.restrictL (mu := (volume : Measure E)) (p := 2) (le_top : Omega ≤ ⊤)).continuous.tendsto
      u).comp (tendsto_dilateW1p x₀ u)
  have hIoo : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨2, one_lt_two, Subset.rfl⟩
  have hmem : ∀ᶠ r in 𝓝[>] (1 : ℝ),
      W1p.restrictL le_top (dilateW1p x₀ r u) ∈ w1p0Submodule volume Omega 2 := by
    filter_upwards [hIoo] with r hr
    exact restrictL_dilateW1p_mem_w1p0 hConv hBdd hx₀ hr hZero
  exact (w1p0Submodule volume Omega 2).isClosed.mem_of_tendsto htend hmem

end ConvexZeroTrace

end Spectral

end
