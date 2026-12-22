module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Kirchheim's Normed Ball Hausdorff Measure and Metric Differentiability

This module formalizes Bernd Kirchheim's normed ball Hausdorff measure formula, metric
differentiability theory, and nullity of the degenerate metric-derivative locus (Kirchheim 1994,
Lemma 6, Theorem 2, and Lemma 7):

1. **Normed isodiametric inequality and intrinsic ball Hausdorff measure**: In any
   finite-dimensional real normed space `E` of dimension `n = Module.finrank ℝ E`, transporting
   Euclidean Lebesgue measure via a continuous linear equivalence and applying Brunn–Minkowski to
   `(1 / 2) • closure s + (-1 / 2) • closure s` proves `μ s ≤ μ (closedBall x (diam s / 2))`,
   identifies `μH[n]` as `(2 ^ n * (μ (closedBall 0 1))⁻¹) • μ`, and yields Kirchheim's ball
   formula `μH[n] (closedBall x r) = (2 * r) ^ n`, together with a positive-definite `Seminorm`
   API for equipping `ℝ^n` with arbitrary norms.
2. **Metric differentiability and Kirchheim's metric Rademacher theorem**: Defines
   `HasMetricDerivAt`, `MetricDifferentiableAt`, and `metricDeriv`, proves slope uniqueness,
   Lipschitz seminorm bounds, and Fréchet compatibility, and establishes
   `LipschitzWith.ae_metricDifferentiableAt` for every Lipschitz map `f : E → X` into an arbitrary
   pseudometric space via Kuratowski coordinates, Rademacher's theorem, and Lebesgue points.
3. **Nullity of the degenerate metric-derivative image**: Establishes
   `LipschitzWith.hausdorffMeasure_image_singular_eq_zero`, proving that the locus where
   `metricDeriv f x` exists with nontrivial kernel maps to a `μH[n]`-null set.

## Main declarations

- `MeasureTheory.Measure.addHaar_le_addHaar_closedBall_diam_div_two_normed`,
  `MeasureTheory.Measure.hausdorffMeasure_eq_mul_addHaar_normed`,
  `MeasureTheory.Measure.hausdorffMeasure_closedBall_normed`,
  `Seminorm.hausdorffMeasure_closedBall_euclidean`.
- `HasMetricDerivAt`, `MetricDifferentiableAt`, `metricDeriv`,
  `HasMetricDerivAt.tendsto_slope`, `HasMetricDerivAt.unique`, `HasFDerivAt.hasMetricDerivAt`,
  `exists_lipschitzWith_metricDifferentiableAt_and_not`,
  `LipschitzWith.ae_metricDifferentiableAt`,
  `LipschitzWith.hausdorffMeasure_image_singular_eq_zero`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric MeasureTheory Measure Set Module
open scoped ENNReal NNReal Topology Pointwise

/-! ### 1. Normed Isodiametric Inequality and Intrinsic Ball Hausdorff Measure -/

namespace MeasureTheory.Measure
section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Normed isodiametric inequality** (Kirchheim 1994, Lemma 6): in any finite-dimensional real
normed space `E`, every bounded subset `s ⊆ E` has additive Haar outer measure at most that of a
closed ball of radius `diam s / 2`. -/
theorem addHaar_le_addHaar_closedBall_diam_div_two_normed (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : Bornology.IsBounded s) (x : E) :
    μ s ≤ μ (closedBall x (diam s / 2)) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hr : 0 ≤ diam s / 2 := by positivity
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    exact measure_mono fun y _ ↦ by simp [Subsingleton.elim y x, hr]
  let n := finrank ℝ E
  let F := EuclideanSpace ℝ (Fin n)
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofFinrankEq E F (by simp [n, F])).toContinuousLinearEquiv
  let eA : E ≃ₜ+ F := e.toContinuousAddEquiv
  let eM : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have hmap_apply (t : Set E) : (μ.map eA) (e '' t) = μ t := by
    change (μ.map eM) (eM '' t) = μ t
    rw [MeasurableEquiv.map_apply, MeasurableEquiv.preimage_image]
  suffices hvol : volume (e '' s) ≤ volume (e '' closedBall x (diam s / 2)) by
    have hhaar := (addHaar_apply_le_addHaar_apply_iff (μ.map eA) volume).2 hvol
    rwa [hmap_apply, hmap_apply] at hhaar
  let K : Set F := e '' closure s
  have hKm : NullMeasurableSet K volume :=
    (e.toHomeomorph.isClosed_image.2 isClosed_closure).measurableSet.nullMeasurableSet
  have hKne : K.Nonempty := hne.closure.image e
  have hfn : finrank ℝ F ≠ 0 := by simpa [F, n] using hn
  have hp : 0 < (finrank ℝ F : ℝ)⁻¹ := by positivity
  have hBM := TauCeti.volume_rpow_add_volume_rpow_le hfn (hKne.smul_set (a := (1 / 2 : ℝ)))
    (hKne.smul_set (a :=
      -(1 / 2 : ℝ))) (MeasureTheory.NullMeasurableSet.const_smul hKm (-(1 / 2 : ℝ)))
  have hhalf : |(1 / 2 : ℝ)| + |-(1 / 2 : ℝ)| = 1 := by norm_num
  rw [TauCeti.volume_smul_rpow hfn, TauCeti.volume_smul_rpow hfn, ← add_mul,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), hhalf, ENNReal.ofReal_one,
    one_mul] at hBM
  have hsubE := TauCeti.half_smul_add_neg_half_smul_subset_closedBall_diam_div_two hs.closure
  rw [diam_closure] at hsubE
  have hsubF : (1 / 2 : ℝ) • K + (-(1 / 2 : ℝ)) • K ⊆ e '' closedBall (0 : E) (diam s / 2) := by
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, _, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • u + (-(1 / 2 : ℝ)) • v,
      hsubE (add_mem_add (smul_mem_smul_set hu) (smul_mem_smul_set hv)), ?_⟩
    simp [map_add, map_smul]
  have htrans : volume (e '' closedBall (0 : E) (diam s / 2)) =
      volume (e '' closedBall x (diam s / 2)) := by
    have himg : e '' closedBall x (diam s / 2) = (e x + ·) '' (e '' closedBall 0 (diam s / 2)) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨e (y - x), ⟨y - x, ?_, rfl⟩, by simp [map_sub]⟩
        simpa [mem_closedBall, dist_eq_norm] using hy
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨x + w, ?_, by simp [map_add]⟩
        simpa [mem_closedBall, dist_eq_norm] using hw
    rw [himg, image_add_left, measure_preimage_add]
  have hroot : volume (e '' s) ^ (finrank ℝ F : ℝ)⁻¹ ≤
      volume (e '' closedBall x (diam s / 2)) ^ (finrank ℝ F : ℝ)⁻¹ :=
    calc volume (e '' s) ^ (finrank ℝ F : ℝ)⁻¹
        ≤ volume K ^ (finrank ℝ F : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow (measure_mono (image_mono subset_closure)) hp.le
      _ ≤ volume ((1 / 2 : ℝ) • K + (-(1 / 2 : ℝ)) • K) ^ (finrank ℝ F : ℝ)⁻¹ := hBM
      _ ≤ volume (e '' closedBall (0 : E) (diam s / 2)) ^ (finrank ℝ F : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow (measure_mono hsubF) hp.le
      _ = volume (e '' closedBall x (diam s / 2)) ^ (finrank ℝ F : ℝ)⁻¹ := by rw [htrans]
  exact (ENNReal.rpow_le_rpow_iff hp).1 hroot

/-- Haar scaling of closed balls in any finite-dimensional real normed space `E` (including
dimension `0`): `μ (closedBall x r) = r ^ finrank ℝ E * μ (closedBall 0 1)` for `0 ≤ r`. -/
theorem addHaar_closedBall_eq_mul_closedBall_unit (μ : Measure E) [μ.IsAddHaarMeasure] (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    μ (closedBall x r) = ENNReal.ofReal r ^ finrank ℝ E * μ (closedBall (0 : E) 1) := by
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    rw [hn, pow_zero, one_mul]
    exact congrArg μ (Set.ext fun y ↦ by
      simp [mem_closedBall, Subsingleton.elim x 0, Subsingleton.elim y 0, hr])
  · rw [Measure.addHaar_closedBall μ x hr, Measure.addHaar_closedBall μ 0 zero_le_one,
      one_pow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_pow hr]

/-- Extended normed isodiametric inequality without boundedness hypothesis: for any `s : Set E`,
`μ s ≤ (ediam s / 2) ^ finrank ℝ E * μ (closedBall 0 1)`. -/
theorem addHaar_le_ediam_div_two_pow_mul_addHaar_closedBall_normed (μ : Measure E)
    [μ.IsAddHaarMeasure] (s : Set E) :
    μ s ≤ (ediam s / 2) ^ finrank ℝ E * μ (closedBall (0 : E) 1) := by
  by_cases hs : Bornology.IsBounded s
  · rw [← ENNReal.ofReal_toReal hs.ediam_ne_top, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos two_pos, ← Metric.diam,
      ← addHaar_closedBall_eq_mul_closedBall_unit μ 0 (by positivity)]
    exact addHaar_le_addHaar_closedBall_diam_div_two_normed μ hs 0
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    rw [hn, pow_zero, one_mul]
    exact measure_mono fun y _ ↦ by simp [Subsingleton.elim y 0]
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  rw [ediam_of_unbounded hs, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top,
    ENNReal.top_pow hn, ENNReal.top_mul (measure_closedBall_pos μ 0 one_pos).ne']
  exact le_top

/-- **Hausdorff measure representation in finite-dimensional normed spaces** (Kirchheim 1994,
Lemma 6): raw Hausdorff measure `μH[finrank ℝ E]` equals
`(2 ^ finrank ℝ E * (μ (closedBall 0 1))⁻¹) • μ` for every additive Haar measure `μ` on `E`. -/
theorem hausdorffMeasure_eq_smul_addHaar_normed (μ : Measure E) [μ.IsAddHaarMeasure] :
    (μH[(finrank ℝ E : ℝ)] : Measure E) =
      ((2 : ℝ≥0∞) ^ finrank ℝ E * (μ (closedBall (0 : E) 1))⁻¹) • μ := by
  set n := finrank ℝ E
  set u := μ (closedBall (0 : E) 1)
  have hu0 : u ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hutop : u ≠ ∞ := measure_closedBall_lt_top.ne
  set c : ℝ≥0∞ := u / (2 : ℝ≥0∞) ^ n
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.2 ⟨hu0, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩
  have hctop : c ≠ ∞ := ENNReal.div_ne_top hutop (pow_ne_zero n two_ne_zero)
  have hcmul : ((2 : ℝ≥0∞) ^ n * u⁻¹) * c = 1 := by
    simp only [c]
    rw [mul_comm, ← mul_assoc, ENNReal.div_mul_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), ENNReal.mul_inv_cancel hu0 hutop]
  suffices hμ : μ = c • (μH[(n : ℝ)] : Measure E) by ext s; rw [hμ, smul_smul, hcmul, one_smul]
  refine le_antisymm (Measure.le_iff'.2 fun s ↦ ?_) (Measure.le_iff'.2 fun s ↦ ?_)
  · have hle : c⁻¹ • μ ≤ μH[(n : ℝ)] := le_hausdorffMeasure (n : ℝ) _ 1 one_pos fun t _ ↦ by
      rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc0 hctop, ENNReal.rpow_natCast]
      refine (addHaar_le_ediam_div_two_pow_mul_addHaar_closedBall_normed μ t).trans_eq ?_
      simp only [c, u, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
    rw [_root_.smul_apply, smul_eq_mul, ← ENNReal.inv_mul_le_iff hc0 hctop]; simpa using hle s
  · rw [_root_.smul_apply, smul_eq_mul]
    refine mul_hausdorffMeasure_le_measure μ fun x _ ↦
      (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_).frequently
    rw [addHaar_closedBall_eq_mul_closedBall_unit μ x hr.le, ENNReal.rpow_natCast,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_pow]
    exact le_of_eq (by
      simp only [c]
      rw [← mul_assoc, ENNReal.div_mul_cancel (pow_ne_zero n two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_comm])

/-- Set evaluation form of `hausdorffMeasure_eq_smul_addHaar_normed`. -/
theorem hausdorffMeasure_eq_mul_addHaar_normed (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    μH[(finrank ℝ E : ℝ)] s = (2 : ℝ≥0∞) ^ finrank ℝ E * (μ (closedBall (0 : E) 1))⁻¹ * μ s := by
  rw [hausdorffMeasure_eq_smul_addHaar_normed μ, _root_.smul_apply, smul_eq_mul]

/-- **Kirchheim's ball Hausdorff measure theorem** (Kirchheim 1994, Lemma 6): in any
finite-dimensional real normed space `E`, every closed ball of radius `r ≥ 0` has raw Hausdorff
measure `(2 * r) ^ finrank ℝ E`. -/
theorem hausdorffMeasure_closedBall_normed (x : E) {r : ℝ} (hr : 0 ≤ r) :
    μH[(finrank ℝ E : ℝ)] (closedBall x r) = (2 * ENNReal.ofReal r) ^ finrank ℝ E := by
  let μ := Measure.addHaar (G := E)
  have hu0 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hutop : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  rw [hausdorffMeasure_eq_mul_addHaar_normed μ, addHaar_closedBall_eq_mul_closedBall_unit μ x hr,
    mul_pow, mul_assoc ((2 : ℝ≥0∞) ^ finrank ℝ E), mul_comm (μ (closedBall 0 1))⁻¹,
    mul_assoc, ENNReal.mul_inv_cancel hu0 hutop, mul_one]

/-- Open balls of positive radius in any finite-dimensional real normed space have raw Hausdorff
measure `(2 * r) ^ finrank ℝ E`. -/
theorem hausdorffMeasure_ball_normed (x : E) {r : ℝ} (hr : 0 < r) :
    μH[(finrank ℝ E : ℝ)] (ball x r) = (2 * ENNReal.ofReal r) ^ finrank ℝ E := by
  let μ := Measure.addHaar (G := E)
  rw [hausdorffMeasure_eq_mul_addHaar_normed μ,
    measure_congr (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne').symm,
    ← hausdorffMeasure_eq_mul_addHaar_normed μ, hausdorffMeasure_closedBall_normed x hr.le]

/-- In a nontrivial finite-dimensional real normed space, `μH[finrank ℝ E] (ball x r) = (2 * r) ^ n`
for all `r ≥ 0` (including `r = 0`). -/
theorem hausdorffMeasure_ball_normed_of_nontrivial [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    μH[(finrank ℝ E : ℝ)] (ball x r) = (2 * ENNReal.ofReal r) ^ finrank ℝ E := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [(finrank_pos_iff.2 inferInstance).ne']
  · exact hausdorffMeasure_ball_normed x hpos

/-- Concrete witness on `ℓ_∞^n`: the closed unit ball has Hausdorff measure `2 ^ n`. -/
theorem hausdorffMeasure_closedBall_pi_unit (n : ℕ) :
    μH[(n : ℝ)] (closedBall (0 : Fin n → ℝ) 1) = (2 : ℝ≥0∞) ^ n := by
  simpa [Module.finrank_fin_fun] using
    hausdorffMeasure_closedBall_normed (0 : Fin n → ℝ) zero_le_one

/-- Concrete witness on `ℓ_1^n`: the closed unit cross-polytope has Hausdorff measure `2 ^ n`. -/
theorem hausdorffMeasure_closedBall_piLp_one_unit (n : ℕ) :
    μH[(n : ℝ)] (closedBall (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) 1) = (2 : ℝ≥0∞) ^ n := by
  have hfin : finrank ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) = n := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)), Module.finrank_fin_fun]
  simpa [hfin] using hausdorffMeasure_closedBall_normed (0 : PiLp 1 (fun _ : Fin n ↦ ℝ)) zero_le_one

protected lemma ae_tendsto_hausdorffMeasure_inter_closedBall_div_normed (μ : Measure E)
    [μ.IsAddHaarMeasure] (H : Set E) :
    ∀ᵐ u ∂μ, u ∈ H → Tendsto (fun r ↦ μH[(finrank ℝ E : ℝ)] (H ∩ closedBall u r) /
      (2 * ENNReal.ofReal r) ^ finrank ℝ E) (𝓝[>] 0) (𝓝 1) := by
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ finrank ℝ E * (μ (closedBall (0 : E) 1))⁻¹
  have hu0 : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hutop : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (ENNReal.inv_ne_zero.2 hutop)
  have hctop : c ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 hu0)
  filter_upwards [ae_imp_of_ae_restrict
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := μ) H 1)] with u hu huH
  have htend := hu huH (fun _ ↦ u) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      rw [one_mul]; exact mem_closedBall_self hr.le)
  refine htend.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_)
  dsimp only [id]
  rw [← hausdorffMeasure_closedBall_normed u hr.le,
    hausdorffMeasure_eq_mul_addHaar_normed μ (H ∩ closedBall u r),
    hausdorffMeasure_eq_mul_addHaar_normed μ (closedBall u r)]
  exact (ENNReal.mul_div_mul_left _ _ hc0 hctop).symm

omit [FiniteDimensional ℝ E] in
protected lemma hausdorffMeasure_image_le_of_norm_sub_le_dist {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {g : X → E} {s : Set X} {K : ℝ≥0}
    (hg : ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ K * dist x y) :
    μH[(finrank ℝ E : ℝ)] (g '' s) ≤
      (K : ℝ≥0∞) ^ finrank ℝ E * μH[(finrank ℝ E : ℝ)] s := by
  have hlip : LipschitzOnWith K g s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm]; exact hg x hx y hy
  simpa [ENNReal.rpow_natCast] using
    hlip.hausdorffMeasure_image_le (Nat.cast_nonneg (finrank ℝ E))
end NormedSpace
end MeasureTheory.Measure

namespace Seminorm
section PositiveDefinite
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A positive-definite real seminorm on `E` induces an additive group norm on `E`. -/
def toAddGroupNorm (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) : AddGroupNorm E :=
  { N.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hN }

/-- Evaluation of `Seminorm.toAddGroupNorm`. -/
@[simp] theorem toAddGroupNorm_apply (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) (v : E) :
    N.toAddGroupNorm hN v = N v := rfl

/-- The `NormedAddCommGroup` structure induced by a positive-definite real seminorm `N`. -/
@[instance_reducible]
def toNormedAddCommGroup (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) :
    NormedAddCommGroup E :=
  (N.toAddGroupNorm hN).toNormedAddCommGroup

/-- Distance in `N.toNormedAddCommGroup hN` equals `N (x - y)`. -/
theorem dist_toNormedAddCommGroup_eq (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) (x y : E) :
    @dist E (N.toNormedAddCommGroup hN).toPseudoMetricSpace.toDist x y = N (x - y) := by
  change N (-x + y) = N (x - y)
  rw [show -x + y = -(x - y) by abel, map_neg_eq_map]

private lemma closedBall_eq_metricClosedBall (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0)
    (x : E) (r : ℝ) :
    N.closedBall x r =
      @Metric.closedBall E (N.toNormedAddCommGroup hN).toPseudoMetricSpace x r := by
  ext y
  rw [Seminorm.mem_closedBall,
    @Metric.mem_closedBall E (N.toNormedAddCommGroup hN).toPseudoMetricSpace,
    dist_toNormedAddCommGroup_eq]

/-- The `NormedSpace ℝ E` structure induced by a positive-definite real seminorm `N`. -/
@[instance_reducible]
def toNormedSpace (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) :
    @NormedSpace ℝ E _ (N.toNormedAddCommGroup hN).toSeminormedAddCommGroup :=
  let _ := N.toNormedAddCommGroup hN
  { norm_smul_le := fun c v ↦ by
      change N (c • v) ≤ ‖c‖ * N v
      exact (map_smul_eq_mul N c v).le }

end PositiveDefinite

section FiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma map_finset_sum_le {F : Type*} [AddCommGroup F] [Module ℝ F] (N : Seminorm ℝ F)
    {ι : Type*} (s : Finset ι) (g : ι → F) : N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
protected lemma abs_apply_sub_apply_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    (N : Seminorm ℝ F) (x y : F) : |N x - N y| ≤ N (x - y) := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := map_add_le_add N (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at h; linarith
  · have h := map_add_le_add N (x - y) y
    rw [sub_add_cancel] at h; linarith

/-- Every real seminorm on a finite-dimensional normed space is bounded by a positive multiple of
the ambient norm. -/
theorem exists_le_mul_norm (N : Seminorm ℝ E) : ∃ C > 0, ∀ v : E, N v ≤ C * ‖v‖ := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := b.equivFun.toContinuousLinearEquiv
  let eL : E →L[ℝ] (Fin (finrank ℝ E) → ℝ) := e.toContinuousLinearMap
  let C : ℝ := (∑ i, ‖eL‖ * N (b i)) + 1
  refine ⟨C, by positivity, fun v ↦ ?_⟩
  have hv : v = ∑ i, eL v i • b i := (b.sum_repr v).symm
  calc N v = N (∑ i, eL v i • b i) := congrArg N hv
    _ ≤ ∑ i, N (eL v i • b i) := map_finset_sum_le N _ _
    _ = ∑ i, |eL v i| * N (b i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, (‖eL‖ * ‖v‖) * N (b i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          ((norm_le_pi_norm (eL v) i).trans (eL.le_opNorm v)) (apply_nonneg N _)
    _ = (∑ i, ‖eL‖ * N (b i)) * ‖v‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg v)

/-- Every positive-definite seminorm on a finite-dimensional real normed space is two-sidedly
equivalent to the ambient norm. -/
theorem exists_pos_mul_norm_le (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : E, c * ‖v‖ ≤ N v ∧ N v ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hup⟩ := N.exists_le_mul_norm
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    exact ⟨1, C, one_pos, hC, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have hcomp : IsCompact (sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨v₀, hv₀S, hv₀min⟩ :=
    hcomp.exists_isMinOn hne N.continuous_of_finiteDimensional.continuousOn
  have hv₀pos : 0 < N v₀ := lt_of_le_of_ne (apply_nonneg N v₀) fun h0 ↦ by
    have hv0 : v₀ = 0 := hN v₀ h0.symm
    simpa [hv0] using mem_sphere_zero_iff_norm.1 hv₀S
  refine ⟨N v₀, C, hv₀pos, hC, fun v ↦ ⟨?_, hup v⟩⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvpos.le),
      inv_mul_cancel₀ hvpos.ne']
  have hmin : N v₀ ≤ N (‖v‖⁻¹ • v) := hv₀min hmem
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hvpos.le)] at hmin
  linarith [(le_inv_mul_iff₀ hvpos).1 hmin]

/-- On a finite-dimensional real normed space, the topology induced by any positive-definite
seminorm `N` coincides with the ambient norm topology. -/
theorem topologicalSpace_toNormedAddCommGroup_eq (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) :
    (N.toNormedAddCommGroup hN).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace E) := by
  obtain ⟨c, C, hc, hC, hbd⟩ := N.exists_pos_mul_norm_le hN
  refine TopologicalSpace.ext_iff.2 fun U ↦ ?_
  rw [@Metric.isOpen_iff E (N.toNormedAddCommGroup hN).toPseudoMetricSpace, Metric.isOpen_iff]
  constructor <;> intro h x hxU
  · obtain ⟨r, hr, hball⟩ := h x hxU
    refine ⟨r / C, div_pos hr hC, fun y hy ↦ hball ?_⟩
    rw [@Metric.mem_ball E (N.toNormedAddCommGroup hN).toPseudoMetricSpace,
      dist_toNormedAddCommGroup_eq]
    exact (hbd (y - x)).2.trans_lt ((lt_div_iff₀' hC).1 (mem_ball_iff_norm.1 hy))
  · obtain ⟨r, hr, hball⟩ := h x hxU
    refine ⟨c * r, mul_pos hc hr, fun y hy ↦ hball (mem_ball_iff_norm.2 ?_)⟩
    rw [@Metric.mem_ball E (N.toNormedAddCommGroup hN).toPseudoMetricSpace,
      dist_toNormedAddCommGroup_eq] at hy
    exact (mul_lt_mul_iff_right₀ hc).1 ((hbd (y - x)).1.trans_lt hy)

/-- The ambient Borel measurable space is also `BorelSpace` for `N.toNormedAddCommGroup hN`. -/
theorem borelSpace_toNormedAddCommGroup [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E)
    (hN : ∀ v, N v = 0 → v = 0) :
    @BorelSpace E
      (N.toNormedAddCommGroup hN).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ := by
  rw [N.topologicalSpace_toNormedAddCommGroup_eq hN]
  infer_instance

/-- The intrinsic `finrank ℝ E`-dimensional Hausdorff measure on `(E, N)` induced by a
positive-definite seminorm `N`. -/
noncomputable def hausdorffMeasure [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E)
    (hN : ∀ v, N v = 0 → v = 0) : Measure E :=
  @Measure.hausdorffMeasure E
    (N.toNormedAddCommGroup hN).toMetricSpace.toEMetricSpace _
    (N.borelSpace_toNormedAddCommGroup hN) (finrank ℝ E : ℝ)

/-- Definitional unfolding of `Seminorm.hausdorffMeasure`. -/
theorem hausdorffMeasure_def [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E)
    (hN : ∀ v, N v = 0 → v = 0) :
    N.hausdorffMeasure hN = @Measure.hausdorffMeasure E
      (N.toNormedAddCommGroup hN).toMetricSpace.toEMetricSpace _
      (N.borelSpace_toNormedAddCommGroup hN) (finrank ℝ E : ℝ) := rfl

/-- Intrinsic Hausdorff measure of `N`-closed balls in `(E, N)` equals `(2 * r) ^ finrank ℝ E`. -/
theorem hausdorffMeasure_closedBall [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E)
    (hN : ∀ v, N v = 0 → v = 0) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    N.hausdorffMeasure hN (N.closedBall x r) = (2 * ENNReal.ofReal r) ^ finrank ℝ E := by
  rw [hausdorffMeasure_def, closedBall_eq_metricClosedBall N hN]
  exact @Measure.hausdorffMeasure_closedBall_normed E (N.toNormedAddCommGroup hN)
    (N.toNormedSpace hN) ‹_› _ (N.borelSpace_toNormedAddCommGroup hN) x r hr

/-- Specialization of `Seminorm.hausdorffMeasure_closedBall` to `EuclideanSpace ℝ (Fin n)`. -/
theorem hausdorffMeasure_closedBall_euclidean {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hN : ∀ v, N v = 0 → v = 0) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    N.hausdorffMeasure hN (N.closedBall x r) = (2 * ENNReal.ofReal r) ^ n := by
  simpa [finrank_euclideanSpace_fin] using N.hausdorffMeasure_closedBall hN x hr

/-- Relation between `N.hausdorffMeasure hN` and any ambient additive Haar measure `μ` on `E`. -/
theorem hausdorffMeasure_eq_mul_addHaar [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E)
    (hN : ∀ v, N v = 0 → v = 0) (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    N.hausdorffMeasure hN s =
      (2 : ℝ≥0∞) ^ finrank ℝ E * (μ (N.closedBall 0 1))⁻¹ * μ s := by
  have hhaar : @Measure.IsAddHaarMeasure E _
      (N.toNormedAddCommGroup hN).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ μ := by
    rw [N.topologicalSpace_toNormedAddCommGroup_eq hN]; infer_instance
  rw [hausdorffMeasure_def, closedBall_eq_metricClosedBall N hN]
  exact @Measure.hausdorffMeasure_eq_mul_addHaar_normed E (N.toNormedAddCommGroup hN)
    (N.toNormedSpace hN) ‹_› _ (N.borelSpace_toNormedAddCommGroup hN) μ hhaar s

/-- Lebesgue density theorem in `(E, N)` expressed via `N.hausdorffMeasure hN`: for any set
`H : Set E`, at `μ`-almost every `u ∈ H` the `N`-ball density of `H` tends to `1`. -/
theorem ae_tendsto_hausdorffMeasure_inter_closedBall_div [MeasurableSpace E] [BorelSpace E]
    (N : Seminorm ℝ E) (hN : ∀ v, N v = 0 → v = 0) (μ : Measure E) [μ.IsAddHaarMeasure]
    (H : Set E) :
    ∀ᵐ u ∂μ, u ∈ H → Tendsto (fun r ↦ N.hausdorffMeasure hN (H ∩ N.closedBall u r) /
      (2 * ENNReal.ofReal r) ^ finrank ℝ E) (𝓝[>] 0) (𝓝 1) := by
  have hhaar : @Measure.IsAddHaarMeasure E _
      (N.toNormedAddCommGroup hN).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ μ := by
    rw [N.topologicalSpace_toNormedAddCommGroup_eq hN]; infer_instance
  simp_rw [hausdorffMeasure_def, closedBall_eq_metricClosedBall N hN]
  exact @Measure.ae_tendsto_hausdorffMeasure_inter_closedBall_div_normed E
    (N.toNormedAddCommGroup hN) (N.toNormedSpace hN) ‹_› _ (N.borelSpace_toNormedAddCommGroup hN)
    μ hhaar H

/-- Lipschitz Hausdorff-measure bound into `(E, N)`: if `N (g x - g y) ≤ K * dist x y` on `s`,
then `N.hausdorffMeasure hN (g '' s) ≤ K ^ finrank ℝ E * μH[finrank ℝ E] s`. -/
theorem hausdorffMeasure_image_le_of_apply_le_dist [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (N : Seminorm ℝ E)
    (hN : ∀ v, N v = 0 → v = 0) {g : X → E} {s : Set X} {K : ℝ≥0}
    (hg : ∀ x ∈ s, ∀ y ∈ s, N (g x - g y) ≤ K * dist x y) :
    N.hausdorffMeasure hN (g '' s) ≤
      (K : ℝ≥0∞) ^ finrank ℝ E * μH[(finrank ℝ E : ℝ)] s := by
  rw [hausdorffMeasure_def]
  exact @Measure.hausdorffMeasure_image_le_of_norm_sub_le_dist E (N.toNormedAddCommGroup hN)
    (N.toNormedSpace hN) _ (N.borelSpace_toNormedAddCommGroup hN) X _ _ _ g s K hg
end FiniteDimensional
end Seminorm

/-! ### 2. Metric Differentiability and Kirchheim's Metric Rademacher Theorem -/

section MetricDerivativeAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [PseudoMetricSpace X]

/-- `HasMetricDerivAt f N x` means that the seminorm `N` approximates pairwise `f`-distances near
`x` up to `o(‖y - x‖ + ‖z - x‖)` (Kirchheim 1994, Definition 1). -/
def HasMetricDerivAt (f : E → X) (N : Seminorm ℝ E) (x : E) : Prop :=
  ∀ ε > 0, ∀ᶠ p : E × E in 𝓝 (x, x),
    |dist (f p.1) (f p.2) - N (p.1 - p.2)| ≤ ε * (‖p.1 - x‖ + ‖p.2 - x‖)

/-- Definitional unfolding of `HasMetricDerivAt`. -/
theorem hasMetricDerivAt_def (f : E → X) (N : Seminorm ℝ E) (x : E) :
    HasMetricDerivAt f N x = ∀ ε > 0, ∀ᶠ p : E × E in 𝓝 (x, x),
      |dist (f p.1) (f p.2) - N (p.1 - p.2)| ≤ ε * (‖p.1 - x‖ + ‖p.2 - x‖) := rfl

/-- `ε`-`δ` characterization of `HasMetricDerivAt`. -/
@[simp, grind =] theorem hasMetricDerivAt_iff {f : E → X} {N : Seminorm ℝ E} {x : E} :
    HasMetricDerivAt f N x ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃y z : E⦄, ‖y - x‖ < δ → ‖z - x‖ < δ →
      |dist (f y) (f z) - N (y - z)| ≤ ε * (‖y - x‖ + ‖z - x‖) := by
  rw [HasMetricDerivAt]; refine forall₂_congr fun ε _ ↦ ?_
  rw [nhds_prod_eq, Filter.eventually_prod_iff]; constructor
  · rintro ⟨U, hU, V, hV, hUV⟩
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y z hy hz ↦ hUV
      (hB₁ (mem_ball_iff_norm.2 (hy.trans_le (min_le_left _ _))))
      (hB₂ (mem_ball_iff_norm.2 (hz.trans_le (min_le_right _ _))))⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨fun y ↦ y ∈ ball x δ, isOpen_ball.mem_nhds (mem_ball_self hδ),
      fun z ↦ z ∈ ball x δ, isOpen_ball.mem_nhds (mem_ball_self hδ),
      fun {y} hy {z} hz ↦ h (mem_ball_iff_norm.1 hy) (mem_ball_iff_norm.1 hz)⟩

/-- A map `f : E → X` is **metric differentiable** at `x : E` if it admits a metric derivative. -/
def MetricDifferentiableAt (f : E → X) (x : E) : Prop := ∃ N : Seminorm ℝ E, HasMetricDerivAt f N x

/-- Definitional unfolding of `MetricDifferentiableAt`. -/
theorem metricDifferentiableAt_def (f : E → X) (x : E) :
    MetricDifferentiableAt f x = ∃ N : Seminorm ℝ E, HasMetricDerivAt f N x := rfl

/-- Characterization of `MetricDifferentiableAt`. -/
@[simp, grind =] theorem metricDifferentiableAt_iff {f : E → X} {x : E} :
    MetricDifferentiableAt f x ↔ ∃ N : Seminorm ℝ E, HasMetricDerivAt f N x := Iff.rfl

/-- The **metric derivative** of `f : E → X` at `x : E`, defaulting to `0` outside the
metric-differentiable locus. -/
noncomputable def metricDeriv (f : E → X) (x : E) : Seminorm ℝ E :=
  @dite (Seminorm ℝ E) (MetricDifferentiableAt f x) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `metricDeriv`. -/
theorem metricDeriv_def (f : E → X) (x : E) :
    metricDeriv f x = @dite (Seminorm ℝ E) (MetricDifferentiableAt f x)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- If `f` is metric differentiable at `x`, then `metricDeriv f x` is its metric derivative. -/
theorem MetricDifferentiableAt.hasMetricDerivAt {f : E → X} {x : E}
    (h : MetricDifferentiableAt f x) : HasMetricDerivAt f (metricDeriv f x) x := by
  rw [metricDeriv_def, dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec

/-- Outside the metric-differentiable locus, `metricDeriv f x` takes the junk value `0`. -/
theorem metricDeriv_of_not_metricDifferentiableAt {f : E → X} {x : E}
    (h : ¬ MetricDifferentiableAt f x) : metricDeriv f x = 0 := by
  rw [metricDeriv_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Directional slope formula: `t⁻¹ * dist (f (x + t • v)) (f x) → N v` as `t → 0⁺`. -/
theorem HasMetricDerivAt.tendsto_slope {f : E → X} {N : Seminorm ℝ E} {x : E}
    (hf : HasMetricDerivAt f N x) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * dist (f (x + t • v)) (f x)) (𝓝[>] 0) (𝓝 (N v)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases eq_or_ne v 0 with rfl | hv; · exact ⟨1, one_pos, fun _ _ _ ↦ by simpa using hε⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨δ, hδ, hbound⟩ := hasMetricDerivAt_iff.1 hf (ε / (2 * ‖v‖)) (by positivity)
  refine ⟨δ / ‖v‖, div_pos hδ hvpos, fun t (ht : 0 < t) htdist ↦ ?_⟩
  have htlt : t < δ / ‖v‖ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht] at htdist
  have hnorm : ‖(x + t • v) - x‖ < δ := by
    simpa [norm_smul, abs_of_pos ht] using (lt_div_iff₀ hvpos).1 htlt
  have hle := @hbound (x + t • v) x hnorm (by simpa [sub_self] using hδ)
  simp only [add_sub_cancel_left, sub_self, norm_zero, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, map_smul_eq_mul] at hle
  rw [Real.dist_eq, show |t⁻¹ * dist (f (x + t • v)) (f x) - N v| =
      t⁻¹ * |dist (f (x + t • v)) (f x) - t * N v| by
    rw [← abs_of_pos (inv_pos.2 ht), ← abs_mul, mul_sub, inv_mul_cancel_left₀ ht.ne',
      abs_of_pos (inv_pos.2 ht)]]
  exact ((mul_le_mul_of_nonneg_left hle (inv_nonneg.2 ht.le)).trans_eq
    (by have := ht.ne'; field_simp)).trans_lt (half_lt_self hε)

/-- **Uniqueness of the metric derivative** at any point `x : E`. -/
theorem HasMetricDerivAt.unique {f : E → X} {N₁ N₂ : Seminorm ℝ E} {x : E}
    (h₁ : HasMetricDerivAt f N₁ x) (h₂ : HasMetricDerivAt f N₂ x) : N₁ = N₂ := by
  ext v; exact tendsto_nhds_unique (h₁.tendsto_slope v) (h₂.tendsto_slope v)

/-- If `HasMetricDerivAt f N x`, then `metricDeriv f x = N`. -/
theorem HasMetricDerivAt.metricDeriv_eq {f : E → X} {N : Seminorm ℝ E} {x : E}
    (hf : HasMetricDerivAt f N x) : metricDeriv f x = N :=
  (MetricDifferentiableAt.hasMetricDerivAt ⟨N, hf⟩).unique hf

/-- Lipschitz seminorm bound: if `LipschitzWith L f` and `HasMetricDerivAt f N x`,
then `N v ≤ L * ‖v‖`. -/
theorem HasMetricDerivAt.le_mul_norm {f : E → X} {N : Seminorm ℝ E} {x : E} {L : ℝ≥0}
    (hlip : LipschitzWith L f) (hf : HasMetricDerivAt f N x) (v : E) : N v ≤ L * ‖v‖ := by
  refine le_of_tendsto (hf.tendsto_slope v) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine (mul_le_mul_of_nonneg_left (hlip.dist_le_mul _ _) (inv_nonneg.2 ht.le)).trans_eq ?_
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have := ht.ne'; field_simp

/-- Compatibility with Fréchet differentiation: `HasFDerivAt g A x` induces
`(normSeminorm ℝ F) ∘ A`. -/
theorem _root_.HasFDerivAt.hasMetricDerivAt {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {A : E →L[ℝ] F} {x : E} (hg : HasFDerivAt g A x) :
    HasMetricDerivAt g ((normSeminorm ℝ F).comp A.toLinearMap) x := by
  rw [hasMetricDerivAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhds_iff.1 (hg.isLittleO.def hε)
  refine ⟨δ, hδ, fun y z hy hz ↦ ?_⟩
  have hy' : ‖g y - g x - A (y - x)‖ ≤ ε * ‖y - x‖ := hbound (mem_ball_iff_norm.2 hy)
  have hz' : ‖g z - g x - A (z - x)‖ ≤ ε * ‖z - x‖ := hbound (mem_ball_iff_norm.2 hz)
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, coe_normSeminorm, dist_eq_norm]
  calc
    |‖g y - g z‖ - ‖A (y - z)‖| ≤ ‖(g y - g z) - A (y - z)‖ := abs_norm_sub_norm_le _ _
    _ ≤ ‖g y - g x - A (y - x)‖ + ‖g z - g x - A (z - x)‖ := by
      rw [show (g y - g z) - A (y - z) = (g y - g x - A (y - x)) - (g z - g x - A (z - x)) by
        rw [map_sub, map_sub, map_sub]; abel]; exact norm_sub_le _ _
    _ ≤ ε * (‖y - x‖ + ‖z - x‖) := by linarith

/-- Positive witness: every isometry `f : E → X` has metric derivative `normSeminorm ℝ E`. -/
theorem _root_.Isometry.hasMetricDerivAt {f : E → X} (hf : Isometry f) (x : E) :
    HasMetricDerivAt f (normSeminorm ℝ E) x := by
  rw [hasMetricDerivAt_iff]; refine fun ε hε ↦ ⟨1, one_pos, fun y z _ _ ↦ ?_⟩
  rw [hf.dist_eq, dist_eq_norm, coe_normSeminorm, sub_self, abs_zero]; positivity

/-- Sharpness witness: `t ↦ max t 0` is `1`-Lipschitz yet not metric differentiable at `0`. -/
theorem not_metricDifferentiableAt_max_zero :
    ¬ MetricDifferentiableAt (fun t : ℝ ↦ max t 0) 0 := by
  rintro ⟨N, hN⟩
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * dist (max (0 + t • (1 : ℝ)) 0) (max 0 0)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [
      max_eq_left ht.le, abs_of_pos ht, inv_mul_cancel₀ ht.ne'])
  have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * dist (max (0 + t • (-1 : ℝ)) 0) (max 0 0)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [
      max_eq_right (by linarith : -t ≤ 0)])
  have hN1 : N 1 = 1 := tendsto_nhds_unique (hN.tendsto_slope 1) h1
  have hNm1 : N (-1) = 0 := tendsto_nhds_unique (hN.tendsto_slope (-1)) h0
  rw [map_neg_eq_map, hN1] at hNm1; norm_num at hNm1

/-- Active `[Nontrivial]` witness on `ℝ`: `t ↦ max t 0` is `1`-Lipschitz, metric differentiable at
`1`, and not metric differentiable at `0`. -/
theorem exists_lipschitzWith_metricDifferentiableAt_and_not :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ MetricDifferentiableAt f 1 ∧ ¬ MetricDifferentiableAt f 0 := by
  have hf1 : HasFDerivAt (fun t : ℝ ↦ max t 0) (ContinuousLinearMap.id ℝ ℝ) 1 := by
    refine (hasFDerivAt_id (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (1 : ℝ) one_pos] with t ht
    exact max_eq_left (by linarith [(abs_lt.1 (mem_ball_iff_norm.1 ht)).1])
  exact ⟨fun t ↦ max t 0, by simpa using LipschitzWith.id.max (LipschitzWith.const (0 : ℝ)),
    ⟨_, hf1.hasMetricDerivAt⟩, not_metricDifferentiableAt_max_zero⟩
end MetricDerivativeAPI

section MetricRademacher
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_fderiv_le_of_lipschitzWith {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (x : E) : ‖fderiv ℝ g x‖ ≤ L := by
  by_cases hd : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg L) fun v ↦ ?_
    simpa [Real.norm_eq_abs] using HasMetricDerivAt.le_mul_norm hg hd.hasFDerivAt.hasMetricDerivAt v
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; exact NNReal.coe_nonneg L

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma bddAbove_abs_fderiv_range (fk : ℕ → E → ℝ) {L : ℝ≥0}
    (hfk : ∀ k, LipschitzWith L (fk k)) (x v : E) :
    BddAbove (range fun k : ℕ ↦ |fderiv ℝ (fk k) x v|) :=
  ⟨L * ‖v‖, by
    rintro _ ⟨k, rfl⟩; exact ((fderiv ℝ (fk k) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzWith (hfk k) x) (norm_nonneg v))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def supFDerivSeminorm (fk : ℕ → E → ℝ) {L : ℝ≥0}
    (hfk : ∀ k, LipschitzWith L (fk k)) (x : E) : Seminorm ℝ E where
  toFun v := ⨆ k : ℕ, |fderiv ℝ (fk k) x v|
  map_zero' := by simp
  add_le' u w := ciSup_le fun k ↦ le_trans (by rw [map_add]; exact abs_add_le _ _)
    (add_le_add (le_ciSup (bddAbove_abs_fderiv_range fk hfk x u) k)
      (le_ciSup (bddAbove_abs_fderiv_range fk hfk x w) k))
  neg' v := by simp
  smul' r v := by
    simp only [map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · exact (Real.mul_iSup_of_nonneg (abs_nonneg r) _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma supFDerivSeminorm_le (fk : ℕ → E → ℝ) {L : ℝ≥0}
    (hfk : ∀ k, LipschitzWith L (fk k)) (x v : E) :
    supFDerivSeminorm fk hfk x v ≤ L * ‖v‖ :=
  ciSup_le fun k ↦ ((fderiv ℝ (fk k) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzWith (hfk k) x) (norm_nonneg v))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma le_supFDerivSeminorm (fk : ℕ → E → ℝ) {L : ℝ≥0}
    (hfk : ∀ k, LipschitzWith L (fk k)) (x v : E) (k : ℕ) :
    |fderiv ℝ (fk k) x v| ≤ supFDerivSeminorm fk hfk x v :=
  le_ciSup (bddAbove_abs_fderiv_range fk hfk x v) k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma abs_supFDerivSeminorm_sub_le (fk : ℕ → E → ℝ) {L : ℝ≥0}
    (hfk : ∀ k, LipschitzWith L (fk k)) (x u v : E) :
    |supFDerivSeminorm fk hfk x u - supFDerivSeminorm fk hfk x v| ≤ L * ‖u - v‖ :=
  ((supFDerivSeminorm fk hfk x).abs_apply_sub_apply_le u v).trans
    (supFDerivSeminorm_le fk hfk x (u - v))

omit [FiniteDimensional ℝ E] in
private lemma measurable_supFDerivSeminorm_apply (fk : ℕ → E → ℝ) {L : ℝ≥0}
    (hfk : ∀ k, LipschitzWith L (fk k)) (v : E) :
    Measurable fun w ↦ supFDerivSeminorm fk hfk w v :=
  Measurable.iSup fun k ↦ continuous_abs.measurable.comp
    ((ContinuousLinearMap.apply ℝ ℝ v).measurable.comp (measurable_fderiv ℝ (fk k)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma kirchheim_lower_bound {X : Type*} [PseudoMetricSpace X] {f : E → X}
    (fk : ℕ → E → ℝ) {L : ℝ≥0} (hfk : ∀ k, LipschitzWith L (fk k))
    (hdist_le : ∀ y z k, |fk k y - fk k z| ≤ dist (f y) (f z))
    {x : E} (hdiff : ∀ k, DifferentiableAt ℝ (fk k) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃y z : E⦄, ‖y - x‖ < δ → ‖z - x‖ < δ →
      supFDerivSeminorm fk hfk x (y - z) - ε * (‖y - x‖ + ‖z - x‖) ≤ dist (f y) (f z) := by
  classical
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    refine ⟨1, one_pos, fun y z _ _ ↦ ?_⟩
    simp [Subsingleton.elim y z, Subsingleton.elim z x]
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  let r₀ : ℝ := ε / (6 * ((L : ℝ) + 1))
  have hr₀ : 0 < r₀ := by positivity
  let S₁ := sphere (0 : E) 1
  obtain ⟨F, hFcov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun s : S₁ ↦ ball s.val r₀) (fun _ ↦ isOpen_ball)
    (fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball_self hr₀⟩)
  choose ks hks using fun s : E ↦ show ∃ k : ℕ,
      supFDerivSeminorm fk hfk x s - ε / 6 ≤ |fderiv ℝ (fk k) x s| by
    by_contra hno; push Not at hno
    have hle : supFDerivSeminorm fk hfk x s ≤ supFDerivSeminorm fk hfk x s - ε / 6 :=
      ciSup_le fun k ↦ (hno k).le
    linarith
  let K : Finset ℕ := F.image (fun s : S₁ ↦ ks s.val) ∪ {0}
  have hKne : K.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩
  have happrox (v : E) : ∃ k ∈ K,
      supFDerivSeminorm fk hfk x v - (ε / 2) * ‖v‖ ≤ |fderiv ℝ (fk k) x v| := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0), by simp⟩
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    let u : E := ‖v‖⁻¹ • v
    have huS : u ∈ S₁ := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv0.le),
        inv_mul_cancel₀ hv0.ne']
    obtain ⟨s, hsF, hus⟩ := mem_iUnion₂.1 (hFcov huS)
    have hLr₀ : (L : ℝ) * ‖u - s.val‖ ≤ ε / 6 :=
      (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hus).le (NNReal.coe_nonneg L)).trans
        ((mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ (L : ℝ) + 1) hr₀.le).trans_eq (by
          dsimp [r₀]
          have : (L : ℝ) + 1 ≠ 0 := by positivity
          field_simp))
    have h1 := abs_supFDerivSeminorm_sub_le fk hfk x u s.val
    have h2 : |(|fderiv ℝ (fk (ks s.val)) x u| - |fderiv ℝ (fk (ks s.val)) x s.val|)| ≤
        (L : ℝ) * ‖u - s.val‖ :=
      (abs_abs_sub_abs_le _ _).trans (((map_sub (fderiv ℝ (fk (ks s.val)) x) u s.val).symm ▸
        (fderiv ℝ (fk (ks s.val)) x).le_opNorm (u - s.val)).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzWith (hfk _) x)
            (norm_nonneg _)))
    have hu_le : supFDerivSeminorm fk hfk x u - ε / 2 ≤ |fderiv ℝ (fk (ks s.val)) x u| := by
      linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, hks s.val, hLr₀]
    refine ⟨ks s.val, Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, hsF, rfl⟩), ?_⟩
    have hsc := mul_le_mul_of_nonneg_left hu_le hv0.le
    have hv_eq : ‖v‖ • u = v := smul_inv_smul₀ hv0.ne' v
    have hhom1 : ‖v‖ * supFDerivSeminorm fk hfk x u = supFDerivSeminorm fk hfk x v := by
      have h := congrArg (supFDerivSeminorm fk hfk x) hv_eq
      simpa [map_smul_eq_mul, Real.norm_of_nonneg hv0.le] using h
    have hhom2 : ‖v‖ * |fderiv ℝ (fk (ks s.val)) x u| = |fderiv ℝ (fk (ks s.val)) x v| := by
      have h := congrArg (fun w ↦ |fderiv ℝ (fk (ks s.val)) x w|) hv_eq
      simpa [map_smul, smul_eq_mul, abs_mul, abs_of_pos hv0] using h
    linarith
  choose δk hδk_pos hδk using fun k : ℕ ↦
    Metric.mem_nhds_iff.1 ((hdiff k).hasFDerivAt.isLittleO.def (half_pos hε))
  refine ⟨K.inf' hKne δk, (Finset.lt_inf'_iff hKne).2 fun k _ ↦ hδk_pos k, fun y z hy hz ↦ ?_⟩
  obtain ⟨k, hkK, hk_v⟩ := happrox (y - z)
  have hyk : |fk k y - fk k x - fderiv ℝ (fk k) x (y - x)| ≤ (ε / 2) * ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using
      hδk k (mem_ball_iff_norm.2 (hy.trans_le (Finset.inf'_le δk hkK)))
  have hzk : |fk k z - fk k x - fderiv ℝ (fk k) x (z - x)| ≤ (ε / 2) * ‖z - x‖ := by
    simpa [Real.norm_eq_abs] using
      hδk k (mem_ball_iff_norm.2 (hz.trans_le (Finset.inf'_le δk hkK)))
  have hlin : |fderiv ℝ (fk k) x (y - z)| ≤
      |fk k y - fk k z| + (ε / 2) * (‖y - x‖ + ‖z - x‖) := by
    have hdecomp : fk k y - fk k z - fderiv ℝ (fk k) x (y - z) =
        (fk k y - fk k x - fderiv ℝ (fk k) x (y - x)) -
          (fk k z - fk k x - fderiv ℝ (fk k) x (z - x)) := by
      rw [show y - z = (y - x) - (z - x) by abel, map_sub]; ring
    have htri : |(fk k y - fk k x - fderiv ℝ (fk k) x (y - x)) -
        (fk k z - fk k x - fderiv ℝ (fk k) x (z - x))| ≤
        |fk k y - fk k x - fderiv ℝ (fk k) x (y - x)| +
          |fk k z - fk k x - fderiv ℝ (fk k) x (z - x)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (fk k y - fk k x - fderiv ℝ (fk k) x (y - x))
        (fk k z - fk k x - fderiv ℝ (fk k) x (z - x))
    have hsub := abs_abs_sub_abs_le (fk k y - fk k z) (fderiv ℝ (fk k) x (y - z))
    linarith [(abs_le.1 hsub).1, hdecomp ▸ htri]
  have hv_tri : ‖y - z‖ ≤ ‖y - x‖ + ‖z - x‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (y - x) (z - x)
  have hmul_tri : (ε / 2) * ‖y - z‖ ≤ (ε / 2) * (‖y - x‖ + ‖z - x‖) :=
    mul_le_mul_of_nonneg_left hv_tri (half_pos hε).le
  linarith [hdist_le y z k]

private lemma kirchheim_upper_bound {X : Type*} [PseudoMetricSpace X] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → X} {L : ℝ≥0} (hf : LipschitzWith L f)
    (fk : ℕ → E → ℝ) (hfk : ∀ k, LipschitzWith L (fk k))
    (hsup : ∀ y z, dist (f y) (f z) ≤ ⨆ k, |fk k y - fk k z|)
    {D : Set E} (hDm : MeasurableSet D) (hDc : μ Dᶜ = 0)
    (hDdiff : ∀ w ∈ D, ∀ k, DifferentiableAt ℝ (fk k) w)
    (vm : ℕ → E) (hvm : DenseRange vm) {x : E}
    (hx_leb : ∀ m, Tendsto (fun ρ ↦ ⨍ w in closedBall x ρ,
      ‖supFDerivSeminorm fk hfk w (vm m) - supFDerivSeminorm fk hfk x (vm m)‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃y z : E⦄, ‖y - x‖ < δ → ‖z - x‖ < δ →
      dist (f y) (f z) - supFDerivSeminorm fk hfk x (y - z) ≤ ε * (‖y - x‖ + ‖z - x‖) := by
  classical
  by_cases hn : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.1 hn
    refine ⟨1, one_pos, fun y z _ _ ↦ ?_⟩
    simp [Subsingleton.elim y z, Subsingleton.elim z x]
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  let η₀ : ℝ := ε / (8 * ((L : ℝ) + 1))
  have hη₀ : 0 < η₀ := by positivity
  have h2Lη₀ : 2 * (L : ℝ) * η₀ ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith : 2 * (L : ℝ) ≤ 2 * ((L : ℝ) + 1)) hη₀.le).trans_eq
      (by
        dsimp [η₀]
        have : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring)
  choose ms hms using fun s : E ↦
    Metric.mem_closure_range_iff.1 (hvm s) (η₀ / 2) (half_pos hη₀)
  let S₁ := sphere (0 : E) 1
  obtain ⟨F, hFcov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun s : S₁ ↦ ball (vm (ms s.val)) η₀) (fun _ ↦ isOpen_ball) (fun s hs ↦
      mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball.2 ((hms s).trans (half_lt_self hη₀))⟩)
  let M : Finset ℕ := F.image (fun s : S₁ ↦ ms s.val) ∪ {0}
  have hMne : M.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩
  let η₁ : ℝ := min (1 / 2) η₀
  have hη₁ : 0 < η₁ := lt_min (by norm_num) hη₀
  have hη₁_half : η₁ ≤ 1 / 2 := min_le_left _ _
  have h2Lη₁ : 2 * (L : ℝ) * η₁ ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h2Lη₀
  let Cη : ℝ := (2 / η₁) ^ finrank ℝ E + 1
  have hCη : 0 < Cη := by positivity
  let φ (m : ℕ) (w : E) : ℝ :=
    ‖supFDerivSeminorm fk hfk w (vm m) - supFDerivSeminorm fk hfk x (vm m)‖
  have hφ_nonneg (m : ℕ) (w : E) : 0 ≤ φ m w := norm_nonneg _
  have hφ_meas (m : ℕ) : Measurable (φ m) :=
    continuous_norm.measurable.comp
      ((measurable_supFDerivSeminorm_apply fk hfk (vm m)).sub measurable_const)
  choose ρm hρm_pos hρm using fun m : ℕ ↦
    Metric.tendsto_nhdsWithin_nhds.1 (hx_leb m) (ε / (4 * Cη)) (div_pos hε (by positivity))
  let ρ₀ : ℝ := M.inf' hMne ρm
  have hρ₀ : 0 < ρ₀ := (Finset.lt_inf'_iff hMne).2 fun m _ ↦ hρm_pos m
  refine ⟨ρ₀ / 4, by positivity, fun y z hy hz ↦ ?_⟩
  rcases eq_or_ne y z with rfl | hyz
  · simp only [dist_self, sub_self, map_zero]; positivity
  set R : ℝ := ‖y - x‖ + ‖z - x‖
  have hzy_ne : z - y ≠ 0 := sub_ne_zero.2 hyz.symm
  have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.2 hzy_ne
  have hzy_le : ‖z - y‖ ≤ R := by
    simpa [sub_sub_sub_cancel_right, add_comm] using norm_sub_le (z - x) (y - x)
  have hR_pos : 0 < R := hzy_pos.trans_le hzy_le
  have h2R_lt : 2 * R < ρ₀ := by linarith
  let e₀ : E := ‖z - y‖⁻¹ • (z - y)
  have he₀S : e₀ ∈ S₁ := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hzy_pos.le),
      inv_mul_cancel₀ hzy_pos.ne']
  obtain ⟨s, hsF, he₀s⟩ := mem_iUnion₂.1 (hFcov he₀S)
  let m₀ : ℕ := ms s.val
  have hm₀M : m₀ ∈ M := Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, hsF, rfl⟩)
  have he₀_m : ‖e₀ - vm m₀‖ < η₀ := mem_ball_iff_norm.1 he₀s
  have hmd_diff (w : E) : supFDerivSeminorm fk hfk w (z - y) ≤
      supFDerivSeminorm fk hfk x (y - z) + R * φ m₀ w + (ε / 4) * R := by
    have hzy_eq : z - y = ‖z - y‖ • e₀ := (smul_inv_smul₀ hzy_pos.ne' (z - y)).symm
    have h1 := abs_supFDerivSeminorm_sub_le fk hfk w e₀ (vm m₀)
    have h2 := abs_supFDerivSeminorm_sub_le fk hfk x e₀ (vm m₀)
    have h3 : supFDerivSeminorm fk hfk w e₀ - supFDerivSeminorm fk hfk x e₀ ≤
        φ m₀ w + 2 * (L : ℝ) * η₀ := by
      have hLlt : (L : ℝ) * ‖e₀ - vm m₀‖ ≤ (L : ℝ) * η₀ :=
        mul_le_mul_of_nonneg_left he₀_m.le (NNReal.coe_nonneg L)
      dsimp only [φ]; rw [Real.norm_eq_abs]
      linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, le_abs_self
        (supFDerivSeminorm fk hfk w (vm m₀) - supFDerivSeminorm fk hfk x (vm m₀))]
    have hmul := mul_le_mul_of_nonneg_left h3 hzy_pos.le
    have hw_eq : ‖z - y‖ * supFDerivSeminorm fk hfk w e₀ =
        supFDerivSeminorm fk hfk w (z - y) := by
      have h := congrArg (supFDerivSeminorm fk hfk w) hzy_eq
      simpa [map_smul_eq_mul, Real.norm_of_nonneg hzy_pos.le] using h.symm
    have hx_eq : ‖z - y‖ * supFDerivSeminorm fk hfk x e₀ =
        supFDerivSeminorm fk hfk x (y - z) := by
      rw [← neg_sub z y, map_neg_eq_map]
      have h := congrArg (supFDerivSeminorm fk hfk x) hzy_eq
      simpa [map_smul_eq_mul, Real.norm_of_nonneg hzy_pos.le] using h.symm
    have hR1 : ‖z - y‖ * φ m₀ w ≤ R * φ m₀ w := mul_le_mul_of_nonneg_right hzy_le (hφ_nonneg _ _)
    have hR2 : ‖z - y‖ * (2 * (L : ℝ) * η₀) ≤ (ε / 4) * R :=
      (mul_le_mul hzy_le h2Lη₀ (by positivity) hR_pos.le).trans_eq (mul_comm _ _)
    linarith
  set r₀ : ℝ := η₁ * R
  have hr₀_pos : 0 < r₀ := mul_pos hη₁ hR_pos
  let νI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hνI_univ : νI univ = 1 := by simp [νI, Real.volume_Ioc]
  have hae_D : ∀ᵐ u ∂μ, ∀ᵐ t ∂νI, y + u + t • (z - y) ∈ D := by
    let B : Set (E × ℝ) := {p | y + p.1 + p.2 • (z - y) ∈ Dᶜ}
    have hBm : MeasurableSet B := hDm.compl.preimage (by fun_prop)
    have hprod0 : ∫⁻ u, νI (Prod.mk u ⁻¹' B) ∂μ = 0 := by
      rw [← Measure.prod_apply hBm, Measure.prod_apply_symm hBm]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hBm)).2
        (ae_of_all _ fun t ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hpre : (fun u : E ↦ (u, t)) ⁻¹' B = ((y + t • (z - y)) + ·) ⁻¹' Dᶜ := by
        ext u; simp [B, add_right_comm y u]
      rw [hpre, measure_preimage_add, hDc]
    filter_upwards [(lintegral_eq_zero_iff (measurable_measure_prodMk_left hBm)).1 hprod0]
      with u hu
    rw [ae_iff]; simpa [B] using hu
  let μ₀ : Measure E := μ.restrict (closedBall 0 r₀)
  have : IsFiniteMeasure μ₀ := ⟨by rw [restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have : IsFiniteMeasure νI := ⟨by rw [hνI_univ]; exact ENNReal.one_lt_top⟩
  let g (u : E) : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (φ m₀ (y + u + t • (z - y))) ∂νI
  have hgu_int : ∫⁻ u, g u ∂μ₀ ≤ ∫⁻ w in closedBall x (2 * R), ENNReal.ofReal (φ m₀ w) ∂μ := by
    have hΨm : Measurable fun p : E × ℝ ↦ ENNReal.ofReal (φ m₀ (y + p.1 + p.2 • (z - y))) :=
      ((hφ_meas m₀).comp (by fun_prop)).ennreal_ofReal
    rw [show ∫⁻ u, g u ∂μ₀ = ∫⁻ t, (∫⁻ u, ENNReal.ofReal (φ m₀ (y + u + t • (z - y))) ∂μ₀) ∂νI from
      lintegral_lintegral_swap hΨm.aemeasurable]
    refine (setLIntegral_mono'
      (g := fun _ ↦ ∫⁻ w in closedBall x (2 * R), ENNReal.ofReal (φ m₀ w) ∂μ)
      measurableSet_Ioc fun t ht ↦ ?_).trans_eq ?_
    · set ct : E := y + t • (z - y)
      have hsub_ball : closedBall ct r₀ ⊆ closedBall x (2 * R) := fun w hw ↦ by
        rw [mem_closedBall_iff_norm] at hw ⊢
        have hdecomp : w - x = (w - ct) + ((1 - t) • (y - x) + t • (z - x)) := by
          dsimp [ct]; module
        have hconv : ‖(1 - t) • (y - x) + t • (z - x)‖ ≤ R := by
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
          have : 0 ≤ t * ‖y - x‖ + (1 - t) * ‖z - x‖ := by positivity
          dsimp [R]; linarith
        have hr₀R : r₀ ≤ R := by dsimp [r₀]; nlinarith
        exact (hdecomp ▸ norm_add_le _ _).trans (by linarith)
      have hshift : ∫⁻ u, ENNReal.ofReal (φ m₀ (y + u + t • (z - y))) ∂μ₀ =
          ∫⁻ w in closedBall ct r₀, ENNReal.ofReal (φ m₀ w) ∂μ := by
        rw [← lintegral_indicator measurableSet_closedBall,
          ← lintegral_indicator measurableSet_closedBall]
        have hcongr : (closedBall (0 : E) r₀).indicator
            (fun u ↦ ENNReal.ofReal (φ m₀ (y + u + t • (z - y)))) =
            fun u ↦ (closedBall ct r₀).indicator (fun w ↦ ENNReal.ofReal (φ m₀ w)) (ct + u) := by
          ext u
          have hmem : u ∈ closedBall (0 : E) r₀ ↔ ct + u ∈ closedBall ct r₀ := by
            simp [mem_closedBall, dist_eq_norm]
          by_cases hu : u ∈ closedBall (0 : E) r₀
          · simp [hu, hmem.1 hu, ct, add_right_comm y u]
          · simp [hu, mt hmem.2 hu]
        rw [hcongr, lintegral_add_left_eq_self]
      exact hshift.trans_le (lintegral_mono_set hsub_ball)
    · rw [setLIntegral_const, Real.volume_Ioc]; simp
  have h2R_pos : 0 < 2 * R := by positivity
  have hφ_int : IntegrableOn (φ m₀) (closedBall x (2 * R)) μ := by
    have : IsFiniteMeasure (μ.restrict (closedBall x (2 * R))) :=
      ⟨by rw [restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine (memLp_top_of_bound (hφ_meas m₀).aestronglyMeasurable (2 * (L : ℝ) * ‖vm m₀‖)
      (ae_of_all _ fun w ↦ ?_)).integrable le_top
    rw [Real.norm_of_nonneg (hφ_nonneg m₀ w)]
    exact (norm_sub_le _ _).trans (by
      rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (apply_nonneg _ _)]
      linarith [supFDerivSeminorm_le fk hfk w (vm m₀), supFDerivSeminorm_le fk hfk x (vm m₀)])
  have havg_lt : ⨍ w in closedBall x (2 * R), φ m₀ w ∂μ < ε / (4 * Cη) := by
    have hdist_lt : dist (2 * R) 0 < ρm m₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos h2R_pos]
      exact h2R_lt.trans_le (Finset.inf'_le ρm hm₀M)
    have h := hρm m₀ (mem_Ioi.2 h2R_pos) hdist_lt
    have havg_nn : 0 ≤ ⨍ w in closedBall x (2 * R), φ m₀ w ∂μ := by
      rw [average_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun w ↦ hφ_nonneg m₀ w)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn] at h
  have hvol_pos : 0 < μ.real (closedBall (0 : E) r₀) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 hr₀_pos).ne' measure_closedBall_lt_top.ne
  have hvol_ratio : μ.real (closedBall x (2 * R)) < Cη * μ.real (closedBall (0 : E) r₀) := by
    have h1 : μ.real (closedBall x (2 * R)) =
        (2 * R) ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) := by
      rw [measureReal_def, addHaar_closedBall_eq_mul_closedBall_unit μ x h2R_pos.le,
        ← ENNReal.ofReal_pow h2R_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg h2R_pos.le _), ← measureReal_def]
    have h2 : μ.real (closedBall (0 : E) r₀) =
        r₀ ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) := by
      rw [measureReal_def, addHaar_closedBall_eq_mul_closedBall_unit μ 0 hr₀_pos.le,
        ← ENNReal.ofReal_pow hr₀_pos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le _), ← measureReal_def]
    have hratio : (2 * R) ^ finrank ℝ E = (2 / η₁) ^ finrank ℝ E * r₀ ^ finrank ℝ E := by
      rw [← mul_pow]
      congr 1
      dsimp [r₀]
      have : η₁ ≠ 0 := hη₁.ne'
      field_simp
    rw [h1, hratio, mul_assoc, ← h2]
    exact mul_lt_mul_of_pos_right (by dsimp [Cη]; linarith) hvol_pos
  have hlint_lt : ∫⁻ u, g u ∂μ₀ < ENNReal.ofReal (ε / 4) * μ₀ univ := by
    have hvol2R_pos : 0 < μ.real (closedBall x (2 * R)) :=
      ENNReal.toReal_pos (measure_closedBall_pos μ x h2R_pos).ne' measure_closedBall_lt_top.ne
    have hint_lt : ∫ w in closedBall x (2 * R), φ m₀ w ∂μ <
        (ε / 4) * μ.real (closedBall (0 : E) r₀) := by
      rw [← measure_smul_setAverage (φ m₀) measure_closedBall_lt_top.ne, smul_eq_mul]
      exact (mul_lt_mul_of_pos_left havg_lt hvol2R_pos).trans_le
        ((mul_le_mul_of_nonneg_right hvol_ratio.le (by positivity)).trans_eq (by
          have : Cη ≠ 0 := hCη.ne'
          field_simp))
    refine hgu_int.trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ (hφ_nonneg m₀))]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hint_lt |>.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), restrict_apply_univ, measureReal_def,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have hex_u₀ : ∃ u₀ ∈ closedBall (0 : E) r₀,
      (∀ᵐ t ∂νI, y + u₀ + t • (z - y) ∈ D) ∧ g u₀ < ENNReal.ofReal (ε / 4) := by
    by_contra hno; push Not at hno
    have hae_ge : ∀ᵐ u ∂μ₀, ENNReal.ofReal (ε / 4) ≤ g u := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        hae_D.filter_mono ae_restrict_le] with u huB huD
      exact hno u huB huD
    have hge : ENNReal.ofReal (ε / 4) * μ₀ univ ≤ ∫⁻ u, g u ∂μ₀ := by
      simpa using lintegral_mono_ae hae_ge
    exact hlint_lt.not_ge hge
  obtain ⟨u₀, hu₀B, hu₀D, hgu₀⟩ := hex_u₀
  have hshift_yz : dist (f (y + u₀)) (f (z + u₀)) ≤
      supFDerivSeminorm fk hfk x (y - z) + (ε / 2) * R := by
    refine (hsup (y + u₀) (z + u₀)).trans (ciSup_le fun k ↦ ?_)
    let γ : ℝ → E := fun t ↦ y + u₀ + t • (z - y)
    have hγ_lip : LipschitzWith ‖z - y‖₊ γ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
      exact le_rfl
    have hac : AbsolutelyContinuousOnInterval (fk k ∘ γ) 0 1 :=
      ((hfk k).comp hγ_lip).lipschitzOnWith.absolutelyContinuousOnInterval
    have hftc : fk k (z + u₀) - fk k (y + u₀) = ∫ t, deriv (fk k ∘ γ) t ∂νI := by
      have h1 := hac.integral_deriv_eq_sub
      simp only [Function.comp_apply, γ, zero_smul, add_zero, one_smul] at h1
      rw [show y + u₀ + (z - y) = z + u₀ by abel,
        intervalIntegral.integral_of_le zero_le_one] at h1
      exact h1.symm
    have hderiv_ae : ∀ᵐ t ∂νI, ‖deriv (fk k ∘ γ) t‖ₑ ≤
        ENNReal.ofReal (supFDerivSeminorm fk hfk x (y - z) + (ε / 4) * R) +
          ENNReal.ofReal R * ENNReal.ofReal (φ m₀ (γ t)) := by
      filter_upwards [hu₀D] with t htD
      have hγ_d : HasDerivAt γ (z - y) t := by
        simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const (z - y)).const_add (y + u₀)
      have hd_eq : deriv (fk k ∘ γ) t = fderiv ℝ (fk k) (γ t) (z - y) :=
        ((hDdiff (γ t) htD k).hasFDerivAt.comp_hasDerivAt t hγ_d).deriv
      rw [hd_eq, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hR_pos.le,
        ← ENNReal.ofReal_add (add_nonneg (apply_nonneg _ _) (by positivity))
          (mul_nonneg hR_pos.le (hφ_nonneg _ _))]
      exact ENNReal.ofReal_le_ofReal ((le_supFDerivSeminorm fk hfk (γ t) (z - y) k).trans
        ((hmd_diff (γ t)).trans_eq (by ring)))
    have hen : ENNReal.ofReal |fk k (y + u₀) - fk k (z + u₀)| ≤
        ENNReal.ofReal (supFDerivSeminorm fk hfk x (y - z) + (ε / 2) * R) := by
      rw [abs_sub_comm, ← Real.eNorm_eq_ofReal_abs, hftc]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hderiv_ae).trans ?_)
      have hm_γ : Measurable fun a ↦ ENNReal.ofReal (φ m₀ (γ a)) :=
        ENNReal.measurable_ofReal.comp ((hφ_meas m₀).comp hγ_lip.continuous.measurable)
      rw [lintegral_add_left measurable_const, lintegral_const, hνI_univ, mul_one,
        lintegral_const_mul _ hm_γ]
      exact (add_le_add_right (mul_le_mul_right hgu₀.le _) _).trans_eq (by
        rw [← ENNReal.ofReal_mul hR_pos.le,
          ← ENNReal.ofReal_add (add_nonneg (apply_nonneg _ _) (by positivity)) (by positivity)]
        congr 1; ring)
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (apply_nonneg _ _) (by positivity))).1 hen
  have hu₀_norm : ‖u₀‖ ≤ r₀ := mem_closedBall_zero_iff.1 hu₀B
  have hfy : dist (f y) (f (y + u₀)) ≤ (L : ℝ) * r₀ :=
    (hf.dist_le_mul y (y + u₀)).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hu₀_norm) (NNReal.coe_nonneg L))
  have hfz : dist (f (z + u₀)) (f z) ≤ (L : ℝ) * r₀ :=
    (hf.dist_le_mul (z + u₀) z).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hu₀_norm) (NNReal.coe_nonneg L))
  have h2Lr₀ : 2 * ((L : ℝ) * r₀) ≤ (ε / 4) * R := by
    dsimp [r₀]; exact (by ring : 2 * ((L : ℝ) * (η₁ * R)) = (2 * (L : ℝ) * η₁) * R).trans_le
      (mul_le_mul_of_nonneg_right h2Lη₁ hR_pos.le)
  have h34 : (ε / 2) * R + (ε / 4) * R ≤ ε * R := by nlinarith
  linarith [dist_triangle (f y) (f (y + u₀)) (f z),
    dist_triangle (f (y + u₀)) (f (z + u₀)) (f z)]

/-- **Kirchheim's metric Rademacher theorem** (Kirchheim 1994, Theorem 2): every Lipschitz map
`f : E → X` from a finite-dimensional real normed Borel space into a pseudometric space is metric
differentiable almost everywhere with respect to every additive Haar measure `μ` on `E`. -/
theorem LipschitzWith.ae_metricDifferentiableAt {X : Type*} [PseudoMetricSpace X]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → X} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∀ᵐ x ∂μ, MetricDifferentiableAt f x := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let fk : ℕ → E → ℝ := fun k y ↦ TauCeti.kuratowskiEmbedding (f 0) (f y) (f (d k))
  have hfk_sub (k : ℕ) (y z : E) :
      fk k y - fk k z = dist (f y) (f (d k)) - dist (f z) (f (d k)) := by simp [fk]
  have hfk (k : ℕ) : LipschitzWith L (fk k) := LipschitzWith.of_dist_le_mul fun y z ↦ by
    rw [Real.dist_eq, hfk_sub]
    exact (abs_dist_sub_le (f y) (f z) (f (d k))).trans (hf.dist_le_mul y z)
  have hdist_le (y z : E) (k : ℕ) : |fk k y - fk k z| ≤ dist (f y) (f z) := by
    rw [hfk_sub]; exact abs_dist_sub_le (f y) (f z) (f (d k))
  have hsup (y z : E) : dist (f y) (f z) ≤ ⨆ k : ℕ, |fk k y - fk k z| := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hd z) _
      (by positivity : 0 < ε / (2 * ((L : ℝ) + 1)))
    have hp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hdk : dist (f (d k)) (f z) ≤ ε / 2 := (hf.dist_le_mul _ _).trans
      ((mul_le_mul (by linarith [NNReal.coe_nonneg L]) (by rw [dist_comm]; exact hk.le)
        dist_nonneg hp.le).trans_eq (by field_simp :
          ((L : ℝ) + 1) * (ε / (2 * ((L : ℝ) + 1))) = ε / 2))
    have hbdd : BddAbove (range fun j : ℕ ↦ |fk j y - fk j z|) :=
      ⟨dist (f y) (f z), by rintro _ ⟨j, rfl⟩; exact hdist_le y z j⟩
    have h2 : dist (f y) (f (d k)) - dist (f z) (f (d k)) ≤ |fk k y - fk k z| := by
      rw [hfk_sub]; exact le_abs_self _
    linarith [dist_triangle (f y) (f (d k)) (f z), dist_comm (f z) (f (d k)), le_ciSup hbdd k]
  let D : Set E := ⋂ k : ℕ, {w : E | DifferentiableAt ℝ (fk k) w}
  have hDm : MeasurableSet D :=
    MeasurableSet.iInter fun k ↦ measurableSet_of_differentiableAt ℝ (fk k)
  have hD_ae : ∀ᵐ x ∂μ, x ∈ D := by
    rw [eventually_iff_exists_mem]; refine ⟨D, ?_, fun _ hx ↦ hx⟩
    rw [mem_ae_iff, compl_iInter]
    exact measure_iUnion_null fun k ↦ ae_iff.1 ((hfk k).ae_differentiableAt (μ := μ))
  obtain ⟨vm, hvm⟩ := TopologicalSpace.exists_dense_seq E
  have hloc (m : ℕ) : LocallyIntegrable (fun w ↦ supFDerivSeminorm fk hfk w (vm m)) μ :=
    (memLp_top_of_bound (measurable_supFDerivSeminorm_apply fk hfk (vm m)).aestronglyMeasurable
      (L * ‖vm m‖) (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (apply_nonneg _ _)]
        exact supFDerivSeminorm_le fk hfk w (vm m))).locallyIntegrable le_top
  have hleb_ae : ∀ᵐ x ∂μ, ∀ m : ℕ, Tendsto (fun ρ ↦ ⨍ w in closedBall x ρ,
      ‖supFDerivSeminorm fk hfk w (vm m) - supFDerivSeminorm fk hfk x (vm m)‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.2 fun m ↦ IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub μ (hloc m)
  filter_upwards [hD_ae, hleb_ae] with x hxD hx_leb
  refine ⟨supFDerivSeminorm fk hfk x, hasMetricDerivAt_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hlow⟩ := kirchheim_lower_bound fk hfk hdist_le (fun k ↦ (mem_iInter.1 hxD) k) hε
  obtain ⟨δ₂, hδ₂, hupp⟩ := kirchheim_upper_bound μ hf fk hfk hsup hDm (ae_iff.1 hD_ae)
    (fun w hw k ↦ (mem_iInter.1 hw) k) vm hvm hx_leb hε
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y z hy hz ↦ abs_le.2
    ⟨by linarith [hlow (hy.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))],
      hupp (hy.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _))⟩⟩
end MetricRademacher

/-! ### 3. Nullity of the Degenerate Metric-Derivative Image -/

namespace LipschitzWith

/-- **Nullity of the degenerate metric-derivative image** (Kirchheim 1994, Lemma 7; Federer
2.10.18(1)): for any Lipschitz map `f : EuclideanSpace ℝ (Fin n) → X` into a metric Borel space,
the image of the locus where `f` is metric differentiable with non-trivial kernel has
`n`-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_image_singular_eq_zero {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : EuclideanSpace ℝ (Fin n) → X} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    μH[(n : ℝ)] (f '' {x | MetricDifferentiableAt f x ∧ ∃ v ≠ 0, metricDeriv f x v = 0}) = 0 := by
  classical
  rcases n with _ | d
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    suffices h0 : {x : EuclideanSpace ℝ (Fin 0) |
        MetricDifferentiableAt f x ∧ ∃ v ≠ 0, metricDeriv f x v = 0} = ∅ by rw [h0]; simp
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, v, hv, _⟩; exact hv (Subsingleton.elim v 0)
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S : Set E := {x | MetricDifferentiableAt f x ∧ ∃ v ≠ 0, metricDeriv f x v = 0}
  rw [show f '' S = ⋃ R : ℕ, f '' (S ∩ closedBall 0 R) by
    ext y; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⌈‖x‖⌉₊, x, ⟨hx, Nat.le_ceil _⟩, hxy⟩,
      fun ⟨_, x, ⟨hx, _⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩]
  refine measure_iUnion_null fun R ↦ ?_
  let S₀ : Set E := S ∩ closedBall 0 R
  choose b hb0 using fun a : S₀ ↦ show ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ E,
      metricDeriv f a.val (b 0) = 0 by
    obtain ⟨v, hv_ne, hv0⟩ := a.property.1.2; let e : E := ‖v‖⁻¹ • v
    have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
    have hon : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ e) := by
      rw [orthonormal_iff_ite]; intro i j; simp only [Subtype.ext
        (i.property.trans j.property.symm),
        ↓reduceIte]
      change @inner ℝ E _ e e = 1; rw [real_inner_self_eq_norm_mul_norm, he_norm, mul_one]
    obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
    exact ⟨b, by rw [hb 0 (mem_singleton 0), map_smul_eq_mul, hv0, mul_zero]⟩
  let η (j : ℕ) : ℝ := 1 / (j + 1 : ℝ); have hη_pos (j : ℕ) : 0 < η j := by positivity
  have hη_le (j : ℕ) : η j ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let M : ℝ := (L : ℝ) + 1; let D₁ : ℝ := ((d + 1 : ℕ) : ℝ)
  have hD₁ : (d : ℝ) ≤ D₁ := by dsimp [D₁]; exact_mod_cast Nat.le_succ d
  let m (j : ℕ) : ℕ := ⌈10 * M * D₁ / η j⌉₊ + 1; have hm_pos (j : ℕ) : 0 < m j := Nat.succ_pos _
  choose δ hδ_pos hδ_md using fun (j : ℕ) (a : S₀) ↦
    hasMetricDerivAt_iff.1 a.property.1.1.hasMetricDerivAt (η j) (hη_pos j)
  let r (j : ℕ) (a : S₀) : ℝ := min 1 (δ j a / 6)
  have hr_pos (j : ℕ) (a : S₀) : 0 < r j a := lt_min one_pos (div_pos (hδ_pos j a) (by norm_num))
  have hr_le (j : ℕ) (a : S₀) : r j a ≤ 1 := min_le_left _ _
  choose u _ hu_disj hu_cov using fun j : ℕ ↦
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (univ : Set S₀)
      (fun a : S₀ ↦ a.val) (r j) 1 (fun a _ ↦ hr_le j a) 5 (by norm_num)
  have (j : ℕ) : Countable (u j) := ((hu_disj j).countable_of_nonempty_interior fun a _ ↦
    ⟨a.val, mem_interior.2 ⟨ball a.val (r j a), ball_subset_closedBall, isOpen_ball,
      mem_ball_self (hr_pos j a)⟩⟩).to_subtype
  let ι (j : ℕ) := Σ _ : u j, Fin d → Fin (m j); have (j : ℕ) : Countable (ι j) := inferInstance
  let P (j : ℕ) (idx : ι j) : Set E :=
    {y ∈ closedBall idx.1.val.val (5 * r j idx.1.val) | ∀ i : Fin d,
    (idx.2 i : ℝ) * (10 * r j idx.1.val / m j) ≤
      @inner ℝ E _ (b idx.1.val i.succ) (y - idx.1.val.val) + 5 * r j idx.1.val ∧
    @inner ℝ E _ (b idx.1.val i.succ) (y - idx.1.val.val) + 5 * r j idx.1.val ≤
      ((idx.2 i : ℝ) + 1) * (10 * r j idx.1.val / m j)}
  let t (j : ℕ) (idx : ι j) : Set X := f '' P j idx
  have hdiam_piece (j : ℕ) (idx : ι j) :
      ediam (t j idx) ≤ ENNReal.ofReal (11 * η j * r j idx.1.val) := by
    refine Metric.ediam_le_of_forall_dist_le fun fy hfy fz hfz ↦ ?_
    rcases hfy with ⟨y, hy, rfl⟩; rcases hfz with ⟨z, hz, rfl⟩
    set a := idx.1.val; set r₀ := r j a; have hr₀ : 0 < r₀ := hr_pos j a
    have hyB : ‖y - a.val‖ ≤ 5 * r₀ := mem_closedBall_iff_norm.1 hy.1
    have hzB : ‖z - a.val‖ ≤ 5 * r₀ := mem_closedBall_iff_norm.1 hz.1
    have h5lt : 5 * r₀ < δ j a := by
      have : r₀ ≤ δ j a / 6 := min_le_right _ _; linarith [hδ_pos j a]
    have hmd_yz := hδ_md j a (hyB.trans_lt h5lt) (hzB.trans_lt h5lt)
    let w : E := ∑ i : Fin d, (@inner ℝ E _ (b a i.succ) (y - z)) • b a i.succ
    have hw_norm : ‖w‖ ≤ (d : ℝ) * (10 * r₀ / m j) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 10 * r₀ / m j)
        fun i _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul]))
      rw [norm_smul, (b a).orthonormal.1 i.succ, mul_one, Real.norm_eq_abs,
        show @inner ℝ E _ (b a i.succ) (y - z) = (@inner ℝ E _ (b a i.succ) (y - a.val) + 5 * r₀) -
            (@inner ℝ E _ (b a i.succ) (z - a.val) + 5 * r₀) by
          rw [show y - z = (y - a.val) - (z - a.val) by abel, inner_sub_right]; ring]
      exact abs_le.2 ⟨by linarith [(hy.2 i).1, (hz.2 i).2], by linarith [(hy.2 i).2, (hz.2 i).1]⟩
    have hLw : (L : ℝ) * ‖w‖ ≤ η j * r₀ := by
      have hm_ge : 10 * M * D₁ / η j ≤ m j :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hm0 : (0 : ℝ) < m j := by exact_mod_cast hm_pos j
      have := (div_le_iff₀ (hη_pos j)).1 hm_ge
      exact ((mul_le_mul (by dsimp [M]; linarith [NNReal.coe_nonneg L])
        (hw_norm.trans (mul_le_mul_of_nonneg_right hD₁ (by positivity)))
        (norm_nonneg w) (by dsimp [M, D₁]; positivity)).trans_eq (by ring :
          M * (D₁ * (10 * r₀ / m j)) = (10 * M * D₁ * r₀) / m j)).trans
        ((div_le_iff₀ hm0).2 (by nlinarith [hr₀]))
    have hmd_le : metricDeriv f a.val (y - z) ≤ η j * r₀ := by
      rw [show y - z = (@inner ℝ E _ (b a 0) (y - z)) • b a 0 + w by
        conv_lhs => rw [← (b a).sum_repr' (y - z), Fin.sum_univ_succ]]
      exact ((map_add_le_add _ _ _).trans_eq (by rw [map_smul_eq_mul, hb0 a, mul_zero,
        zero_add])).trans
          ((HasMetricDerivAt.le_mul_norm hf a.property.1.1.hasMetricDerivAt w).trans hLw)
    nlinarith [(abs_le.1 hmd_yz).2, hη_pos j]
  have hcover_j (j : ℕ) : f '' S₀ ⊆ ⋃ idx : ι j, t j idx := by
    rintro _ ⟨x, hxS₀, rfl⟩
    obtain ⟨a, ha_u, hx_sub⟩ := hu_cov j ⟨x, hxS₀⟩ (mem_univ _)
    have hx_ball := hx_sub (mem_closedBall_self (hr_pos j ⟨x, hxS₀⟩).le)
    choose q hq using fun i : Fin d ↦ show ∃ qi : Fin (m j),
        (qi : ℝ) * (10 * r j a / m j) ≤ @inner ℝ E _ (b a i.succ) (x - a.val) + 5 * r j a ∧
        @inner ℝ E _ (b a i.succ) (x - a.val) + 5 * r j a ≤ ((qi : ℝ) + 1) * (10 * r j a / m j) by
      set step : ℝ := 10 * r j a / m j
      have hstep : 0 < step := div_pos (by linarith [hr_pos j a]) (by exact_mod_cast hm_pos j)
      have hin : |@inner ℝ E _ (b a i.succ) (x - a.val)| ≤ 5 * r j a :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [(b a).orthonormal.1 i.succ, one_mul]; exact mem_closedBall_iff_norm.1 hx_ball)
      set val : ℝ := @inner ℝ E _ (b a i.succ) (x - a.val) + 5 * r j a
      have hval_le : val ≤ (m j : ℝ) * step := by
        dsimp [val, step]
        rw [mul_div_cancel₀ _ (by exact_mod_cast (hm_pos j).ne')]; linarith [abs_le.1 hin]
      set s : ℝ := val / step
      have hs0 : 0 ≤ s := div_nonneg (by dsimp [val]; linarith [abs_le.1 hin]) hstep.le
      have hsm : s ≤ m j := (div_le_iff₀ hstep).2 hval_le
      let k : ℕ := min ⌊s⌋₊ (m j - 1)
      have hk1 : (k : ℝ) * step ≤ val :=
        (mul_le_mul_of_nonneg_right ((by exact_mod_cast min_le_left ⌊s⌋₊ (m j - 1) :
          (k : ℝ) ≤ ⌊s⌋₊).trans (Nat.floor_le hs0)) hstep.le).trans_eq
          (div_mul_cancel₀ val hstep.ne')
      have hk2 : val ≤ ((k : ℝ) + 1) * step := by
        refine (div_mul_cancel₀ val hstep.ne').symm.le.trans
          (mul_le_mul_of_nonneg_right ?_ hstep.le)
        by_cases hlt : ⌊s⌋₊ ≤ m j - 1
        · rw [show k = ⌊s⌋₊ from min_eq_left hlt]; exact (Nat.lt_floor_add_one s).le
        · have h1 : (k : ℝ) + 1 = m j := by
            rw [show k = m j - 1 from min_eq_right (by omega), Nat.cast_sub (hm_pos j)]; ring
          linarith
      exact ⟨⟨k, (min_le_right _ _).trans_lt (Nat.sub_lt (hm_pos j) zero_lt_one)⟩, hk1, hk2⟩
    exact mem_iUnion.2 ⟨⟨⟨a, ha_u⟩, q⟩, x, ⟨hx_ball, hq⟩, rfl⟩
  have hsum_balls (j : ℕ) :
      ∑' p : u j, ENNReal.ofReal (2 * r j p.val) ^ (d + 1) ≤ (2 * (R + 1 : ℝ≥0∞)) ^ (d + 1) := by
    let Bu (p : u j) : Set E := closedBall p.val.val (r j p.val)
    have hdisj_sub : Pairwise (Disjoint on Bu) :=
      fun p₁ p₂ hne ↦ hu_disj j p₁.property p₂.property (Subtype.coe_ne_coe.2 hne)
    calc ∑' p : u j, ENNReal.ofReal (2 * r j p.val) ^ (d + 1)
        = ∑' p : u j, μH[D₁] (Bu p) := tsum_congr fun p ↦ by
          simpa [E, D₁, Bu, finrank_euclideanSpace_fin, ENNReal.ofReal_mul zero_le_two] using
            (Measure.hausdorffMeasure_closedBall_normed p.val.val (hr_pos j p.val).le).symm
      _ = μH[D₁] (⋃ p : u j, Bu p) :=
          (measure_iUnion hdisj_sub fun _ ↦ measurableSet_closedBall).symm
      _ ≤ μH[D₁] (closedBall (0 : E) (R + 1)) := measure_mono <| iUnion_subset fun p y hy ↦ by
          rw [mem_closedBall_zero_iff]
          have hpR : ‖p.val.val‖ ≤ R := mem_closedBall_zero_iff.1 p.val.property.2
          have hy_p : ‖y - p.val.val‖ ≤ 1 := (mem_closedBall_iff_norm.1 hy).trans (hr_le j p.val)
          have htri : ‖y‖ ≤ ‖y - p.val.val‖ + ‖p.val.val‖ := by
            simpa [sub_add_cancel] using _root_.norm_add_le (y - p.val.val) p.val.val
          linarith
      _ = (2 * (R + 1 : ℝ≥0∞)) ^ (d + 1) := by
          simpa [E, D₁, finrank_euclideanSpace_fin, ENNReal.ofReal_add (Nat.cast_nonneg R)
            zero_le_one] using Measure.hausdorffMeasure_closedBall_normed (0 : E)
              (by positivity : (0 : ℝ) ≤ R + 1)
  let K₀ : ℝ := 10 * M * D₁ + 2; have hK₀_pos : 0 ≤ K₀ := by dsimp [K₀, M, D₁]; positivity
  have hm_eta (j : ℕ) : (m j : ℝ) * η j ≤ K₀ := by
    have hceil : (⌈10 * M * D₁ / η j⌉₊ : ℝ) ≤ 10 * M * D₁ / η j + 1 :=
      (Nat.ceil_lt_add_one (by dsimp [M, D₁]; positivity)).le
    have hm_le : (m j : ℝ) ≤ 10 * M * D₁ / η j + 2 := by
      rw [show (m j : ℝ) = (⌈10 * M * D₁ / η j⌉₊ : ℝ) + 1 by simp [m]]; linarith
    have hmul := mul_le_mul_of_nonneg_right hm_le (hη_pos j).le
    rw [add_mul, div_mul_cancel₀ _ (hη_pos j).ne'] at hmul; dsimp [K₀]; nlinarith [hη_le j]
  let B (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((11 : ℝ) ^ (d + 1) * K₀ ^ d * η j) * (2 * (R + 1 : ℝ≥0∞)) ^ (d + 1)
  have hsum_j (j : ℕ) : ∑' idx : ι j, ediam (t j idx) ^ D₁ ≤ B j := by
    rw [tsum_sigma']; refine (tsum_le_tsum fun p : u j ↦ ?_).trans
      (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hsum_balls j) _)
    have hr0 : 0 ≤ r j p.val := (hr_pos j p.val).le
    have hprod0 : 0 ≤ 11 * η j * r j p.val :=
      mul_nonneg (mul_nonneg (by norm_num) (hη_pos j).le) hr0
    rw [tsum_fintype]
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (11 * η j * r j p.val) ^ (d + 1))
      fun q _ ↦ by
        dsimp [D₁]; rw [ENNReal.rpow_natCast]
        exact pow_le_pow_left (hdiam_piece j ⟨p, q⟩) (d + 1)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_pow hprod0, ← ENNReal.ofReal_natCast (m j ^ d), Nat.cast_pow,
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * r j p.val),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hK₀_pos d))
        (hη_pos j).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ((m j : ℝ) * η j) ^ d ≤ K₀ ^ d :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (hη_pos j).le) (hm_eta j) d
    have h3 : (r j p.val) ^ (d + 1) ≤ (2 * r j p.val) ^ (d + 1) :=
      pow_le_pow_left₀ hr0 (by linarith) (d + 1)
    exact (by ring : (m j : ℝ) ^ d * (11 * η j * r j p.val) ^ (d + 1) =
      (11 : ℝ) ^ (d + 1) * ((m j : ℝ) * η j) ^ d * η j * (r j p.val) ^ (d + 1)).trans_le (by gcongr)
  have hη_tend : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr_tend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (11 * η j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hη_tend.const_mul 11)
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((11 : ℝ) ^ (d + 1) * K₀ ^ d * η j))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hη_tend.const_mul ((11 : ℝ) ^ (d + 1) * K₀ ^ d))
    simpa [B] using ENNReal.Tendsto.mul_const h1
      (Or.inr (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top R, ENNReal.one_ne_top⟩))))
  have hlim := hausdorffMeasure_le_liminf_tsum D₁ (f '' S₀)
    (fun j : ℕ ↦ ENNReal.ofReal (11 * η j)) hr_tend t
    (Eventually.of_forall fun j idx ↦ (hdiam_piece j idx).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hη_pos j).le) (hr_le j idx.1.val))))
    (Eventually.of_forall hcover_j)
  exact nonpos_iff_eq_zero.1 ((hlim.trans
    (liminf_le_liminf (Eventually.of_forall hsum_j))).trans_eq hB_tend.liminf_eq)

end LipschitzWith
