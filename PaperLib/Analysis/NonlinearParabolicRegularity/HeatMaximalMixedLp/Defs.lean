module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventBounds
public import PaperLib.MeasureTheory.Function.MixedLp
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Vector-Valued Calderón–Zygmund Infrastructure for Mixed-Norm Heat Maximal Regularity

Provides the 1D Banach-valued Calderón–Zygmund theorem at an arbitrary pivot exponent `1 < r < ∞`
and the operator-valued time-kernel Hörmander estimate for the spatial Hessian of the causal heat
resolvent `G_λ = (∂_t + λ - Δ)⁻¹`, used by `HeatMaximalMixedLp` to prove whole-space,
finite-interval, and spatially localized mixed-norm `L^m_t L^r_x` maximal regularity.

## Main declarations

* `PDE.eLpNorm_le_of_hormander_lp`: vector-valued Calderón–Zygmund strong type `(m, m)`
  (`1 < m < r`) from `L^r` boundedness and Hörmander's kernel condition.
* `PDE.hessSliceKernel`, `PDE.hessTimeKernelOp`: spatial Hessian slice kernel and
  its `L^r(ℝ^N)` convolution operator.
* `PDE.stronglyMeasurable_hessTimeKernelOp_sub`: strong measurability of the 1D time
  difference kernel.
* `PDE.exists_hormander_hessTimeKernelOp`: uniform-in-`λ` 1D Hörmander bound for
  `hessTimeKernelOp`.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE Real TopologicalSpace
open scoped Convolution ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

namespace PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Vector-Valued Calderón–Zygmund Theorem at Pivot Exponent `1 < r < ∞` -/

section VectorCZ

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- `L^r` bound on the Calderón–Zygmund good part: `‖g‖_r^r ≤ (2^n t)^{r - 1} ‖f‖_1`. -/
private theorem rpow_eLpNorm_calderonZygmundGood_le {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrt : r ≠ ⊤)
    {f : (ι → ℝ) → E} (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0) :
    eLpNorm (calderonZygmundGood f t) r volume ^ r.toReal ≤
      (2 ^ Fintype.card ι * t) ^ (r.toReal - 1) * ∫⁻ x, ‖f x‖ₑ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hr1_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr1
  have hrsub : 0 ≤ r.toReal - 1 := sub_nonneg.2 hr1_real
  have hg := aestronglyMeasurable_calderonZygmundGood hf.1 t
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hg, one_div,
    ENNReal.rpow_inv_rpow hr_pos.ne']
  calc ∫⁻ x, ‖calderonZygmundGood f t x‖ₑ ^ r.toReal
      ≤ ∫⁻ x, (2 ^ Fintype.card ι * t) ^ (r.toReal - 1) * ‖calderonZygmundGood f t x‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_enorm_calderonZygmundGood_le hf ht] with x hx
        have hsplit : r.toReal = (r.toReal - 1) + 1 := by ring
        conv_lhs => rw [hsplit]
        rw [ENNReal.rpow_add_of_nonneg _ _ hrsub zero_le_one, ENNReal.rpow_one]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hx hrsub) _
    _ = (2 ^ Fintype.card ι * t) ^ (r.toReal - 1) * ∫⁻ x, ‖calderonZygmundGood f t x‖ₑ :=
        lintegral_const_mul'' _ hg.eNorm
    _ ≤ (2 ^ Fintype.card ι * t) ^ (r.toReal - 1) * ∫⁻ x, ‖f x‖ₑ :=
        mul_le_mul_right (lintegral_enorm_calderonZygmundGood_le f t) _

omit [CompleteSpace E] in
/-- The good part of an integrable function at finite positive height lies in `L^r`
(`1 ≤ r < ∞`). -/
private theorem memLp_calderonZygmundGood {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrt : r ≠ ⊤)
    {f : (ι → ℝ) → E} (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ⊤) :
    MemLp (calderonZygmundGood f t) r volume := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hr1_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr1
  have h1 : (2 ^ Fintype.card ι * t) ^ (r.toReal - 1) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hr1_real)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ht')
  have h2 : eLpNorm (calderonZygmundGood f t) r volume ^ r.toReal < ⊤ :=
    (rpow_eLpNorm_calderonZygmundGood_le hr1 hrt hf ht).trans_lt (ENNReal.mul_lt_top h1 hf.2)
  rw [memLp_iff_eLpNorm_of_ne_zero hr0]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hr_pos] at h2
  exact lt_irrefl ⊤ h2

omit [Nonempty ι] in
/-- Volume of the dilated ball around a dyadic cube. -/
private theorem volume_closedBall_dyadicCube_le' (c : ℝ) (k : ℤ) (m : ι → ℤ) :
    volume (closedBall (fun i => ((m i : ℝ) + 2⁻¹) * 2 ^ k) (c * (2 ^ k / 2))) ≤
      ENNReal.ofReal c ^ Fintype.card ι * volume (dyadicCube k m) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [closedBall_eq_empty.2 (mul_neg_of_neg_of_pos hc (by positivity)), measure_empty]
    exact zero_le
  have hr : (2 : ℝ) * (c * (2 ^ k / 2)) = c * 2 ^ k := by ring
  rw [Real.volume_pi_closedBall _ (by positivity), volume_dyadicCube, hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc]

omit [Nonempty ι] in
/-- Measure bound on the union of dilated balls around the Calderón–Zygmund cubes. -/
private theorem mul_volume_biUnion_closedBall_le' (c : ℝ) (g : (ι → ℝ) → ℝ≥0∞) (t : ℝ≥0∞) :
    t * volume (⋃ q ∈ calderonZygmundCubes g t,
        closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2))) ≤
      ENNReal.ofReal c ^ Fintype.card ι * ∫⁻ x, g x := by
  calc _ ≤ t * ∑' q : calderonZygmundCubes g t, volume
        (closedBall (fun i => ((q.val.2 i : ℝ) + 2⁻¹) * 2 ^ q.val.1) (c * (2 ^ q.val.1 / 2))) :=
        mul_le_mul_right (measure_biUnion_le _ (to_countable _) _) _
    _ ≤ t * ∑' q : calderonZygmundCubes g t,
          ENNReal.ofReal c ^ Fintype.card ι * volume (dyadicCube q.val.1 q.val.2) :=
        mul_le_mul_right (tsum_le_tsum fun q => volume_closedBall_dyadicCube_le' c _ _) _
    _ = ENNReal.ofReal c ^ Fintype.card ι *
          (t * volume (⋃ q ∈ calderonZygmundCubes g t, dyadicCube q.1 q.2)) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion (to_countable _)
          pairwiseDisjoint_calderonZygmundCubes fun q _ => measurableSet_dyadicCube q.1 q.2]
        ring
    _ ≤ ENNReal.ofReal c ^ Fintype.card ι * ∫⁻ x, g x :=
        mul_le_mul_right (mul_volume_biUnion_calderonZygmundCubes_le.trans
          (setLIntegral_le_lintegral _ _)) _

omit [CompleteSpace E] [CompleteSpace F] in
/-- Chebyshev bound for the good part under an `L^r`-bounded operator (`1 ≤ r < ∞`). -/
private theorem mul_volume_lt_enorm_calderonZygmundGood_le_lp {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hrt : r ≠ ⊤)
    (T : Lp E r (volume : Measure (ι → ℝ)) →L[ℝ] Lp F r (volume : Measure (ι → ℝ)))
    {f : (ι → ℝ) → E} (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ⊤) :
    t * volume {x | t / 2 <
        ‖T ((memLp_calderonZygmundGood (Fact.out : 1 ≤ r) hrt hf ht ht').toLp _) x‖ₑ} ≤
      2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal * ∫⁻ x, ‖f x‖ₑ := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hr1_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr1
  have hrsub : 0 ≤ r.toReal - 1 := sub_nonneg.2 hr1_real
  set g := (memLp_calderonZygmundGood hr1 hrt hf ht ht').toLp _
  set u := T g
  set V := volume {x | t / 2 < ‖u x‖ₑ}
  have hcheb : (t / 2) ^ r.toReal * V ≤ eLpNorm u r volume ^ r.toReal := by
    have h := mul_meas_ge_le_pow_eLpNorm' (μ := volume) hr0 hrt (f := u) (t / 2)
    have hV : V ≤ volume {x | t / 2 ≤ ‖u x‖ₑ} :=
      measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le)
    exact (mul_le_mul_right hV _).trans h
  have hu : eLpNorm u r volume ^ r.toReal ≤
      ‖T‖ₑ ^ r.toReal * ((2 ^ Fintype.card ι * t) ^ (r.toReal - 1) * ∫⁻ x, ‖f x‖ₑ) := by
    rw [← Lp.eNorm_def]
    calc ‖u‖ₑ ^ r.toReal ≤ (‖T‖ₑ * ‖g‖ₑ) ^ r.toReal :=
          ENNReal.rpow_le_rpow (T.le_opENorm g) hr_pos.le
      _ = ‖T‖ₑ ^ r.toReal * eLpNorm (calderonZygmundGood f t) r volume ^ r.toReal := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, Lp.eNorm_toLp]
      _ ≤ _ := mul_le_mul_right (rpow_eLpNorm_calderonZygmundGood_le hr1 hrt hf ht) _
  have hpow_ne0 : t ^ (r.toReal - 1) ≠ 0 := by
    intro h0
    rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact ht h
    · exact ht' h
  have hpow_ne_top : t ^ (r.toReal - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hrsub ht'
  rw [← ENNReal.mul_le_mul_iff_right hpow_ne0 hpow_ne_top]
  have htr : t ^ (r.toReal - 1) * t = t ^ r.toReal := by
    conv_rhs => rw [show r.toReal = (r.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hrsub zero_le_one, ENNReal.rpow_one]
  have hdiv : t ^ r.toReal = 2 ^ r.toReal * (t / 2) ^ r.toReal := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
      ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  calc t ^ (r.toReal - 1) * (t * V)
      = (t ^ (r.toReal - 1) * t) * V := by ring
    _ = 2 ^ r.toReal * ((t / 2) ^ r.toReal * V) := by rw [htr, hdiv]; ring
    _ ≤ 2 ^ r.toReal * (‖T‖ₑ ^ r.toReal *
          ((2 ^ Fintype.card ι * t) ^ (r.toReal - 1) * ∫⁻ x, ‖f x‖ₑ)) :=
        mul_le_mul_right (hcheb.trans hu) _
    _ = t ^ (r.toReal - 1) *
          (2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal *
            ∫⁻ x, ‖f x‖ₑ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hrsub]
        ring

omit [CompleteSpace F] in
/-- Bad-part `L¹` cancellation outside the union of doubled balls, for an `L^r`-bounded operator. -/
private theorem setLIntegral_compl_enorm_calderonZygmundBad_le_lp {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hrt : r ≠ ⊤)
    (T : Lp E r (volume : Measure (ι → ℝ)) →L[ℝ] Lp F r (volume : Measure (ι → ℝ)))
    {B : ℝ≥0∞} {c : ℝ}
    (hT : ∀ (b : Lp E r (volume : Measure (ι → ℝ))) (y : ι → ℝ) (rad : ℝ),
      (∀ᵐ x, x ∉ closedBall y rad → b x = 0) → ∫ x, b x = 0 →
        ∫⁻ x in (closedBall y (c * rad))ᶜ, ‖T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ)
    (f : Lp E r (volume : Measure (ι → ℝ))) (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0)
    (ht' : t ≠ ⊤) :
    ∫⁻ x in (⋃ q ∈ calderonZygmundCubes (‖f ·‖ₑ) t,
        closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2)))ᶜ,
        ‖T (((Lp.memLp f).sub (memLp_calderonZygmundGood (Fact.out : 1 ≤ r) hrt hf ht ht')).toLp _)
          x‖ₑ ≤
      2 * B * ∫⁻ x, ‖f x‖ₑ := by
  let _ : CompleteSpace E := inferInstance
  set 𝒬 := calderonZygmundCubes (‖f ·‖ₑ) t
  set Ω := ⋃ q ∈ 𝒬, closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2))
  set b : 𝒬 → Lp E r (volume : Measure (ι → ℝ)) := fun q =>
    (memLp_calderonZygmundBad (Lp.memLp f) q.val).toLp _
  have hsum := Lp.ae_enorm_le_tsum_enorm_of_hasSum <| T.hasSum <|
    hasSum_toLp_calderonZygmundBad hrt (Lp.memLp f)
      (memLp_calderonZygmundGood (Fact.out : 1 ≤ r) hrt hf ht ht')
  have hb (q : 𝒬) : ∫⁻ x in (closedBall (fun i => ((q.val.2 i : ℝ) + 2⁻¹) * 2 ^ q.val.1)
      (c * (2 ^ q.val.1 / 2)))ᶜ, ‖T (b q) x‖ₑ ≤
        B * (2 * ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖f x‖ₑ) := by
    have hcoe := (memLp_calderonZygmundBad (Lp.memLp f) q.val).coeFn_toLp
    refine (hT (b q) _ _ ?_ ?_).trans (mul_le_mul_right ?_ _)
    · filter_upwards [hcoe] with x hx hxb
      rw [hx]
      exact calderonZygmundBad_of_notMem fun hxc => hxb (dyadicCube_subset_closedBall _ _ hxc)
    · rw [integral_congr_ae hcoe, integral_calderonZygmundBad]
    · rw [lintegral_congr_ae (hcoe.mono fun x hx => congrArg (‖·‖ₑ) hx)]
      exact lintegral_enorm_calderonZygmundBad_le _ _
  calc ∫⁻ x in Ωᶜ, ‖T (((Lp.memLp f).sub
          (memLp_calderonZygmundGood (Fact.out : 1 ≤ r) hrt hf ht ht')).toLp _) x‖ₑ
      ≤ ∫⁻ x in Ωᶜ, ∑' q : 𝒬, ‖T (b q) x‖ₑ := lintegral_mono_ae (ae_restrict_of_ae hsum)
    _ = ∑' q : 𝒬, ∫⁻ x in Ωᶜ, ‖T (b q) x‖ₑ :=
        lintegral_tsum fun q => (Lp.aestronglyMeasurable _).eNorm.restrict
    _ ≤ ∑' q : 𝒬, B * (2 * ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖f x‖ₑ) :=
        tsum_le_tsum fun q => (lintegral_mono_set
          (compl_subset_compl.2 (subset_biUnion_of_mem (u := fun q : ℤ × (ι → ℤ) =>
            closedBall (fun i => ((q.2 i : ℝ) +
                2⁻¹) * 2 ^ q.1) (c * (2 ^ q.1 / 2))) q.property))).trans
          (hb q)
    _ = 2 * B * ∫⁻ x in ⋃ q ∈ 𝒬, dyadicCube q.1 q.2, ‖f x‖ₑ := by
        rw [lintegral_biUnion (to_countable _) (fun q _ => measurableSet_dyadicCube q.1 q.2)
          pairwiseDisjoint_calderonZygmundCubes, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun q => by ring
    _ ≤ 2 * B * ∫⁻ x, ‖f x‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Weak type `(1, 1)` from `L^r`-boundedness and Hörmander cancellation** (`1 ≤ r < ∞`). -/
theorem mul_volume_lt_enorm_le_of_hormander_lp {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (T : Lp E r (volume : Measure (ι → ℝ)) →L[ℝ] Lp F r (volume : Measure (ι → ℝ)))
    {K : (ι → ℝ) → (ι → ℝ) → E →L[ℝ] F} (hK : StronglyMeasurable (Function.uncurry K))
    {B : ℝ≥0∞} (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B)
    (hrep : ∀ (b : Lp E r (volume : Measure (ι → ℝ))) (y : ι → ℝ) (rad : ℝ),
      (∀ᵐ x, x ∉ closedBall y rad → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y rad → T b x = ∫ z, K x z (b z))
    (f : Lp E r (volume : Measure (ι → ℝ))) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤
      (2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal +
        2 ^ Fintype.card ι + 4 * B) * ∫⁻ x, ‖f x‖ₑ := by
  set I := ∫⁻ x, ‖f x‖ₑ
  rcases eq_or_ne I ⊤ with hI | hI
  · rcases eq_or_ne t 0 with rfl | ht
    · simp
    have hpos : (2 ^ Fintype.card ι : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne : 2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal +
        2 ^ Fintype.card ι + 4 * B ≠ 0 := by
      intro h0
      have := add_eq_zero.1 h0
      exact hpos (add_eq_zero.1 this.1).2
    rw [hI, ENNReal.mul_top hne]
    exact le_top
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ⊤ with rfl | ht'
  · simp
  have hf : Integrable f := ⟨Lp.aestronglyMeasurable f, hasFiniteIntegral_iff_eNorm.2 hI.lt_top⟩
  have hcancel : ∀ (b : Lp E r (volume : Measure (ι → ℝ))) (y : ι → ℝ) (rad : ℝ),
      (∀ᵐ x, x ∉ closedBall y rad → b x = 0) → ∫ x, b x = 0 →
        ∫⁻ x in (closedBall y (2 * rad))ᶜ, ‖T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ := fun b y rad hs hm => by
    have : IsFiniteMeasure (volume.restrict (closedBall y rad)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hb : Integrable b := IntegrableOn.integrable_of_ae_notMem_eq_zero
      (((Lp.memLp b).restrict _).integrable Fact.out) hs
    exact setLIntegral_compl_closedBall_enorm_le_of_hormander hK hB hb hs hm (hrep b y rad hs)
  have hg := memLp_calderonZygmundGood (Fact.out : 1 ≤ r) hrt hf ht ht'
  set g := hg.toLp _
  set b := ((Lp.memLp f).sub hg).toLp _
  set Ω := ⋃ q ∈ calderonZygmundCubes (‖f ·‖ₑ) t,
    closedBall (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1) (2 * (2 ^ q.1 / 2))
  have hΩ : MeasurableSet Ω :=
    .biUnion (to_countable _) fun q _ => isClosed_closedBall.measurableSet
  have hfgb : f = g + b := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add g b, hg.coeFn_toLp, ((Lp.memLp f).sub hg).coeFn_toLp]
      with x hx hgx hbx
    rw [hx, Pi.add_apply, hgx, hbx, Pi.sub_apply, add_sub_cancel]
  have hsub : {x | t < ‖T f x‖ₑ} ≤ᵐ[volume]
      {x | t / 2 < ‖T g x‖ₑ} ∪ Ω ∪ ({x | t / 2 < ‖T b x‖ₑ} ∩ Ωᶜ) := by
    filter_upwards [Lp.coeFn_add (T g) (T b)] with x hx hxt
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_or, not_and,
      not_not, not_lt] at hnot hxt
    obtain ⟨⟨hgx, hxΩ⟩, hbx⟩ := hnot
    refine (hxt.trans_le ?_).false
    rw [hfgb, map_add, hx, Pi.add_apply, ← ENNReal.add_halves t]
    exact (eNorm_add_le _ _).trans (add_le_add hgx (not_lt.1 fun h => hxΩ (hbx h)))
  have hgood : t * volume {x | t / 2 < ‖T g x‖ₑ} ≤
      2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal * I :=
    mul_volume_lt_enorm_calderonZygmundGood_le_lp hrt T hf ht ht'
  have hΩbd : t * volume Ω ≤ 2 ^ Fintype.card ι * I := by
    simpa [ENNReal.ofReal_ofNat] using mul_volume_biUnion_closedBall_le' 2 (fun x => ‖f x‖ₑ) t
  have hbad : t * volume ({x | t / 2 < ‖T b x‖ₑ} ∩ Ωᶜ) ≤ 4 * B * I := by
    have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    rw [← Measure.restrict_apply' hΩ.compl]
    nth_rewrite 1 [ht2]
    rw [mul_assoc]
    calc 2 * (t / 2 * volume.restrict Ωᶜ {x | t / 2 < ‖T b x‖ₑ})
        ≤ 2 * ∫⁻ x in Ωᶜ, ‖T b x‖ₑ := mul_le_mul_right ((mul_le_mul_right
          (measure_mono (ofPred_subset_ofPred.2 fun _ hx => hx.le)) _).trans
            (mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable _).eNorm.restrict _)) _
      _ ≤ 2 * (2 * B * I) := mul_le_mul_right
          (setLIntegral_compl_enorm_calderonZygmundBad_le_lp hrt T hcancel f hf ht ht') _
      _ = 4 * B * I := by ring
  calc t * volume {x | t < ‖T f x‖ₑ}
      ≤ t * volume {x | t / 2 < ‖T g x‖ₑ} + t * volume Ω +
          t * volume ({x | t / 2 < ‖T b x‖ₑ} ∩ Ωᶜ) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right ((measure_mono_ae hsub).trans <| (measure_union_le _ _).trans <|
          add_le_add_left (measure_union_le _ _) _) _
    _ ≤ 2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal * I +
          2 ^ Fintype.card ι * I + 4 * B * I := add_le_add (add_le_add hgood hΩbd) hbad
    _ = (2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal +
          2 ^ Fintype.card ι + 4 * B) * I := by ring

/-- **Strong type `(m, m)` for `1 < m < r`** from `L^r` boundedness and Hörmander's condition. -/
theorem eLpNorm_le_of_hormander_lp {r m : ℝ≥0∞} [Fact (1 ≤ r)]
    (hm1 : 1 < m) (hmr : m < r) (hrt : r ≠ ⊤)
    (T : Lp E r (volume : Measure (ι → ℝ)) →L[ℝ] Lp F r (volume : Measure (ι → ℝ)))
    {K : (ι → ℝ) → (ι → ℝ) → E →L[ℝ] F} (hK : StronglyMeasurable (Function.uncurry K))
    {B : ℝ≥0∞} (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B)
    (hrep : ∀ (b : Lp E r (volume : Measure (ι → ℝ))) (y : ι → ℝ) (rad : ℝ),
      (∀ᵐ x, x ∉ closedBall y rad → b x = 0) →
        ∀ᵐ x, x ∉ closedBall y rad → T b x = ∫ z, K x z (b z))
    (f : Lp E r (volume : Measure (ι → ℝ))) :
    eLpNorm (T f) m volume ≤
      (ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
          (2 * (2 ^ r.toReal * (2 ^ Fintype.card ι) ^ (r.toReal - 1) * ‖T‖ₑ ^ r.toReal +
            2 ^ Fintype.card ι + 4 * B)) +
        ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) *
          (2 ^ r.toReal * ‖T‖ₑ ^ r.toReal)) ^ (1 / m.toReal) * eLpNorm f m volume := by
  have h := ContinuousLinearMap.eLpNorm_le_of_rpow_mul_meas_lt_le T zero_lt_one hm1 hmr hrt
    (fun g s => by simpa using mul_volume_lt_enorm_le_of_hormander_lp hrt T hK hB hrep g s) f
  simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using h

end VectorCZ

/-! ### Section 2: Operator-Valued 1D Time Kernel `K(τ) : L^r(ℝ^N) →L[ℝ] L^r(ℝ^N)` -/

section TimeKernel

/-- Elementary bound `u * exp (-u) ≤ 1` for all `u : ℝ`. -/
private lemma mul_exp_neg_le_one' {u : ℝ} : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Elementary bound `|exp (-lam * b) - exp (-lam * a)| ≤ a⁻¹ * (b - a)` for
`0 < a ≤ b` and `0 < lam`. -/
private lemma abs_exp_neg_mul_sub_le' {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) :
    |Real.exp (-lam * b) - Real.exp (-lam * a)| ≤ a⁻¹ * (b - a) := by
  have hle : Real.exp (-lam * b) ≤ Real.exp (-lam * a) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1 : Real.exp (-lam * a) - Real.exp (-lam * b) =
      Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h2 : 1 - Real.exp (-(lam * (b - a))) ≤ lam * (b - a) := by
    linarith [Real.add_one_le_exp (-(lam * (b - a)))]
  rw [h1]
  calc Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a))))
      ≤ Real.exp (-lam * a) * (lam * (b - a)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (lam * a * Real.exp (-(lam * a))) * (a⁻¹ * (b - a)) := by rw [neg_mul]; field_simp
    _ ≤ 1 * (a⁻¹ * (b - a)) :=
        mul_le_mul_of_nonneg_right mul_exp_neg_le_one' (by positivity)
    _ = a⁻¹ * (b - a) := one_mul _

/-- Spatial Hessian slice kernel `x ↦ 1_{τ > 0} e^{-λ τ} D² K_τ(x)(v, w)`. -/
def hessSliceKernel {N : ℕ} (lam : ℝ) (v w : EuclideanSpace ℝ (Fin N)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  heatResolventHessKernel lam v w (x, τ)

theorem hessSliceKernel_apply {N : ℕ} (lam : ℝ) (v w : EuclideanSpace ℝ (Fin N)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    hessSliceKernel lam v w τ x = heatResolventHessKernel lam v w (x, τ) := by rfl

theorem integrable_hessSliceKernel {N : ℕ} {lam : ℝ} (v w : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    Integrable (hessSliceKernel lam v w τ) (volume : Measure (EuclideanSpace ℝ (Fin N))) := by
  by_cases hτ : 0 < τ
  · have heq : hessSliceKernel lam v w τ = fun x =>
        Real.exp (-lam * τ) * iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w] := by
      ext x; simp [hessSliceKernel, heatResolventHessKernel_apply, hτ]
    rw [heq]
    have hcont : Continuous (fun x : Euc N => iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc N) ℝ ![v, w]).continuous.comp
        ((contDiff_heatKernel (E := Euc N) (k := ⊤) τ).continuous_iteratedFDeriv le_top)
    refine (((integrable_iteratedFDeriv_heatKernel hτ 2).norm.mul_const (‖v‖ * ‖w‖)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)).const_mul _
    have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 (heatKernel τ) x) ![v, w]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hle
  · have heq : hessSliceKernel lam v w τ = 0 := by
      ext x; simp [hessSliceKernel, heatResolventHessKernel_apply, hτ]
    rw [heq]; exact integrable_zero _ _ _

/-- Operator-valued 1D kernel `τ ↦ convolutionLp (hessSliceKernel lam v w τ)` on `L^r(ℝ^N)`. -/
def hessTimeKernelOp {N : ℕ} (lam : ℝ) (v w : EuclideanSpace ℝ (Fin N)) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (τ : ℝ) :
    Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N))) →L[ℝ]
      Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  convolutionLp (F := ℝ) (p := r) hrt (hessSliceKernel lam v w τ) volume

theorem hessTimeKernelOp_eq {N : ℕ} (lam : ℝ) (v w : EuclideanSpace ℝ (Fin N)) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (τ : ℝ) :
    hessTimeKernelOp lam v w hrt τ =
      convolutionLp (F := ℝ) (p := r) hrt (hessSliceKernel lam v w τ) volume := by rfl

theorem hessTimeKernelOp_of_nonpos {N : ℕ} (lam : ℝ) (v w : EuclideanSpace ℝ (Fin N))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) {τ : ℝ} (hτ : τ ≤ 0) :
    hessTimeKernelOp lam v w hrt τ = 0 := by
  have heq : hessSliceKernel lam v w τ = 0 := by
    ext x; simp [hessSliceKernel, heatResolventHessKernel_apply, not_lt.2 hτ]
  ext1 f
  rw [hessTimeKernelOp, heq, convolutionLp_apply hrt (integrable_zero _ _ _)]
  simp

private lemma hessTimeKernelOp_sub {N : ℕ} (lam : ℝ) (v w : Euc N) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hrt : r ≠ ⊤) (τ₁ τ₂ : ℝ) :
    hessTimeKernelOp lam v w hrt τ₁ - hessTimeKernelOp lam v w hrt τ₂ =
      convolutionLp (F := ℝ) (p := r) hrt
        (hessSliceKernel lam v w τ₁ - hessSliceKernel lam v w τ₂) volume := by
  have h1 := integrable_hessSliceKernel (lam := lam) v w τ₁
  have h2 := integrable_hessSliceKernel (lam := lam) v w τ₂
  ext1 f
  simp only [sub_apply, hessTimeKernelOp]
  rw [convolutionLp_apply hrt h1, convolutionLp_apply hrt h2,
    convolutionLp_apply hrt (h1.sub h2),
    ← integral_sub (integrable_smul_translateLp hrt h1 f) (integrable_smul_translateLp hrt h2 f)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [sub_smul]

private lemma norm_hessTimeKernelOp_sub_le {N : ℕ} (lam : ℝ) (v w : Euc N) {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (τ₁ τ₂ : ℝ) :
    ‖hessTimeKernelOp lam v w hrt τ₁ - hessTimeKernelOp lam v w hrt τ₂‖ ≤
      ∫ x : Euc N, ‖hessSliceKernel lam v w τ₁ x - hessSliceKernel lam v w τ₂ x‖ := by
  rw [hessTimeKernelOp_sub]
  exact norm_convolutionLp_le hrt _

/-- Scale-invariant `L¹(ℝ^N)` difference bound for `hessSliceKernel` on `0 < a ≤ b ≤ 2a`. -/
private lemma exists_integral_norm_hessSliceKernel_sub_le (N : ℕ) :
    ∃ C > 0, ∀ {lam : ℝ}, 0 < lam → ∀ (v w : Euc N) {a b : ℝ},
      0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : Euc N, ‖hessSliceKernel lam v w b x - hessSliceKernel lam v w a x‖ ≤
        C * ‖v‖ * ‖w‖ * (b - a) * a ^ (-2 : ℝ) := by
  obtain ⟨C_sub, hC_sub0, hC_sub_raw⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := Euc N) 2 (α := 0) le_rfl
  obtain ⟨C₂_raw, hC₂_raw⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Euc N) 2
  set C₂ := max C₂_raw 1
  refine ⟨C_sub + C₂, by positivity, fun {lam} hlam v w {a b} ha hab hb2 => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hpt : ∀ x : Euc N,
      ‖hessSliceKernel lam v w b x - hessSliceKernel lam v w a x‖ ≤
        ‖v‖ * ‖w‖ * ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ +
        a⁻¹ * (b - a) * (‖v‖ * ‖w‖) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ := by
    intro x
    simp only [hessSliceKernel, heatResolventHessKernel_apply, ha, hb, ↓reduceIte]
    have hsplit : Real.exp (-lam * b) * iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
        Real.exp (-lam * a) * iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w] =
        Real.exp (-lam * a) * (iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
          iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w]) +
        (Real.exp (-lam * b) - Real.exp (-lam * a)) *
          iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-lam * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x) ![v, w]
      simp only [sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      calc Real.exp (-lam * a) *
              ‖iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w] -
                iteratedFDeriv ℝ 2 (heatKernel a) x ![v, w]‖
          ≤ 1 * (‖iteratedFDeriv ℝ 2 (heatKernel b) x -
              iteratedFDeriv ℝ 2 (heatKernel a) x‖ * (‖v‖ * ‖w‖)) :=
            mul_le_mul hexp hle (norm_nonneg _) zero_le_one
        _ = ‖v‖ * ‖w‖ * ‖iteratedFDeriv ℝ 2 (heatKernel b) x -
              iteratedFDeriv ℝ 2 (heatKernel a) x‖ := by ring
    · rw [norm_mul, Real.norm_eq_abs]
      have hle := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 (heatKernel b) x) ![v, w]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      calc |Real.exp (-lam * b) - Real.exp (-lam * a)| *
              ‖iteratedFDeriv ℝ 2 (heatKernel b) x ![v, w]‖
          ≤ a⁻¹ * (b - a) * (‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ * (‖v‖ * ‖w‖)) :=
            mul_le_mul (abs_exp_neg_mul_sub_le' hlam ha hab) hle (norm_nonneg _) (by positivity)
        _ = a⁻¹ * (b - a) * (‖v‖ * ‖w‖) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ := by ring
  have hint1 : Integrable (fun x : Euc N =>
      ‖v‖ * ‖w‖ * ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖) :=
    (((integrable_iteratedFDeriv_heatKernel hb 2).sub
      (integrable_iteratedFDeriv_heatKernel ha 2)).norm).const_mul _
  have hint2 : Integrable (fun x : Euc N =>
      a⁻¹ * (b - a) * (‖v‖ * ‖w‖) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖) :=
    (integrable_iteratedFDeriv_heatKernel hb 2).norm.const_mul _
  have h1 : ∫ x : Euc N,
      ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ ≤
      C_sub * (b - a) * a ^ (-2 : ℝ) := by
    have h := hC_sub_raw a b ha hab hb2
    have hexp : ((0 : ℝ) - ((2 : ℕ) : ℝ) - 2) / 2 = (-2 : ℝ) := by norm_num
    simp only [rpow_zero, mul_one] at h
    rwa [hexp] at h
  have h2 : ∫ x : Euc N, ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ ≤ C₂ * b⁻¹ := by
    have h := hC₂_raw b hb
    have hexp : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
    rw [hexp, rpow_neg_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hab2 : a⁻¹ * b⁻¹ ≤ a ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg ha.le, rpow_natCast, sq, mul_inv]
    gcongr
  calc ∫ x : Euc N, ‖hessSliceKernel lam v w b x - hessSliceKernel lam v w a x‖
      ≤ ∫ x : Euc N,
          (‖v‖ * ‖w‖ * ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖ +
            a⁻¹ * (b - a) * (‖v‖ * ‖w‖) * ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hint1.add hint2)
          (ae_of_all _ hpt)
    _ = ‖v‖ * ‖w‖ * (∫ x : Euc N,
          ‖iteratedFDeriv ℝ 2 (heatKernel b) x - iteratedFDeriv ℝ 2 (heatKernel a) x‖) +
        a⁻¹ * (b - a) * (‖v‖ * ‖w‖) * ∫ x : Euc N, ‖iteratedFDeriv ℝ 2 (heatKernel b) x‖ := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    _ ≤ ‖v‖ * ‖w‖ * (C_sub * (b - a) * a ^ (-2 : ℝ)) +
        a⁻¹ * (b - a) * (‖v‖ * ‖w‖) * (C₂ * b⁻¹) := by
        have hba : 0 ≤ b - a := sub_nonneg.2 hab
        gcongr
    _ = C_sub * ‖v‖ * ‖w‖ * (b - a) * a ^ (-2 : ℝ) +
        C₂ * ‖v‖ * ‖w‖ * (b - a) * (a⁻¹ * b⁻¹) := by ring
    _ ≤ C_sub * ‖v‖ * ‖w‖ * (b - a) * a ^ (-2 : ℝ) +
        C₂ * ‖v‖ * ‖w‖ * (b - a) * a ^ (-2 : ℝ) := by
        have hba : 0 ≤ b - a := sub_nonneg.2 hab
        gcongr
    _ = (C_sub + C₂) * ‖v‖ * ‖w‖ * (b - a) * a ^ (-2 : ℝ) := by ring

/-- Continuity of `τ ↦ hessTimeKernelOp lam v w hrt τ` on `(0, ∞)` in operator norm. -/
private lemma continuousOn_hessTimeKernelOp {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (v w : Euc N) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    ContinuousOn (hessTimeKernelOp lam v w hrt) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_norm_hessSliceKernel_sub_le N
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  have hτ₀_pos : 0 < τ₀ := hτ₀
  set M : ℝ := C * ‖v‖ * ‖w‖ * (τ₀ / 2) ^ (-2 : ℝ) + 1
  have hM : 0 < M := by positivity
  refine ⟨min (τ₀ / 4) (ε / M), lt_min (by positivity) (div_pos hε hM), fun τ hτ hdist => ?_⟩
  rw [Real.dist_eq] at hdist
  have h1 : |τ - τ₀| < τ₀ / 4 := hdist.trans_le (min_le_left _ _)
  have h2 : |τ - τ₀| < ε / M := hdist.trans_le (min_le_right _ _)
  have hτ_lo : 3 * τ₀ / 4 < τ := by linarith [(abs_lt.1 h1).1]
  have hτ_hi : τ < 5 * τ₀ / 4 := by linarith [(abs_lt.1 h1).2]
  rw [dist_eq_norm]
  set a := min τ τ₀
  set b := max τ τ₀
  have ha_ge34 : 3 * τ₀ / 4 ≤ a := le_min hτ_lo.le (by linarith)
  have ha_ge : τ₀ / 2 ≤ a := by linarith
  have ha_pos : 0 < a := (half_pos hτ₀_pos).trans_le ha_ge
  have hab : a ≤ b := min_le_max
  have hb_le : b ≤ 2 * a := by
    have : b ≤ 5 * τ₀ / 4 := max_le hτ_hi.le (by linarith)
    linarith
  have hba : b - a = |τ - τ₀| := by
    rcases le_total τ τ₀ with hle | hge
    · simp only [a, b, max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    · simp only [a, b, max_eq_left hge, min_eq_right hge, abs_of_nonneg (sub_nonneg.2 hge)]
  have hnorm_eq : ‖hessTimeKernelOp lam v w hrt τ - hessTimeKernelOp lam v w hrt τ₀‖ =
      ‖hessTimeKernelOp lam v w hrt b - hessTimeKernelOp lam v w hrt a‖ := by
    rcases le_total τ τ₀ with hle | hge
    · simp only [a, b, max_eq_right hle, min_eq_left hle, norm_sub_rev]
    · simp only [a, b, max_eq_left hge, min_eq_right hge]
  rw [hnorm_eq]
  have hstep := (norm_hessTimeKernelOp_sub_le lam v w hrt b a).trans (hC hlam v w ha_pos hab hb_le)
  have ha_rpow : a ^ (-2 : ℝ) ≤ (τ₀ / 2) ^ (-2 : ℝ) :=
    rpow_le_rpow_of_nonpos (half_pos hτ₀_pos) ha_ge (by norm_num)
  calc ‖hessTimeKernelOp lam v w hrt b - hessTimeKernelOp lam v w hrt a‖
      ≤ C * ‖v‖ * ‖w‖ * (b - a) * a ^ (-2 : ℝ) := hstep
    _ = C * ‖v‖ * ‖w‖ * a ^ (-2 : ℝ) * |τ - τ₀| := by rw [hba]; ring
    _ ≤ C * ‖v‖ * ‖w‖ * (τ₀ / 2) ^ (-2 : ℝ) * |τ - τ₀| := by gcongr
    _ ≤ M * |τ - τ₀| := by
        have : C * ‖v‖ * ‖w‖ * (τ₀ / 2) ^ (-2 : ℝ) ≤ M := by simp [M]
        gcongr
    _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Strong measurability of `(t, s) ↦ hessTimeKernelOp lam v w hrt (t 0 - s 0)` on
`(Fin 1 → ℝ) × (Fin 1 → ℝ)`. -/
theorem stronglyMeasurable_hessTimeKernelOp_sub {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (v w : EuclideanSpace ℝ (Fin N)) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    StronglyMeasurable (Function.uncurry fun (t s : Fin 1 → ℝ) =>
      hessTimeKernelOp lam v w hrt (t 0 - s 0)) := by
  have h1d : StronglyMeasurable (hessTimeKernelOp lam v w hrt) := by
    have hcont : ContinuousOn (hessTimeKernelOp lam v w hrt) ({(0 : ℝ)}ᶜ) := by
      intro τ hτ
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.1 hτ) with hlt | hgt
      · have heq : hessTimeKernelOp lam v w hrt =ᶠ[𝓝 τ] 0 := by
          filter_upwards [Iio_mem_nhds hlt] with s hs
          exact hessTimeKernelOp_of_nonpos lam v w hrt (le_of_lt hs)
        exact (continuousAt_const.congr heq.symm).continuousWithinAt
      · exact ((continuousOn_hessTimeKernelOp hlam v w hrt).continuousAt
          (Ioi_mem_nhds hgt)).continuousWithinAt
    exact hcont.stronglyMeasurable_of_countable_compl (by simp)
  have hmeas : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0 - p.2 0) :=
    ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).sub
      ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)
  exact h1d.comp_measurable hmeas

private lemma dist_finOne_eq (x y : Fin 1 → ℝ) : dist x y = |x 0 - y 0| := by
  have h := (IsometryEquiv.funUnique (ι := Fin 1) (α := ℝ)).dist_eq x y
  simpa [Real.dist_eq] using h.symm

/-- **Uniform-in-`λ` 1D Hörmander condition** for the operator-valued kernel `hessTimeKernelOp`. -/
theorem exists_hormander_hessTimeKernelOp (N : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ (v w : EuclideanSpace ℝ (Fin N)) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
        (s s₀ : Fin 1 → ℝ),
      ∫⁻ t in {t : Fin 1 → ℝ | 2 * dist s s₀ < dist t s₀},
        ‖hessTimeKernelOp lam v w hrt (t 0 - s 0) -
          hessTimeKernelOp lam v w hrt (t 0 - s₀ 0)‖ₑ ≤
        B * ‖v‖ₑ * ‖w‖ₑ := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_norm_hessSliceKernel_sub_le N
  refine ⟨ENNReal.ofReal (16 * C), ENNReal.ofReal_ne_top,
    fun {lam} hlam v w {r} _ hrt s s₀ => ?_⟩
  rcases eq_or_ne s s₀ with rfl | hne
  · simp
  set h : ℝ := s 0 - s₀ 0
  have hdist : dist s s₀ = |h| := dist_finOne_eq s s₀
  have hpos : 0 < |h| := by rw [← hdist]; exact dist_pos.2 hne
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp_e : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hmp_shift : MeasurePreserving (fun t : Fin 1 → ℝ => t 0 - s₀ 0)
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    (measurePreserving_sub_right volume (s₀ 0)).comp hmp_e
  have hme_shift : MeasurableEmbedding (fun t : Fin 1 → ℝ => t 0 - s₀ 0) :=
    (MeasurableEquiv.subRight (s₀ 0)).measurableEmbedding.comp e.measurableEmbedding
  have hset_eq : {t : Fin 1 → ℝ | 2 * dist s s₀ < dist t s₀} =
      (fun t : Fin 1 → ℝ => t 0 - s₀ 0) ⁻¹' {u : ℝ | 2 * |h| < |u|} := by
    ext t
    simp [hdist, dist_finOne_eq]
  have hS_meas : MeasurableSet {u : ℝ | 2 * |h| < |u|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hcongr : ∀ t : Fin 1 → ℝ, t 0 - s 0 = (t 0 - s₀ 0) - h := fun t => by simp [h]
  have hstep1 : ∫⁻ u in {u : ℝ | 2 * |h| < |u|},
      ‖hessTimeKernelOp lam v w hrt (u - h) - hessTimeKernelOp lam v w hrt u‖ₑ ≤
      ∫⁻ u in Ioi (2 * |h|), ENNReal.ofReal (32 * C * ‖v‖ * ‖w‖ * |h| * u ^ (-2 : ℝ)) := by
    have hsplit : {u : ℝ | 2 * |h| < |u|} = Iio (-(2 * |h|)) ∪ Ioi (2 * |h|) := by
      ext u; simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr h1
        · exact Or.inl (by linarith)
      · rintro (h1 | h2)
        · exact Or.inr (by linarith)
        · exact Or.inl h2
    have hdisj : Disjoint (Iio (-(2 * |h|))) (Ioi (2 * |h|)) :=
      Set.disjoint_left.2 fun u h1 h2 => by linarith [mem_Iio.1 h1, mem_Ioi.1 h2]
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hneg_zero : ∫⁻ u in Iio (-(2 * |h|)),
        ‖hessTimeKernelOp lam v w hrt (u - h) - hessTimeKernelOp lam v w hrt u‖ₑ = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iio fun u hu => ?_
      have hu_lt : u < -(2 * |h|) := hu
      have hu0 : u ≤ 0 := by linarith
      have huh0 : u - h ≤ 0 := by linarith [neg_abs_le h, le_abs_self h]
      rw [hessTimeKernelOp_of_nonpos lam v w hrt huh0, hessTimeKernelOp_of_nonpos lam v w hrt hu0]
      simp
    rw [hneg_zero, zero_add]
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun u hu => ?_)
    have hu_gt : 2 * |h| < u := hu
    have hu_pos : 0 < u := by linarith
    set a := min (u - h) u
    set b := max (u - h) u
    have ha_ge : u / 2 ≤ a := le_min (by linarith [le_abs_self h]) (by linarith)
    have ha_pos : 0 < a := (half_pos hu_pos).trans_le ha_ge
    have hab : a ≤ b := min_le_max
    have hb_le3a : b ≤ 3 * a := by
      have : b ≤ 3 * u / 2 := max_le (by linarith [neg_abs_le h]) (by linarith)
      linarith
    have hba : b - a = |h| := by
      rcases le_total h 0 with hle | hge
      · simp only [a, b, max_eq_left (show u ≤ u - h by linarith),
          min_eq_right (show u ≤ u - h by linarith), abs_of_nonpos hle]; ring
      · simp only [a, b, max_eq_right (show u - h ≤ u by linarith),
          min_eq_left (show u - h ≤ u by linarith), abs_of_nonneg hge]; ring
    have hnorm_eq : ‖hessTimeKernelOp lam v w hrt (u - h) - hessTimeKernelOp lam v w hrt u‖ =
        ‖hessTimeKernelOp lam v w hrt b - hessTimeKernelOp lam v w hrt a‖ := by
      rcases le_total h 0 with hle | hge
      · simp only [a, b, max_eq_left (show u ≤ u - h by linarith),
          min_eq_right (show u ≤ u - h by linarith)]
      · simp only [a, b, max_eq_right (show u - h ≤ u by linarith),
          min_eq_left (show u - h ≤ u by linarith), norm_sub_rev]
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hnorm_eq]
    -- Split `[a, b]` at its midpoint `m = (a + b) / 2` so both halves satisfy `y ≤ 2 x`.
    set m := (a + b) / 2 with hm_def
    have ham : a ≤ m := by rw [hm_def]; linarith
    have hmb : m ≤ b := by rw [hm_def]; linarith
    have hm_pos : 0 < m := ha_pos.trans_le ham
    have hm_le2a : m ≤ 2 * a := by rw [hm_def]; linarith
    have hb_le2m : b ≤ 2 * m := by rw [hm_def]; linarith
    have hsplit_tri : ‖hessTimeKernelOp lam v w hrt b - hessTimeKernelOp lam v w hrt a‖ ≤
        ‖hessTimeKernelOp lam v w hrt b - hessTimeKernelOp lam v w hrt m‖ +
        ‖hessTimeKernelOp lam v w hrt m - hessTimeKernelOp lam v w hrt a‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hbd1 := (norm_hessTimeKernelOp_sub_le lam v w hrt b m).trans
      (hC hlam v w hm_pos hmb hb_le2m)
    have hbd2 := (norm_hessTimeKernelOp_sub_le lam v w hrt m a).trans
      (hC hlam v w ha_pos ham hm_le2a)
    have hm2 : m ^ (-2 : ℝ) ≤ a ^ (-2 : ℝ) :=
      rpow_le_rpow_of_nonpos ha_pos ham (by norm_num)
    have ha2 : a ^ (-2 : ℝ) ≤ 4 * u ^ (-2 : ℝ) := by
      calc a ^ (-2 : ℝ) ≤ (u / 2) ^ (-2 : ℝ) :=
            rpow_le_rpow_of_nonpos (half_pos hu_pos) ha_ge (by norm_num)
        _ = 4 * u ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
              rpow_neg hu_pos.le, rpow_natCast, rpow_natCast, div_pow, inv_div]; ring
    have hbm_eq : b - m = |h| / 2 := by rw [hm_def]; linarith [hba]
    have hma_eq : m - a = |h| / 2 := by rw [hm_def]; linarith [hba]
    calc ‖hessTimeKernelOp lam v w hrt b - hessTimeKernelOp lam v w hrt a‖
        ≤ C * ‖v‖ * ‖w‖ * (b - m) * m ^ (-2 : ℝ) +
            C * ‖v‖ * ‖w‖ * (m - a) * a ^ (-2 : ℝ) := hsplit_tri.trans (add_le_add hbd1 hbd2)
      _ ≤ C * ‖v‖ * ‖w‖ * (|h| / 2) * a ^ (-2 : ℝ) +
            C * ‖v‖ * ‖w‖ * (|h| / 2) * a ^ (-2 : ℝ) := by
            rw [hbm_eq, hma_eq]; gcongr
      _ = C * ‖v‖ * ‖w‖ * |h| * a ^ (-2 : ℝ) := by ring
      _ ≤ C * ‖v‖ * ‖w‖ * |h| * (4 * u ^ (-2 : ℝ)) := by gcongr
      _ ≤ 32 * C * ‖v‖ * ‖w‖ * |h| * u ^ (-2 : ℝ) := by
            have hnn : 0 ≤ C * ‖v‖ * ‖w‖ * |h| * u ^ (-2 : ℝ) := by positivity
            linarith
  have hstep2 : ∫⁻ u in Ioi (2 * |h|), ENNReal.ofReal (32 * C * ‖v‖ * ‖w‖ * |h| * u ^ (-2 : ℝ)) =
      ENNReal.ofReal (32 * C * ‖v‖ * ‖w‖ * |h| * (2 * |h|)⁻¹) := by
    have hint : IntegrableOn (fun u : ℝ => 32 * C * ‖v‖ * ‖w‖ * |h| * u ^ (-2 : ℝ))
        (Ioi (2 * |h|)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        have : 0 < u := (by positivity : (0 : ℝ) < 2 * |h|).trans hu
        positivity)]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
    congr 1; norm_num [rpow_neg_one]
  have hstep3 : ENNReal.ofReal (32 * C * ‖v‖ * ‖w‖ * |h| * (2 * |h|)⁻¹) ≤
      ENNReal.ofReal (16 * C) * ‖v‖ₑ * ‖w‖ₑ := by
    have halg : 32 * C * ‖v‖ * ‖w‖ * |h| * (2 * |h|)⁻¹ = 16 * C * ‖v‖ * ‖w‖ := by
      field_simp [hpos.ne']; ring
    rw [halg, ← ofReal_norm v, ← ofReal_norm w,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [hset_eq]
  calc ∫⁻ t in (fun t : Fin 1 → ℝ => t 0 - s₀ 0) ⁻¹' {u : ℝ | 2 * |h| < |u|},
        ‖hessTimeKernelOp lam v w hrt (t 0 - s 0) -
          hessTimeKernelOp lam v w hrt (t 0 - s₀ 0)‖ₑ
      = ∫⁻ t in (fun t : Fin 1 → ℝ => t 0 - s₀ 0) ⁻¹' {u : ℝ | 2 * |h| < |u|},
          (fun u : ℝ => ‖hessTimeKernelOp lam v w hrt (u - h) -
            hessTimeKernelOp lam v w hrt u‖ₑ) (t 0 - s₀ 0) := by
        refine setLIntegral_congr_fun (hmp_shift.measurable hS_meas) fun t _ => by
          dsimp only; rw [hcongr t]
    _ = ∫⁻ u in {u : ℝ | 2 * |h| < |u|},
          ‖hessTimeKernelOp lam v w hrt (u - h) - hessTimeKernelOp lam v w hrt u‖ₑ :=
        hmp_shift.setLIntegral_comp_preimage_emb hme_shift
          (fun u : ℝ => ‖hessTimeKernelOp lam v w hrt (u - h) -
            hessTimeKernelOp lam v w hrt u‖ₑ) {u : ℝ | 2 * |h| < |u|}
    _ ≤ ENNReal.ofReal (16 * C) * ‖v‖ₑ * ‖w‖ₑ := (hstep1.trans_eq hstep2).trans hstep3

end TimeKernel

end PDE
