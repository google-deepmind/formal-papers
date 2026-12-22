module

public import PaperLib.Probability.Renewal.EsscherTilt
public import TauCeti.Probability.Renewal.Equation

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Renewal.IntervalLimit

/-!
# Defective Renewal Constants, Tail Kernel, and Half-Line Esscher Tilt

This module establishes the core definitions, total-probability tail decompositions, kernel
integrability and exact integral formulas, and half-line Esscher-tilted convolution infrastructure
underlying Feller's defective renewal theorem (`PaperLib.Probability.Renewal.DefectiveRenewal`).

1. **Defective renewal constants, tail kernel, half-line Esscher tilt, and compound random sums**:
   `MeasureTheory.Measure.defectiveRenewalConst`, `MeasureTheory.Measure.geomRenewalConst`,
   `MeasureTheory.Measure.defectiveRenewalKernel`, `MeasureTheory.Measure.esscherTiltNNReal`, and
   `ProbabilityTheory.compoundRandomSum`, with pushforward and arrival-epoch bridges.
2. **Total-probability decomposition**: countable-partition decomposition of `P(S_Y ≥ u)` under
   count-epoch independence.
3. **Kernel integrability, exact integral, and tilted convolution powers**: positivity of
   `c_2(μ, p)` and `c_3(μ, p, c)`, Lebesgue integrability and exact integral
   `∫_0^∞ z_{μ, p}(x) dx = (1 - p) / κ(μ, p)` on `[0, Q]`, probability-measure and non-atomicity
   properties of `F^\sharp`, convolution-power density representation, single-term telescoping
   identity, and monotone-splitting transfer of interval renewal limits through `z_{μ, p}`.

## Main declarations

* `MeasureTheory.Measure.defectiveRenewalConst`, `MeasureTheory.Measure.geomRenewalConst`,
  `MeasureTheory.Measure.defectiveRenewalKernel`, `MeasureTheory.Measure.esscherTiltNNReal`:
  defective and geometric renewal constants, tail kernel, and half-line Esscher-tilted measure.
* `ProbabilityTheory.compoundRandomSum`: compound random sum `∑ i ∈ Finset.range (Y ω), X i ω`.
* `ProbabilityTheory.measureReal_le_apply_randomIndex_eq_tsum`,
  `ProbabilityTheory.measureReal_le_compoundRandomSum_eq_tsum`: total-probability tail series for
  independently stopped random sequences and compound random sums.
* `MeasureTheory.Measure.integrable_defectiveRenewalKernel`,
  `MeasureTheory.Measure.integral_Ioi_defectiveRenewalKernel`,
  `MeasureTheory.Measure.isProbabilityMeasure_esscherTiltNNReal`,
  `MeasureTheory.Measure.convolutionPower_esscherTiltNNReal`,
  `MeasureTheory.Measure.renewalConv_defectiveRenewalKernel_convolutionPower`,
  `MeasureTheory.Measure.tendsto_renewalConv_defectiveRenewalKernel`: kernel integrability,
  exact integral, and Esscher-tilted half-line renewal convolution identities and limits.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib.Probability.Renewal Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### Defective renewal constants, tail kernel, and half-line Esscher tilt -/

/-- The *defective renewal constant*
`c_2(μ, p) = (1 - p) / (κ(μ, p) * m^\sharp(μ, p))` of a Borel measure `μ` on `ℝ` at survival
parameter `p`. -/
noncomputable def defectiveRenewalConst (μ : Measure ℝ) (p : ℝ) : ℝ :=
  (1 - p) / (cramerExponent μ p * esscherTiltedMean μ p)

/-- Definitional expansion of `MeasureTheory.Measure.defectiveRenewalConst`. -/
theorem defectiveRenewalConst_def (μ : Measure ℝ) :
    μ.defectiveRenewalConst = fun p ↦ (1 - p) / (cramerExponent μ p * esscherTiltedMean μ p) :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.Measure.defectiveRenewalConst`. -/
@[simp, grind =]
theorem defectiveRenewalConst_apply (μ : Measure ℝ) (p : ℝ) :
    μ.defectiveRenewalConst p = (1 - p) / (cramerExponent μ p * esscherTiltedMean μ p) :=
  (rfl)

/-- The *asymptotic geometric renewal constant*
`c_3(μ, p, c) = c * c_2(μ, p) / (1 - p)` associated with geometric tail prefactor `c` and survival
parameter `p`. -/
noncomputable def geomRenewalConst (μ : Measure ℝ) (p c : ℝ) : ℝ :=
  c * μ.defectiveRenewalConst p / (1 - p)

/-- Definitional expansion of `MeasureTheory.Measure.geomRenewalConst`. -/
theorem geomRenewalConst_def (μ : Measure ℝ) :
    μ.geomRenewalConst = fun p c ↦ c * μ.defectiveRenewalConst p / (1 - p) :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.Measure.geomRenewalConst`. -/
@[simp, grind =]
theorem geomRenewalConst_apply (μ : Measure ℝ) (p c : ℝ) :
    μ.geomRenewalConst p c = c * μ.defectiveRenewalConst p / (1 - p) :=
  (rfl)

/-- The *defective renewal tail kernel*
`z_{μ, p}(x) = p * exp (κ(μ, p) * x) * μ((x, ∞))` for `x ≥ 0` and `0` for `x < 0`. -/
noncomputable def defectiveRenewalKernel (μ : Measure ℝ) (p x : ℝ) : ℝ :=
  if 0 ≤ x then p * Real.exp (cramerExponent μ p * x) * μ.real (Ioi x) else 0

/-- Definitional expansion of `MeasureTheory.Measure.defectiveRenewalKernel`. -/
theorem defectiveRenewalKernel_def (μ : Measure ℝ) (p : ℝ) :
    μ.defectiveRenewalKernel p =
      fun x ↦ if 0 ≤ x then p * Real.exp (cramerExponent μ p * x) * μ.real (Ioi x) else 0 :=
  (rfl)

/-- Evaluation of `MeasureTheory.Measure.defectiveRenewalKernel` at a nonnegative argument
`x ≥ 0`. -/
@[simp, grind =]
theorem defectiveRenewalKernel_of_nonneg (μ : Measure ℝ) (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    μ.defectiveRenewalKernel p x = p * Real.exp (cramerExponent μ p * x) * μ.real (Ioi x) :=
  ite_eq_left hx

/-- Vanishing of `MeasureTheory.Measure.defectiveRenewalKernel` at a negative argument `x < 0`. -/
@[simp, grind =]
theorem defectiveRenewalKernel_of_neg (μ : Measure ℝ) (p : ℝ) {x : ℝ} (hx : x < 0) :
    μ.defectiveRenewalKernel p x = 0 :=
  ite_eq_right (not_le.2 hx)

/-- The *Esscher-tilted half-line measure* `F^\sharp` of a Borel measure `F` on `ℝ≥0` at survival
parameter `p`, weighted by `x ↦ p * exp (κ(F.map (↑), p) * x)`. -/
noncomputable def esscherTiltNNReal (F : Measure ℝ≥0) (p : ℝ) : Measure ℝ≥0 :=
  F.withDensity fun x ↦
    ENNReal.ofReal (p * Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (x : ℝ)))

/-- Definitional expansion of `MeasureTheory.Measure.esscherTiltNNReal`. -/
theorem esscherTiltNNReal_def (F : Measure ℝ≥0) (p : ℝ) :
    F.esscherTiltNNReal p = F.withDensity fun x ↦
      ENNReal.ofReal (p * Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (x : ℝ))) :=
  (rfl)

/-- Evaluation of `MeasureTheory.Measure.esscherTiltNNReal` on a measurable set `s ⊆ ℝ≥0`. -/
@[simp]
theorem esscherTiltNNReal_apply (F : Measure ℝ≥0) (p : ℝ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    F.esscherTiltNNReal p s = ∫⁻ x in s,
      ENNReal.ofReal (p * Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (x : ℝ))) ∂F := by
  rw [esscherTiltNNReal_def, withDensity_apply _ hs]

/-- Pushing `F.esscherTiltNNReal p` forward along `(↑) : ℝ≥0 → ℝ` recovers the real Esscher tilt
`esscherTilt (F.map (↑)) p`. -/
@[simp]
theorem map_coe_esscherTiltNNReal (F : Measure ℝ≥0) (p : ℝ) :
    (F.esscherTiltNNReal p).map ((↑) : ℝ≥0 → ℝ) = esscherTilt (F.map ((↑) : ℝ≥0 → ℝ)) p := by
  rw [esscherTiltNNReal_def, esscherTilt_def]
  exact map_withDensity_comp
    (f := ((↑) : ℝ≥0 → ℝ))
    (g := fun y : ℝ ↦
      ENNReal.ofReal (p * Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * y)))
    measurable_coe_nnreal_real.aemeasurable (by fun_prop)

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Compound random sums and total-probability tail decomposition -/

/-- The *compound random sum* `S_Y(ω) = ∑_{i = 0}^{Y(ω) - 1} X_i(ω)` of a sequence of real-valued
step variables `X` up to a natural-valued count variable `Y`. -/
noncomputable def compoundRandomSum {Ω : Type*} (X : ℕ → Ω → ℝ) (Y : Ω → ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (Y ω), X i ω

/-- Definitional expansion of `ProbabilityTheory.compoundRandomSum`. -/
theorem compoundRandomSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (Y : Ω → ℕ) :
    compoundRandomSum X Y = fun ω ↦ ∑ i ∈ Finset.range (Y ω), X i ω :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.compoundRandomSum`. -/
@[simp, grind =]
theorem compoundRandomSum_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (Y : Ω → ℕ) (ω : Ω) :
    compoundRandomSum X Y ω = ∑ i ∈ Finset.range (Y ω), X i ω :=
  (rfl)

/-- For nonnegative waiting times `T : ℕ → Ω → ℝ≥0`, the compound random sum of their real
coercions up to `Y` coincides with the coerced renewal arrival epoch `arrival T (Y ω) ω`. -/
theorem compoundRandomSum_coe_eq_arrival {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (Y : Ω → ℕ) (ω : Ω) :
    compoundRandomSum (fun i ω' ↦ (T i ω' : ℝ)) Y ω =
      (arrival T (Y ω) ω : ℝ) := by
  simp [arrival_def]

/-- On any finite measure space `(Ω, P)`, if `S : ℕ → Ω → ℝ` is a sequence of measurable random
variables and `Y : Ω → ℕ` is measurable and independent of `S n` for every `n`, then the upper-tail
measure of `ω ↦ S (Y ω) ω` decomposes into `∑' n, P.real {Y = n} * P.real {u ≤ S n}`. -/
theorem measureReal_le_apply_randomIndex_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {Y : Ω → ℕ}
    (hY : Measurable Y) (hindep : ∀ n, IndepFun Y (S n) P) (u : ℝ) :
    P.real {ω | u ≤ S (Y ω) ω} = ∑' n : ℕ, P.real {ω | Y ω = n} * P.real {ω | u ≤ S n ω} := by
  have hpart : {ω | u ≤ S (Y ω) ω} = ⋃ n : ℕ, ({ω | Y ω = n} ∩ {ω | u ≤ S n ω}) := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨Y ω, rfl, h⟩, fun ⟨_, hn, h⟩ ↦ hn.symm ▸ h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {ω | Y ω = n} ∩ {ω | u ≤ S n ω}) :=
    fun _ _ hmn ↦ disjoint_left.2 fun _ h1 h2 ↦ hmn (h1.1.symm.trans h2.1)
  have hmeas (n : ℕ) : MeasurableSet ({ω | Y ω = n} ∩ {ω | u ≤ S n ω}) :=
    (hY (measurableSet_singleton n)).inter (hS n measurableSet_Ici)
  rw [measureReal_def, hpart, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P _]
  refine tsum_congr fun n ↦ ?_
  have hmul : P ({ω | Y ω = n} ∩ {ω | u ≤ S n ω}) = P {ω | Y ω = n} * P {ω | u ≤ S n ω} := by
    simpa [preimage] using (indepFun_iff_measure_inter_preimage_eq_mul.1 (hindep n))
      {n} (Ici u) (measurableSet_singleton n) measurableSet_Ici
  rw [hmul, ENNReal.toReal_mul, measureReal_def, measureReal_def]

/-- Total-probability upper-tail decomposition for `compoundRandomSum X Y` when each partial sum
`ω ↦ ∑ i ∈ Finset.range n, X i ω` is measurable and independent of `Y`. -/
theorem measureReal_le_compoundRandomSum_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hS : ∀ n, Measurable fun ω ↦ ∑ i ∈ Finset.range n, X i ω) {Y : Ω → ℕ}
    (hY : Measurable Y)
    (hindep : ∀ n, IndepFun Y (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P) (u : ℝ) :
    P.real {ω | u ≤ compoundRandomSum X Y ω} =
      ∑' n : ℕ, P.real {ω | Y ω = n} * P.real {ω | u ≤ ∑ i ∈ Finset.range n, X i ω} :=
  measureReal_le_apply_randomIndex_eq_tsum hS hY hindep u

end ProbabilityTheory

/-! ### Part (b): Defective renewal constants, kernel integrability, and tilted half-line law -/

namespace MeasureTheory.Measure

private lemma setIntegral_exp_mul_Ioo {κ y : ℝ} (hκ : κ ≠ 0) (hy : 0 ≤ y) :
    ∫ x in Ioo 0 y, Real.exp (κ * x) = (Real.exp (κ * y) - 1) / κ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_comp_mul_left (f := Real.exp) hκ, integral_exp]
  simp [div_eq_inv_mul]

private lemma exp_mul_le_max_one_exp {κ x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp (κ * x) ≤ max 1 (Real.exp (κ * M)) := by
  rcases le_or_gt 0 κ with hκ | hκ
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxM hκ)).trans (le_max_right _ _)
  · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hκ.le hx0)).trans (le_max_left _ _)

private lemma tail_measureReal_eq_zero_of_support_subset_Icc {μ : Measure ℝ} {a Q x : ℝ}
    (hsupp : μ.support ⊆ Icc a Q) (hx : Q ≤ x) :
    μ.real (Ioi x) = 0 := by
  have h0 : μ (Ioi x) = 0 :=
    measure_mono_null (t := (Icc a Q)ᶜ)
      (fun _ hy hyIcc ↦ by linarith [hyIcc.2, mem_Ioi.1 hy])
      (ae_iff.1 (mem_of_superset μ.support_mem_ae hsupp))
  simp [measureReal_def, h0]

private lemma map_coe_Ioi_pos {F : Measure ℝ≥0} (hpos : 0 < F (Ioi 0)) :
    0 < (F.map ((↑) : ℝ≥0 → ℝ)) (Ioi 0) := by
  rw [map_apply measurable_coe_nnreal_real measurableSet_Ioi]
  simpa only [show (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi 0) = Ioi 0 by ext x; simp] using hpos

/-- For any finite Borel measure `μ` on `ℝ` and any survival parameter `p`, the defective renewal
tail kernel `μ.defectiveRenewalKernel p` is measurable. -/
theorem measurable_defectiveRenewalKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℝ) :
    Measurable (μ.defectiveRenewalKernel p) := by
  rw [defectiveRenewalKernel_def]
  exact Measurable.ite measurableSet_Ici
    ((measurable_const.mul (by fun_prop)).mul (Antitone.measurable fun _ _ hab ↦
      measureReal_mono (Ioi_subset_Ioi hab) (measure_ne_top μ _))) measurable_const

/-- Whenever `p ≠ 1`, the geometric renewal constant simplifies to
`c / (κ(μ, p) * m^\sharp(μ, p))`. -/
theorem geomRenewalConst_eq_div (μ : Measure ℝ) {p : ℝ} (hp : p ≠ 1) (c : ℝ) :
    μ.geomRenewalConst p c = c / (cramerExponent μ p * esscherTiltedMean μ p) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm
  rw [geomRenewalConst_apply, defectiveRenewalConst_apply]
  field_simp [h1p]

/-- For any finite Borel measure `ν` on `ℝ` with topological support in `[0, Q]`, the defective
renewal tail kernel `ν.defectiveRenewalKernel p` is Lebesgue integrable on `ℝ`. -/
theorem integrable_defectiveRenewalKernel {ν : Measure ℝ} [IsFiniteMeasure ν] {Q : ℝ}
    (hsupp : ν.support ⊆ Icc 0 Q) (p : ℝ) :
    Integrable (ν.defectiveRenewalKernel p) volume := by
  set κ := cramerExponent ν p
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc 0 (max 0 Q)) ?_ ?_
  · refine Measure.integrableOn_of_bounded (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measurable_defectiveRenewalKernel ν p).aestronglyMeasurable
      (M := |p| * max 1 (Real.exp (κ * max 0 Q)) * ν.real univ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x ⟨hx0, hxQ⟩
    rw [defectiveRenewalKernel_of_nonneg _ _ hx0, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_mul_le_max_one_exp hx0 hxQ) (abs_nonneg p))
      (measureReal_mono (subset_univ _) (measure_ne_top ν _)) measureReal_nonneg (by positivity)
  · refine ae_of_all _ fun x hx ↦ ?_
    by_cases hx0 : 0 ≤ x
    · have hQx : max 0 Q < x := not_le.1 fun hle ↦ hx ⟨hx0, hle⟩
      rw [defectiveRenewalKernel_of_nonneg _ _ hx0,
        tail_measureReal_eq_zero_of_support_subset_Icc hsupp ((le_max_right 0 Q).trans hQx.le),
        mul_zero]
    · exact defectiveRenewalKernel_of_neg _ _ (not_le.1 hx0)

/-- For any finite Borel measure `ν` on `ℝ` with topological support in `[0, Q]`, the defective
renewal tail kernel `ν.defectiveRenewalKernel p` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_defectiveRenewalKernel {ν : Measure ℝ} [IsFiniteMeasure ν] {Q : ℝ}
    (hsupp : ν.support ⊆ Icc 0 Q) (p : ℝ) :
    IntegrableOn (ν.defectiveRenewalKernel p) (Ioi 0) volume :=
  (integrable_defectiveRenewalKernel hsupp p).integrableOn

section BoundedNonnegProbability

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q p : ℝ}

/-- Under a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the defective renewal constant `c_2(μ, p)` is strictly positive. -/
theorem defectiveRenewalConst_pos (hsupp : μ.support ⊆ Icc 0 Q) (hpos : 0 < μ (Ioi 0))
    (hp : p ∈ Ioo 0 1) :
    0 < μ.defectiveRenewalConst p := by
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have hκ : 0 < cramerExponent μ p := cramerExponent_pos hsupp hpos hp
  have hm : 0 < esscherTiltedMean μ p := (esscherTiltedMean_mem_Ioc hsupp hpos hp).1
  rw [defectiveRenewalConst_apply]
  positivity

/-- Under a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0`, `p ∈ (0, 1)`, and
`0 < c`, the geometric renewal constant `c_3(μ, p, c)` is strictly positive. -/
theorem geomRenewalConst_pos (hsupp : μ.support ⊆ Icc 0 Q) (hpos : 0 < μ (Ioi 0))
    (hp : p ∈ Ioo 0 1) {c : ℝ} (hc : 0 < c) :
    0 < μ.geomRenewalConst p c := by
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have hc2 : 0 < μ.defectiveRenewalConst p := μ.defectiveRenewalConst_pos hsupp hpos hp
  rw [geomRenewalConst_apply]
  positivity

/-- Under a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the Lebesgue integral of `z_{μ, p}` over `(0, ∞)` equals `(1 - p) / κ(μ, p)`. -/
theorem integral_Ioi_defectiveRenewalKernel (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    ∫ x in Ioi (0 : ℝ), μ.defectiveRenewalKernel p x = (1 - p) / cramerExponent μ p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have hκ : 0 < cramerExponent μ p := cramerExponent_pos hsupp hpos hp
  have hae : ∀ᵐ y ∂μ, y ∈ Icc 0 Q := mem_of_superset μ.support_mem_ae hsupp
  set κ := cramerExponent μ p
  let g : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    if 0 < x ∧ x < y then ENNReal.ofReal (p * Real.exp (κ * x)) else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hEq : Function.uncurry g =
        {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2}.indicator fun z ↦
          ENNReal.ofReal (p * Real.exp (κ * z.1)) := by
      ext ⟨x, y⟩; simp [g, Function.uncurry, indicator]
    exact hEq ▸ Measurable.indicator (by fun_prop) hS
  have hlhs : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (μ.defectiveRenewalKernel p x)) =
      ∫⁻ x, ∫⁻ y, g x y ∂μ ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · have hsec : (fun y ↦ g x y) =
          (Ioi x).indicator fun _ ↦ ENNReal.ofReal (p * Real.exp (κ * x)) := by
        ext y; by_cases hxy : x < y <;> simp [g, hx, hxy]
      rw [hsec, lintegral_indicator measurableSet_Ioi, setLIntegral_const, indicator_of_mem hx,
        defectiveRenewalKernel_of_nonneg _ _ hx.le, ENNReal.ofReal_mul (by positivity),
        ofReal_measureReal]
    · simp [g, hx]
  have hrhs : (∫⁻ y, ∫⁻ x, g x y ∂volume ∂μ) = ENNReal.ofReal ((1 - p) / κ) := by
    have hcongr : (fun y ↦ ∫⁻ x, g x y ∂volume) =ᵐ[μ]
        fun y ↦ ENNReal.ofReal (p * ((Real.exp (κ * y) - 1) / κ)) := by
      filter_upwards [hae] with y ⟨hy0, _⟩
      have hsec : (fun x ↦ g x y) =
          (Ioo 0 y).indicator fun x ↦ ENNReal.ofReal (p * Real.exp (κ * x)) := by
        ext x; by_cases hxy : 0 < x ∧ x < y <;> simp [g, hxy]
      have hint : IntegrableOn (fun x : ℝ ↦ p * Real.exp (κ * x)) (Ioo 0 y) volume :=
        ((by fun_prop : Continuous fun x : ℝ ↦ p * Real.exp (κ * x)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [hsec, lintegral_indicator measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
        integral_const_mul, setIntegral_exp_mul_Ioo hκ.ne' hy0]
    rw [lintegral_congr_ae hcongr]
    have hfun : (fun y ↦ p * ((Real.exp (κ * y) - 1) / κ)) =
        fun y ↦ (p / κ) * Real.exp (κ * y) - p / κ := by ext y; ring
    have hexp_int : Integrable (fun y ↦ Real.exp (κ * y)) μ :=
      ProbabilityTheory.integrable_exp_mul_of_mem_Icc aemeasurable_id
        (mem_of_superset μ.support_mem_ae hsupp)
    have hint_μ : Integrable (fun y ↦ p * ((Real.exp (κ * y) - 1) / κ)) μ :=
      hfun ▸ (hexp_int.const_mul _).sub (integrable_const _)
    have hnn_μ : ∀ᵐ y ∂μ, 0 ≤ p * ((Real.exp (κ * y) - 1) / κ) := hae.mono fun y ⟨hy0, _⟩ ↦
      mul_nonneg hp0.le (div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hκ.le hy0))) hκ.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_μ hnn_μ, hfun,
      integral_sub (hexp_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← laplaceExpGen_apply μ, laplaceExpGen_cramerExponent hsupp hpos hp]
    congr 1; field_simp [hp0.ne', hκ.ne']
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        rw [defectiveRenewalKernel_of_nonneg _ _ hx.le]; positivity)
      (measurable_defectiveRenewalKernel μ p).aestronglyMeasurable,
    hlhs, lintegral_lintegral_swap hg_meas.aemeasurable, hrhs,
    ENNReal.toReal_ofReal (by positivity)]

/-- Under a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the full-line Lebesgue integral of `z_{μ, p}` equals `(1 - p) / κ(μ, p)`. -/
theorem integral_defectiveRenewalKernel (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    ∫ x : ℝ, μ.defectiveRenewalKernel p x = (1 - p) / cramerExponent μ p := by
  rw [← integral_Ioi_defectiveRenewalKernel hsupp hpos hp, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [defectiveRenewalKernel_of_neg _ _ hlt, indicator_of_notMem (not_lt.2 hlt.le)]
  · exact absurd rfl hx
  · rw [indicator_of_mem hgt]

end BoundedNonnegProbability

/-- For a probability measure `F` on `ℝ≥0` whose pushforward to `ℝ` is supported in `[0, Q]` with
`F (Ioi 0) > 0` and `p ∈ (0, 1)`, `F.esscherTiltNNReal p` is a probability measure. -/
theorem isProbabilityMeasure_esscherTiltNNReal {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {Q p : ℝ} (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    IsProbabilityMeasure (F.esscherTiltNNReal p) := by
  have : IsProbabilityMeasure (F.map ((↑) : ℝ≥0 → ℝ)) :=
    (isProbabilityMeasure_map_iff measurable_coe_nnreal_real.aemeasurable).2 inferInstance
  have := isProbabilityMeasure_esscherTilt hsupp (map_coe_Ioi_pos hpos) hp
  refine ⟨?_⟩
  have h1 : ((F.esscherTiltNNReal p).map ((↑) : ℝ≥0 → ℝ)) univ = 1 := by
    rw [map_coe_esscherTiltNNReal, measure_univ]
  rwa [map_apply measurable_coe_nnreal_real MeasurableSet.univ, preimage_univ] at h1

/-- Under `F (Ioi 0) > 0` and `p ∈ (0, 1)`, the Esscher-tilted half-line probability measure assigns
mass strictly less than `1` to `{0}`. -/
theorem esscherTiltNNReal_singleton_zero_lt_one {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {Q p : ℝ} (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    (F.esscherTiltNNReal p) {0} < 1 := by
  have := isProbabilityMeasure_esscherTiltNNReal hsupp hpos hp
  have hpos_Fs : 0 < (F.esscherTiltNNReal p) (Ioi 0) := by
    rw [esscherTiltNNReal_def, withDensity_apply _ measurableSet_Ioi,
      setLIntegral_pos_iff (by fun_prop)]
    refine hpos.trans_le (measure_mono fun x hx ↦ ⟨?_, hx⟩)
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hp.1 (Real.exp_pos _)
  have hcompl : (F.esscherTiltNNReal p) {0} + (F.esscherTiltNNReal p) (Ioi 0) = 1 := by
    rw [← measure_union (disjoint_singleton_left.2 (lt_irrefl 0)) measurableSet_Ioi,
      show ({0} : Set ℝ≥0) ∪ Ioi 0 = univ by ext x; simp, measure_univ]
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hpos_Fs.ne') hcompl.le

private lemma withDensity_exp_conv {F G : Measure ℝ≥0} [SFinite G] {κ a b : ℝ}
    (ha : 0 ≤ a) :
    (F.withDensity fun x ↦ ENNReal.ofReal (a * Real.exp (κ * x))) ∗
      (G.withDensity fun y ↦ ENNReal.ofReal (b * Real.exp (κ * y))) =
      (F ∗ G).withDensity fun z ↦ ENNReal.ofReal ((a * b) * Real.exp (κ * z)) := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have hwF : Measurable fun x : ℝ≥0 ↦ ENNReal.ofReal (a * Real.exp (κ * x)) := by fun_prop
  have hwG : Measurable fun y : ℝ≥0 ↦ ENNReal.ofReal (b * Real.exp (κ * y)) := by fun_prop
  have hwFG : Measurable fun z : ℝ≥0 ↦ ENNReal.ofReal ((a * b) * Real.exp (κ * z)) := by fun_prop
  rw [lintegral_conv hf, lintegral_withDensity_eq_lintegral_mul _ hwFG hf,
    lintegral_conv (hwFG.mul hf), lintegral_withDensity_eq_lintegral_mul _ hwF (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  have hinner : (∫⁻ y, f (x + y) ∂G.withDensity fun y ↦ ENNReal.ofReal (b * Real.exp (κ * ↑y))) =
      ∫⁻ y, ENNReal.ofReal (b * Real.exp (κ * ↑y)) * f (x + y) ∂G := by
    simpa [Pi.mul_apply] using
      lintegral_withDensity_eq_lintegral_mul G hwG (hf.comp (measurable_const_add x))
  have hm_inner : Measurable fun y : ℝ≥0 ↦ ENNReal.ofReal (b * Real.exp (κ * ↑y)) * f (x + y) :=
    hwG.mul (hf.comp (measurable_const_add x))
  simp only [Pi.mul_apply, hinner, ← lintegral_const_mul _ hm_inner]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_nonneg _)), NNReal.coe_add]
  congr 2; rw [mul_add, Real.exp_add]; ring

/-- For any `SFinite` measure `F` on `ℝ≥0` and `p ≥ 0`, the `n`-th convolution power of
`F.esscherTiltNNReal p` coincides with `F.convolutionPower n` weighted by
`x ↦ p ^ n * exp (κ(F.map (↑), p) * x)`. -/
theorem convolutionPower_esscherTiltNNReal (F : Measure ℝ≥0) [SFinite F] {p : ℝ}
    (hp : 0 ≤ p) (n : ℕ) :
    (F.esscherTiltNNReal p).convolutionPower n =
      (F.convolutionPower n).withDensity fun x ↦
        ENNReal.ofReal
          (p ^ n * Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (x : ℝ))) := by
  induction n with
  | zero =>
    rw [convolutionPower_zero, convolutionPower_zero]
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_dirac]
    by_cases h0 : (0 : ℝ≥0) ∈ s <;> simp [h0]
  | succ n ih =>
    rw [convolutionPower_succ, ih, esscherTiltNNReal_def,
      withDensity_exp_conv (pow_nonneg hp n), ← convolutionPower_succ, pow_succ]

/-- Convolving the defective renewal tail kernel `z_{μ, p}` against the `n`-th convolution power
of `F.esscherTiltNNReal p` yields
`exp (κ * t) * (p ^ (n + 1) * (F^{∗n}([0, t]) - F^{∗(n + 1)}([0, t])))`. -/
theorem renewalConv_defectiveRenewalKernel_convolutionPower
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} (hp : 0 < p) (n : ℕ) (t : ℝ≥0) :
    renewalConv (fun u : ℝ≥0 ↦ (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p (u : ℝ))
        ((F.esscherTiltNNReal p).convolutionPower n) t =
      Real.exp (cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p * (t : ℝ)) *
        (p ^ (n + 1) *
          ((F.convolutionPower n).real (Iic t) - (F.convolutionPower (n + 1)).real (Iic t))) := by
  set κ := cramerExponent (F.map ((↑) : ℝ≥0 → ℝ)) p
  rw [renewalConv_def, convolutionPower_esscherTiltNNReal F hp.le n,
    restrict_withDensity measurableSet_Iic,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun _ ↦ by positivity)]
  have hμ_Ioi (u : ℝ≥0) : (F.map ((↑) : ℝ≥0 → ℝ)).real (Ioi (u : ℝ)) = F.real (Ioi u) := by
    rw [measureReal_def, map_apply measurable_coe_nnreal_real measurableSet_Ioi, ← measureReal_def]
    congr 1
  have hintegrand : ∀ s ∈ Iic t,
      (p ^ n * Real.exp (κ * (s : ℝ))) •
          (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p ((t - s : ℝ≥0) : ℝ) =
        Real.exp (κ * (t : ℝ)) * p ^ (n + 1) * F.real (Ioi (t - s)) := fun s hs ↦ by
    rw [smul_eq_mul, defectiveRenewalKernel_of_nonneg _ _ (NNReal.coe_nonneg _), hμ_Ioi (t - s),
      NNReal.coe_sub hs]
    have hexp : Real.exp (κ * (s : ℝ)) * Real.exp (κ * ((t : ℝ) - (s : ℝ))) =
        Real.exp (κ * (t : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [pow_succ]; linear_combination p ^ n * p * F.real (Ioi (t - s)) * hexp
  rw [setIntegral_congr_fun measurableSet_Iic hintegrand, integral_const_mul, mul_assoc]
  congr 2
  have hF_tail : (fun s : ℝ≥0 ↦ F.real (Ioi (t - s))) = fun s ↦ 1 - F.real (Iic (t - s)) := by
    ext s; rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hi2 : IntegrableOn (fun s : ℝ≥0 ↦ F.real (Iic (t - s))) (Iic t) (F.convolutionPower n) :=
    integrableOn_Iic_sub (h := fun u ↦ F.real (Iic u))
      (Monotone.measurable fun _ _ hab ↦
        measureReal_mono (Iic_subset_Iic.2 hab) (measure_ne_top _ _))
      (C := 1) (fun _ _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; simp) (measure_ne_top _ _)
  rw [hF_tail]
  change ∫ s in Iic t, ((1 : ℝ) - F.real (Iic (t - s))) ∂F.convolutionPower n = _
  rw [integral_sub (integrableOn_const (measure_ne_top _ _)) hi2, setIntegral_const, smul_eq_mul,
    mul_one, ← renewalConv_def (fun u ↦ F.real (Iic u)) (F.convolutionPower n) t,
    ← renewalConv_const_one F,
    renewalConv_renewalConv measurable_const (C := 1) (by simp)
      (measure_ne_top _ _) (measure_ne_top _ _),
    convolutionPower_succ', renewalConv_const, mul_one]

/-- Under `[0, Q]` support with `Q > 0`, `F (Ioi 0) > 0`, and `p ∈ (0, 1)`, any forward interval
limit `U^\sharp((t, t + d]) → r * d` transfers through monotone splitting of `z_{μ, p}` to the
renewal convolution limit `(z_{μ, p} ∗ U^\sharp)(t) → r * ∫_0^∞ z_{μ, p}(x) dx`. -/
theorem tendsto_renewalConv_defectiveRenewalKernel
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {Q p : ℝ}
    (hQ : 0 < Q) (hsupp : (F.map ((↑) : ℝ≥0 → ℝ)).support ⊆ Icc 0 Q)
    (hpos : 0 < F (Ioi 0)) (hp : p ∈ Ioo 0 1) {r : ℝ}
    (hlim : ∀ d : ℝ≥0, Tendsto (fun t : ℝ≥0 ↦
      (F.esscherTiltNNReal p).renewalMeasure.real (Ioc t (t + d))) atTop (𝓝 (r * d))) :
    Tendsto (renewalConv
      (fun u : ℝ≥0 ↦ (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p (u : ℝ))
      (F.esscherTiltNNReal p).renewalMeasure) atTop
      (𝓝 (r * ∫ x in Ioi (0 : ℝ), (F.map ((↑) : ℝ≥0 → ℝ)).defectiveRenewalKernel p x)) := by
  have := isProbabilityMeasure_esscherTiltNNReal hsupp hpos hp
  have hFs_zero := esscherTiltNNReal_singleton_zero_lt_one hsupp hpos hp
  have := (F.esscherTiltNNReal p).isLocallyFiniteMeasure_renewalMeasure hFs_zero
  set μ := F.map ((↑) : ℝ≥0 → ℝ)
  have : IsProbabilityMeasure μ :=
    (isProbabilityMeasure_map_iff measurable_coe_nnreal_real.aemeasurable).2 inferInstance
  have hp0 : 0 < p := hp.1
  have hκ : 0 < cramerExponent μ p := cramerExponent_pos hsupp (map_coe_Ioi_pos hpos) hp
  set κ := cramerExponent μ p
  let z₁ : ℝ≥0 → ℝ := fun u ↦ p * Real.exp (κ * Q) * μ.real (Ioi (u : ℝ))
  let z₂ : ℝ≥0 → ℝ := fun u ↦
    p * (Real.exp (κ * Q) - Real.exp (κ * (u : ℝ))) * μ.real (Ioi (u : ℝ))
  let z : ℝ≥0 → ℝ := fun u ↦ μ.defectiveRenewalKernel p (u : ℝ)
  have hz_eq : z = z₁ - z₂ := by
    ext u
    simp only [z, z₁, z₂, Pi.sub_apply, defectiveRenewalKernel_of_nonneg _ _ u.coe_nonneg]; ring
  have hz₁_anti : Antitone z₁ := fun _ _ huv ↦
    mul_le_mul_of_nonneg_left
      (measureReal_mono (Ioi_subset_Ioi (NNReal.coe_le_coe.2 huv)) (measure_ne_top μ _))
      (by positivity)
  have hz₁_nn : ∀ u, 0 ≤ z₁ u := fun _ ↦ by dsimp [z₁]; positivity
  have hz₂_nn : ∀ u, 0 ≤ z₂ u := fun u ↦ by
    dsimp [z₂]
    rcases le_or_gt Q (u : ℝ) with hQu | hQu
    · rw [tail_measureReal_eq_zero_of_support_subset_Icc hsupp hQu, mul_zero]
    · exact mul_nonneg (mul_nonneg hp0.le (sub_nonneg.2
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hQu.le hκ.le)))) measureReal_nonneg
  have hz₂_anti : Antitone z₂ := fun u v huv ↦ by
    rcases le_or_gt Q (v : ℝ) with hQv | hQv
    · simpa [z₂, tail_measureReal_eq_zero_of_support_subset_Icc hsupp hQv] using hz₂_nn u
    · have hexp_uv : Real.exp (κ * (u : ℝ)) ≤ Real.exp (κ * (v : ℝ)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 huv) hκ.le)
      have hexp_uQ : Real.exp (κ * (u : ℝ)) ≤ Real.exp (κ * Q) :=
        hexp_uv.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hQv.le hκ.le))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_uv _) hp0.le)
        (measureReal_mono (Ioi_subset_Ioi (NNReal.coe_le_coe.2 huv)) (measure_ne_top μ _))
        measureReal_nonneg (mul_nonneg hp0.le (sub_nonneg.2 hexp_uQ))
  have hcomp_props {h : ℝ≥0 → ℝ} (hh : Antitone h) (hh0 : ∀ u, 0 ≤ h u)
      (hhQ : ∀ u : ℝ≥0, Q ≤ (u : ℝ) → h u = 0) :
      IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi (0 : ℝ)) volume ∧
        Tendsto (renewalConv h (F.esscherTiltNNReal p).renewalMeasure) atTop
          (𝓝 (r * ∫ x in Ioi (0 : ℝ), h x.toNNReal)) ∧
        ∀ t : ℝ≥0, IntegrableOn (fun s ↦ h (t - s)) (Iic t)
          (F.esscherTiltNNReal p).renewalMeasure := by
    have hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi (0 : ℝ)) volume := by
      rw [← Ioo_union_Ici_eq_Ioi hQ]
      refine (Measure.integrableOn_of_bounded (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (hh.measurable.comp measurable_real_toNNReal).aestronglyMeasurable (M := h 0) ?_).union
        ((integrableOn_zero (s := Ici Q) (μ := volume)).congr_fun
          (fun x hx ↦ (hhQ x.toNNReal (by rwa [Real.coe_toNNReal x (hQ.le.trans hx)])).symm)
          measurableSet_Ici)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x.toNNReal)]; exact hh bot_le
    exact ⟨hint,
      (F.esscherTiltNNReal p).tendsto_renewalConv_of_tendsto_measureReal_Ioc
        hFs_zero hlim hh hh0 hint,
      fun t ↦ integrableOn_Iic_sub hh.measurable (C := h 0)
        (fun s _ ↦ by rw [abs_of_nonneg (hh0 s)]; exact hh bot_le)
        (measure_Iic_lt_top (μ := (F.esscherTiltNNReal p).renewalMeasure) (a := t)).ne⟩
  obtain ⟨hint_z₁, hlim₁, hi₁⟩ := hcomp_props hz₁_anti hz₁_nn fun _ hu ↦ by
    dsimp [z₁]; rw [tail_measureReal_eq_zero_of_support_subset_Icc hsupp hu, mul_zero]
  obtain ⟨hint_z₂, hlim₂, hi₂⟩ := hcomp_props hz₂_anti hz₂_nn fun _ hu ↦ by
    dsimp [z₂]; rw [tail_measureReal_eq_zero_of_support_subset_Icc hsupp hu, mul_zero]
  have hconv_eq : renewalConv z (F.esscherTiltNNReal p).renewalMeasure =
      fun t ↦ renewalConv z₁ (F.esscherTiltNNReal p).renewalMeasure t -
        renewalConv z₂ (F.esscherTiltNNReal p).renewalMeasure t := by
    ext t; rw [hz_eq, renewalConv_sub (hi₁ t) (hi₂ t)]
  have hint_sub : (∫ x in Ioi (0 : ℝ), z₁ x.toNNReal) - (∫ x in Ioi (0 : ℝ), z₂ x.toNNReal) =
      ∫ x in Ioi (0 : ℝ), μ.defectiveRenewalKernel p x := by
    rw [← integral_sub hint_z₁ hint_z₂]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hzx : z x.toNNReal = z₁ x.toNNReal - z₂ x.toNNReal := congrFun hz_eq x.toNNReal
    rw [← hzx]; dsimp only [z]; rw [Real.coe_toNNReal x hx.le]
  rw [hconv_eq, ← hint_sub, mul_sub]
  exact hlim₁.sub hlim₂

end MeasureTheory.Measure
