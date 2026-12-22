module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.MeasureTheory.Function.Lp.Duality
public import TauCeti.MeasureTheory.Integral.RieszThorin
import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.InnerProductSpace.ExtremalRpow
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The Riesz–Thorin Interpolation Theorem for Complex Hilbert Spaces

Let `E` be a complex Hilbert space and let `T` be a complex-linear operator from `E`-valued
simple functions on `(α, μ)` to almost-everywhere classes of `E`-valued measurable functions on
`(β, ν)`, bounded from `L^{p₀}` to `L^{q₀}` with norm `M₀` and from `L^{p₁}` to `L^{q₁}` with
norm `M₁`. For `0 < θ < 1` and the intermediate exponents

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`,

we prove `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` for every simple `f : SimpleFunc α E`.
When `q < ∞` this holds on an arbitrary target measure space
(`MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top`), and when `(β, ν)` is
σ-finite it holds for all `1 ≤ q ≤ ∞`
(`MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert`).

## Main declarations

* `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top`: Hilbert-space
  Riesz–Thorin interpolation for `q < ∞` on an arbitrary measure space.
* `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert`: Hilbert-space Riesz–Thorin
  interpolation for `1 ≤ q ≤ ∞` on a σ-finite target measure space.

## References

* Yaogan Mensah, *Sobolev spaces of vector-valued functions on compact groups*, arXiv:2406.10191
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Complex
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

open TauCeti

namespace HilbertRieszThorin

section AnalyticFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Scalar multiplier `‖v‖ ^ (w - 1)` for `v ≠ 0`, vanishing at `0`. -/
private noncomputable def powCoeff (w : ℂ) (v : E) : ℂ := by
  classical
  exact if v = 0 then 0 else exp ((w - 1) * (Real.log ‖v‖ : ℂ))

/-- Analytic family map `v ↦ ‖v‖ ^ (w - 1) • v`, with `0 ↦ 0`. -/
private noncomputable def powSignVec (w : ℂ) (v : E) : E :=
  powCoeff w v • v

omit [InnerProductSpace ℂ E] in
private theorem powCoeff_zero_right (w : ℂ) : powCoeff w (0 : E) = 0 := by
  classical
  simp [powCoeff]

omit [InnerProductSpace ℂ E] in
private theorem powCoeff_of_ne_zero (w : ℂ) {v : E} (hv : v ≠ 0) :
    powCoeff w v = exp ((w - 1) * (Real.log ‖v‖ : ℂ)) := by
  classical
  simp [powCoeff, hv]

private theorem powSignVec_zero_right (w : ℂ) : powSignVec w (0 : E) = 0 := by
  simp [powSignVec, powCoeff_zero_right]

private theorem powSignVec_one (v : E) : powSignVec 1 v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact powSignVec_zero_right 1
  · simp [powSignVec, powCoeff_of_ne_zero _ hv]

omit [InnerProductSpace ℂ E] in
private theorem star_powCoeff_star (w : ℂ) (v : E) :
    star (powCoeff (star w) v) = powCoeff w v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [powCoeff_zero_right]
  · rw [powCoeff_of_ne_zero _ hv, powCoeff_of_ne_zero _ hv, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_comm]

omit [InnerProductSpace ℂ E] in
private theorem differentiable_powCoeff (v : E) : Differentiable ℂ (fun w => powCoeff w v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [powCoeff_zero_right]
  · simp_rw [powCoeff_of_ne_zero _ hv]
    fun_prop

private theorem norm_powSignVec_le (w : ℂ) (v : E) : ‖powSignVec w v‖ ≤ ‖v‖ ^ w.re := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [powSignVec_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [powSignVec, powCoeff_of_ne_zero _ hv, norm_smul, Complex.norm_exp]
    simp only [sub_mul, one_mul, sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    rw [Real.exp_sub, Real.exp_log hpos, div_mul_cancel₀ _ hpos.ne', Real.rpow_def_of_pos hpos,
      mul_comm]

end AnalyticFamily

/-- The slope `(a₁ - a₀) / a` of the exponent family, where `a = (1 - θ) a₀ + θ a₁`. -/
private noncomputable def slope (a₀ a₁ θ : ℝ) : ℝ := (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

/-- The affine exponent `1 + (z - θ) (a₁ - a₀) / a`. -/
private noncomputable def expo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ := 1 + (z - θ) * (slope a₀ a₁ θ : ℂ)

private theorem differentiable_expo (a₀ a₁ θ : ℝ) : Differentiable ℂ (expo a₀ a₁ θ) := by
  unfold expo
  fun_prop

private theorem re_expo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (expo a₀ a₁ θ z).re = 1 + (z.re - θ) * slope a₀ a₁ θ := by
  simp [expo]

private theorem expo_self (a₀ a₁ θ : ℝ) : expo a₀ a₁ θ θ = 1 := by simp [expo]

private theorem re_expo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (expo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_expo, slope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]
    ring

private theorem re_expo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (expo a₀ a₁ θ z).re := by
  have h := re_expo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by
    have := sub_pos.2 hθ1
    positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_expo, slope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1
      have := sub_nonneg.2 hz.2
      positivity
    nlinarith

private theorem norm_powCoeff_expo_le {E : Type*} [NormedAddCommGroup E]
    {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (v : E) :
    ‖powCoeff (expo a₀ a₁ θ z) v‖ ≤ Real.exp (|slope a₀ a₁ θ| * |Real.log ‖v‖|) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [powCoeff_zero_right]
  · rw [powCoeff_of_ne_zero _ hv, Complex.norm_exp]
    simp only [expo, add_sub_cancel_left, mul_re, sub_re, ofReal_re, sub_im, ofReal_im, sub_zero,
      mul_zero, mul_im]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul]
    have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
    calc |z.re - θ| * |slope a₀ a₁ θ| * |Real.log ‖v‖|
        ≤ 1 * |slope a₀ a₁ θ| * |Real.log ‖v‖| := by gcongr
      _ = |slope a₀ a₁ θ| * |Real.log ‖v‖| := by ring

section SimpleDecomp

variable {γ E : Type*} [MeasurableSpace γ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The fibre component `(const γ c).restrict (u ⁻¹' {c})` of a simple function `u`. -/
private noncomputable def fiberInd (u : SimpleFunc γ E) (c : E) : SimpleFunc γ E :=
  (SimpleFunc.const γ c).restrict (u ⁻¹' {c})

omit [InnerProductSpace ℂ E] in
private theorem fiberInd_apply_self (u : SimpleFunc γ E) (c : E) (x : γ) (h : u x = c) :
    fiberInd u c x = c := by
  simp [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), h]

omit [InnerProductSpace ℂ E] in
private theorem fiberInd_apply_of_ne (u : SimpleFunc γ E) (c : E) (x : γ) (h : u x ≠ c) :
    fiberInd u c x = 0 := by
  simp [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), h]

private theorem map_powSignVec_eq_sum (u : SimpleFunc γ E) (w : ℂ) :
    u.map (powSignVec w) = ∑ c ∈ u.range, powCoeff w c • fiberInd u c := by
  ext x
  rw [SimpleFunc.map_apply, powSignVec]
  have hsum : ⇑(∑ c ∈ u.range, powCoeff w c • fiberInd u c) =
      ∑ c ∈ u.range, ⇑(powCoeff w c • fiberInd u c) :=
    map_sum (⟨⟨_, FunLike.coe_zero⟩, FunLike.coe_add⟩ : SimpleFunc γ E →+ γ → E) _ _
  rw [hsum, Finset.sum_apply, Finset.sum_eq_single (u x)]
  · simp [fiberInd_apply_self]
  · intro c _ hc
    simp [fiberInd_apply_of_ne _ _ _ hc.symm]
  · exact fun h => absurd (u.mem_range_self x) h

private theorem memLp_fiberInd {ρ : Measure γ} (u : SimpleFunc γ E) {t : ℝ≥0∞} {w : ℂ} {c : E}
    (hc : c ≠ 0) (hu : MemLp (u.map (powSignVec w)) t ρ) : MemLp (fiberInd u c) t ρ := by
  have hne : powCoeff w c ≠ 0 := by
    rw [powCoeff_of_ne_zero _ hc]
    exact Complex.exp_ne_zero _
  refine hu.of_le_mul (fiberInd u c).aestronglyMeasurable (c := ‖powCoeff w c‖⁻¹)
    (ae_of_all _ fun x => ?_)
  rw [SimpleFunc.map_apply, powSignVec]
  rcases eq_or_ne (u x) c with h | h
  · rw [fiberInd_apply_self _ _ _ h, h, norm_smul, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne), one_mul]
  · rw [fiberInd_apply_of_ne _ _ _ h, norm_zero]
    positivity

private theorem map_powSignVec_one (u : SimpleFunc γ E) : u.map (powSignVec 1) = u :=
  SimpleFunc.ext fun x => powSignVec_one (u x)

end SimpleDecomp

section DualityHelpers

private theorem integrable_inner_of_memLp {γ H : Type*} {mγ : MeasurableSpace γ}
    {ρ : Measure γ} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : γ → H} (hu : MemLp u p ρ) (hv : MemLp v q ρ) :
    Integrable (fun x => ⟪u x, v x⟫_ℂ) ρ :=
  (hu.norm.integrable_mul hv.norm).mono'
    ((continuous_inner (𝕜 := ℂ) (E := H)).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (ae_of_all _ fun x => by
      simpa using norm_inner_le_norm (u x) (v x))

/-- Norming `L^q` functions with values in a complex inner product space by simple functions,
for `q < ∞` on an arbitrary measure space. -/
private theorem eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top
    {γ H : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q q' : ℝ≥0∞}
    [hqq : q.HolderConjugate q'] {h : γ → H} (hh : MemLp h q ρ) (hq : q ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc γ H, MemLp g q' ρ →
      ‖∫ x, ⟪g x, h x⟫_ℂ ∂ρ‖ₑ ≤ C * eLpNorm g q' ρ) :
    eLpNorm h q ρ ≤ C := by
  have hq1 : 1 ≤ q := hqq.one_le
  have hq0 : q ≠ 0 := hqq.ne_zero
  set r := q.toReal
  have hr1 : 1 ≤ r := by simpa using ENNReal.toReal_mono hq hq1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  obtain ⟨φ, hφ, hφmem⟩ := hh.exists_simpleFunc_eLpNorm_sub_lt hq hε2
  set g : SimpleFunc γ H := φ.map fun c => ((‖c‖ ^ (r - 2) : ℝ) : ℂ) • c with hg_def
  have hg_norm : ∀ x, ‖g x‖ ≤ ‖φ x‖ ^ (r - 1) := fun x => by
    simpa [hg_def] using norm_ofReal_rpow_sub_two_smul_le (𝕜 := ℂ) r (φ x)
  have hφg : ∀ x, ⟪g x, φ x⟫_ℂ = ((‖φ x‖ ^ r : ℝ) : ℂ) := fun x => by
    simp only [hg_def, SimpleFunc.coe_map, Function.comp_apply, inner_smul_left,
      Complex.conj_ofReal]
    rw [← inner_smul_right]
    exact inner_ofReal_rpow_sub_two_smul (𝕜 := ℂ) (by linarith : r ≠ 0) (φ x)
  set X := eLpNorm φ q ρ
  have hX : X ≠ ∞ := hφmem.eLpNorm_lt_top.ne
  have hgX : eLpNorm g q' ρ ≤ X ^ (r - 1) :=
    eLpNorm_le_eLpNorm_rpow_toReal_sub_one hq g.aestronglyMeasurable (ae_of_all _ hg_norm)
  have hgmem : MemLp g q' ρ :=
    (memLp_iff_eLpNorm_of_ne_zero hqq.symm.ne_zero).2
      (hgX.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) hX))
  have hXr : X ^ r ≤ ‖∫ x, ⟪g x, φ x⟫_ℂ ∂ρ‖ₑ := by
    simp_rw [hφg]
    exact (hφmem.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℂ) hq0 hq).le
  have hqq' : q'.HolderConjugate q := hqq.symm
  have hsplit : ‖∫ x, ⟪g x, φ x⟫_ℂ ∂ρ‖ₑ ≤ (C + ε / 2) * X ^ (r - 1) := by
    have hint₁ : Integrable (fun x => ⟪g x, h x⟫_ℂ) ρ := integrable_inner_of_memLp hgmem hh
    have hint₂ : Integrable (fun x => ⟪g x, h x - φ x⟫_ℂ) ρ :=
      integrable_inner_of_memLp hgmem (hh.sub hφmem)
    have heq : ∫ x, ⟪g x, φ x⟫_ℂ ∂ρ =
        ∫ x, ⟪g x, h x⟫_ℂ ∂ρ - ∫ x, ⟪g x, h x - φ x⟫_ℂ ∂ρ := by
      rw [← integral_sub hint₁ hint₂]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← inner_sub_right, sub_sub_cancel]
    calc ‖∫ x, ⟪g x, φ x⟫_ℂ ∂ρ‖ₑ
        ≤ ‖∫ x, ⟪g x, h x⟫_ℂ ∂ρ‖ₑ + ‖∫ x, ⟪g x, h x - φ x⟫_ℂ ∂ρ‖ₑ := by
          rw [heq]
          exact eNorm_sub_le
      _ ≤ C * eLpNorm g q' ρ + eLpNorm (⇑g) q' ρ * eLpNorm (h - ⇑φ) q ρ := by
          gcongr
          · exact hC g hgmem
          · exact enorm_integral_inner_le
      _ ≤ (C + ε / 2) * X ^ (r - 1) := by
          rw [mul_comm (eLpNorm (⇑g) q' ρ), ← add_mul]
          gcongr
  have hXle : X ≤ C + ε / 2 := ENNReal.le_of_rpow_le_mul_rpow_sub_one hX (hXr.trans hsplit)
  calc eLpNorm h q ρ = eLpNorm ((h - ⇑φ) + ⇑φ) q ρ := by simp
    _ ≤ eLpNorm (h - ⇑φ) q ρ + X := eLpNorm_add_le hq1
    _ ≤ ε / 2 + (C + ε / 2) := by gcongr
    _ = C + ε := by rw [add_comm, add_assoc, ENNReal.add_halves]

/-- Norming `L^∞` functions with values in a complex inner product space by simple functions
in `L¹`, on a σ-finite measure space. -/
private theorem eLpNorm_top_le_of_forall_enorm_integral_inner_le
    {γ H : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SigmaFinite ρ]
    {h : γ → H} (hh : AEStronglyMeasurable h ρ) {C : ℝ≥0∞}
    (hC : ∀ g : SimpleFunc γ H, MemLp g 1 ρ →
      ‖∫ x, ⟪g x, h x⟫_ℂ ∂ρ‖ₑ ≤ C * eLpNorm g 1 ρ) :
    eLpNorm h ∞ ρ ≤ C := by
  by_contra! hlt
  obtain ⟨t, hCt, htN⟩ := exists_between hlt
  have ht0 : 0 < t := lt_of_le_of_lt (zero_le (a := C)) hCt
  have hCtop : C ≠ ∞ := (hCt.trans (htN.trans_le le_top)).ne
  set h' := hh.mk h
  have hhh' : h =ᵐ[ρ] h' := hh.ae_eq_mk
  have hh' : StronglyMeasurable h' := hh.stronglyMeasurable_mk
  have hE : MeasurableSet {x | t < ‖h' x‖ₑ} :=
    measurableSet_lt measurable_const hh'.eNorm
  have hG (N : ℕ) : MeasurableSet {x | ‖h' x‖ₑ ≤ N} :=
    measurableSet_le hh'.eNorm measurable_const
  have hpos : 0 < ρ {x | t < ‖h' x‖ₑ} := by
    refine pos_iff_ne_zero.2 fun hnull => htN.not_ge ?_
    rw [eLpNorm_exponent_top hh]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hhh', measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
    rw [hx]
    simpa using hx'
  have hcover : {x | t < ‖h' x‖ₑ} ⊆ ⋃ N : ℕ, {x | t < ‖h' x‖ₑ} ∩ {x | ‖h' x‖ₑ ≤ N} :=
    fun x hx => by
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (eNorm_ne_top (x := h' x))
      exact Set.mem_iUnion.2 ⟨N, hx, hN.le⟩
  obtain ⟨N, hNpos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hpos.trans_le (measure_mono hcover)).ne'
  obtain ⟨S, hSm, hSE, hSpos, hStop⟩ :=
    Measure.exists_subset_measure_lt_top (hE.inter (hG N)) hNpos
  set u : γ → H := S.indicator fun x => ((‖h' x‖⁻¹ : ℝ) : ℂ) • h' x with hu_def
  have hum : StronglyMeasurable u :=
    ((RCLike.continuous_ofReal.comp_stronglyMeasurable
      hh'.norm.measurable.inv.stronglyMeasurable).smul hh').indicator hSm
  have hu_norm : ∀ x, ‖u x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ S
    · rw [hu_def, Set.indicator_of_mem hx, norm_smul, norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      rcases eq_or_ne ‖h' x‖ 0 with h0 | h0
      · simp [h0]
      · rw [inv_mul_cancel₀ h0]
    · simp [hu_def, Set.indicator_of_notMem hx]
  have hu_supp : ∀ x, x ∉ S → u x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have hu_mem : MemLp u 1 ρ :=
    (memLp_top_of_bound hum.aestronglyMeasurable 1
      (ae_of_all _ hu_norm)).mono_exponent_of_measure_support_ne_top hu_supp hStop.ne le_top
  have hu_L1 : eLpNorm u 1 ρ ≤ ρ S := by
    have hu_ind : S.indicator u = u := by
      ext x
      by_cases hx : x ∈ S <;> simp [hu_def, hx]
    conv_lhs => rw [← hu_ind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet]
    calc eLpNorm u 1 (ρ.restrict S)
        ≤ eLpNorm u ∞ (ρ.restrict S) *
            ρ.restrict S Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hum.aestronglyMeasurable.restrict
      _ ≤ 1 * ρ S := by
          simp only [ENNReal.toReal_one, ENNReal.toReal_top, div_zero, sub_zero, div_one,
            ENNReal.rpow_one, Measure.restrict_apply_univ]
          gcongr
          exact (eLpNorm_le_of_ae_bound hum.aestronglyMeasurable.restrict
            (ae_of_all _ hu_norm)).trans_eq (by simp)
      _ = ρ S := one_mul _
  have hSh_bound : ∀ x, ‖S.indicator h' x‖ ≤ N := fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hle : ‖h' x‖ₑ ≤ (N : ℝ≥0∞) := (hSE hx).2
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
    · simp [Set.indicator_of_notMem hx]
  have hSh_top : MemLp (S.indicator h') ∞ ρ :=
    memLp_top_of_bound (hh'.indicator hSm).aestronglyMeasurable N (ae_of_all _ hSh_bound)
  have hSh_eLpTop : eLpNorm (S.indicator h') ∞ ρ ≤ N :=
    (eLpNorm_le_of_ae_bound (hh'.indicator hSm).aestronglyMeasurable
      (ae_of_all _ hSh_bound)).trans_eq (by simp)
  have hSh_one : MemLp (S.indicator h') 1 ρ :=
    hSh_top.mono_exponent_of_measure_support_ne_top
      (fun x hx => Set.indicator_of_notMem hx h') hStop.ne le_top
  have h_inner_u : ∀ x, ⟪u x, h' x⟫_ℂ = ((‖S.indicator h' x‖ : ℝ) : ℂ) := fun x => by
    by_cases hx : x ∈ S
    · have hpos_x : 0 < ‖h' x‖ := by
        rw [← ENNReal.ofReal_pos, ofReal_norm]
        exact ht0.trans (hSE hx).1
      rw [hu_def, Set.indicator_of_mem hx, Set.indicator_of_mem hx, inner_smul_left,
        Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, sq, ← mul_assoc]
      change ((‖h' x‖⁻¹ : ℝ) : ℂ) * ((‖h' x‖ : ℝ) : ℂ) * ((‖h' x‖ : ℝ) : ℂ) =
        ((‖h' x‖ : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos_x.ne', Complex.ofReal_one, one_mul]
    · rw [hu_def, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_left,
        norm_zero, Complex.ofReal_zero]
  have hlow : t * ρ S ≤ ‖∫ x, ⟪u x, h x⟫_ℂ ∂ρ‖ₑ := by
    have hint_eq : ∫ x, ⟪u x, h x⟫_ℂ ∂ρ = ∫ x, ((‖S.indicator h' x‖ : ℝ) : ℂ) ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hhh'] with x hx
      rw [hx, h_inner_u]
    rw [hint_eq]
    have hrpow := hSh_one.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℂ) one_ne_zero
      ENNReal.one_ne_top
    calc t * ρ S
        ≤ eLpNorm (S.indicator h') 1 ρ := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm.nullMeasurableSet,
            eLpNorm_one_eq_lintegral_eNorm hh'.aestronglyMeasurable.restrict, ← setLIntegral_const]
          exact setLIntegral_mono_ae hh'.aestronglyMeasurable.eNorm.restrict
            (ae_of_all _ fun x hx => (hSE hx).1.le)
      _ = ‖∫ x, ((‖S.indicator h' x‖ : ℝ) : ℂ) ∂ρ‖ₑ := by
          simpa using hrpow
  have hle_mul : t * ρ S ≤ C * ρ S := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    set M : ℝ≥0∞ := (N : ℝ≥0∞) + C + 1
    have hM_ne_top : M ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hCtop⟩, ENNReal.one_ne_top⟩
    have hM_pos : 0 < M := by positivity
    set ε : ℝ≥0∞ := δ / M
    have hε : ε ≠ 0 := ENNReal.div_ne_zero.2 ⟨ENNReal.coe_ne_zero.2 hδ.ne', hM_ne_top⟩
    obtain ⟨g, hg_sub, hg_mem⟩ := hu_mem.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε
    set gS : SimpleFunc γ H := g.restrict S with hgS_def
    have hgS_le : ∀ x, ‖gS x‖ ≤ ‖g x‖ := fun x => by
      by_cases hx : x ∈ S
      · rw [hgS_def, SimpleFunc.restrict_apply _ hSm, Set.indicator_of_mem hx]
      · rw [hgS_def, SimpleFunc.restrict_apply _ hSm, Set.indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    have hgS_mem : MemLp gS 1 ρ :=
      hg_mem.of_le_mul gS.aestronglyMeasurable (c := 1)
        (ae_of_all _ fun x => by simpa using hgS_le x)
    have hgS_L1 : eLpNorm gS 1 ρ ≤ ρ S + ε := by
      calc eLpNorm gS 1 ρ
          ≤ eLpNorm (fun x => ‖g x‖) 1 ρ := eLpNorm_mono_real gS.aestronglyMeasurable hgS_le
        _ = eLpNorm g 1 ρ := eLpNorm_norm (⇑g) g.aestronglyMeasurable
        _ = eLpNorm (u - (u - ⇑g)) 1 ρ := by simp
        _ ≤ eLpNorm u 1 ρ + eLpNorm (u - ⇑g) 1 ρ := eLpNorm_sub_le le_rfl
        _ ≤ ρ S + ε := add_le_add hu_L1 hg_sub.le
    have hugS_le : ∀ x, ‖u x - gS x‖ ≤ ‖u x - g x‖ := fun x => by
      by_cases hx : x ∈ S
      · rw [hgS_def, SimpleFunc.restrict_apply _ hSm, Set.indicator_of_mem hx]
      · rw [hu_supp x hx, hgS_def, SimpleFunc.restrict_apply _ hSm, Set.indicator_of_notMem hx,
          sub_zero, norm_zero]
        exact norm_nonneg _
    have hugS_L1 : eLpNorm (u - ⇑gS) 1 ρ ≤ ε :=
      ((eLpNorm_mono_real (hu_mem.sub hgS_mem).aestronglyMeasurable hugS_le).trans_eq
        (eLpNorm_norm (u - ⇑g) (hu_mem.sub hg_mem).aestronglyMeasurable)).trans hg_sub.le
    have h_ae_u : (fun x => ⟪u x, h x⟫_ℂ) =ᵐ[ρ] (fun x => ⟪u x, S.indicator h' x⟫_ℂ) := by
      filter_upwards [hhh'] with x hx
      by_cases hxS : x ∈ S
      · rw [hx, Set.indicator_of_mem hxS]
      · simp [hu_supp x hxS]
    have h_ae_gS : (fun x => ⟪gS x, h x⟫_ℂ) =ᵐ[ρ] (fun x => ⟪gS x, S.indicator h' x⟫_ℂ) := by
      filter_upwards [hhh'] with x hx
      by_cases hxS : x ∈ S
      · rw [hx, Set.indicator_of_mem hxS]
      · have hgS0 : gS x = 0 := by
          rw [hgS_def, SimpleFunc.restrict_apply _ hSm, Set.indicator_of_notMem hxS]
        simp [hgS0]
    have h_ae_diff :
        (fun x => ⟪u x - gS x, h x⟫_ℂ) =ᵐ[ρ] (fun x => ⟪u x - gS x, S.indicator h' x⟫_ℂ) := by
      filter_upwards [hhh'] with x hx
      by_cases hxS : x ∈ S
      · rw [hx, Set.indicator_of_mem hxS]
      · have hgS0 : gS x = 0 := by
          rw [hgS_def, SimpleFunc.restrict_apply _ hSm, Set.indicator_of_notMem hxS]
        simp [hu_supp x hxS, hgS0]
    have hint_diff : Integrable (fun x => ⟪u x - gS x, S.indicator h' x⟫_ℂ) ρ :=
      integrable_inner_of_memLp (hu_mem.sub hgS_mem) hSh_top
    have hint_gS : Integrable (fun x => ⟪gS x, S.indicator h' x⟫_ℂ) ρ :=
      integrable_inner_of_memLp hgS_mem hSh_top
    have hsplit : ‖∫ x, ⟪u x, h x⟫_ℂ ∂ρ‖ₑ ≤
        ‖∫ x, ⟪u x - gS x, h x⟫_ℂ ∂ρ‖ₑ + ‖∫ x, ⟪gS x, h x⟫_ℂ ∂ρ‖ₑ := by
      rw [integral_congr_ae h_ae_u, integral_congr_ae h_ae_diff, integral_congr_ae h_ae_gS]
      have hint_eq : ∫ x, ⟪u x, S.indicator h' x⟫_ℂ ∂ρ =
          ∫ x, ⟪u x - gS x, S.indicator h' x⟫_ℂ ∂ρ + ∫ x, ⟪gS x, S.indicator h' x⟫_ℂ ∂ρ := by
        rw [← integral_add hint_diff hint_gS]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [← inner_add_left, sub_add_cancel]
      rw [hint_eq]
      exact eNorm_add_le _ _
    have hdiff_le : ‖∫ x, ⟪u x - gS x, h x⟫_ℂ ∂ρ‖ₑ ≤ ε * N := by
      rw [integral_congr_ae h_ae_diff]
      calc ‖∫ x, ⟪u x - gS x, S.indicator h' x⟫_ℂ ∂ρ‖ₑ
          ≤ eLpNorm (u - ⇑gS) 1 ρ * eLpNorm (S.indicator h') ∞ ρ := enorm_integral_inner_le
        _ ≤ ε * N := mul_le_mul' hugS_L1 hSh_eLpTop
    have hgS_le_int : ‖∫ x, ⟪gS x, h x⟫_ℂ ∂ρ‖ₑ ≤ C * (ρ S + ε) :=
      (hC gS hgS_mem).trans (mul_le_mul_of_nonneg_left hgS_L1 (zero_le (a := C)))
    calc t * ρ S ≤ ‖∫ x, ⟪u x, h x⟫_ℂ ∂ρ‖ₑ := hlow
      _ ≤ ε * N + C * (ρ S + ε) := hsplit.trans (add_le_add hdiff_le hgS_le_int)
      _ = C * ρ S + ε * ((N : ℝ≥0∞) + C) := by ring
      _ ≤ C * ρ S + ε * M := by
          gcongr
          exact le_self_add
      _ = C * ρ S + δ := by
          rw [ENNReal.div_mul_cancel hM_pos.ne' hM_ne_top]
  exact ((ENNReal.mul_le_mul_iff_left hSpos.ne' hStop.ne).1 hle_mul).not_gt hCt

end DualityHelpers

section ThreeLines

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]

private theorem eLpNorm_le_of_le_mul_eq_zero {g : β →ₘ[ν] E} {f : SimpleFunc α E}
    {r q p' : ℝ≥0∞} (hr : r ≠ 0) {M : ℝ≥0} (h : eLpNorm g r ν ≤ M * eLpNorm f p' μ)
    (h0 : (M : ℝ≥0∞) * eLpNorm f p' μ = 0) (C : ℝ≥0∞) : eLpNorm g q ν ≤ C := by
  rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff hr).1 (nonpos_iff_eq_zero.1 (h.trans_eq h0)))]
  simp

variable [InnerProductSpace ℂ E]

private theorem integral_inner_map_powSignVec_eq_sum
    (T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E)) (f : SimpleFunc α E) (g : SimpleFunc β E)
    (w w' : ℂ)
    (hint : ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y => ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ) ν) :
    ∫ y, ⟪g.map (powSignVec (star w')) y, T (f.map (powSignVec w)) y⟫_ℂ ∂ν =
      ∑ d ∈ g.range, ∑ c ∈ f.range,
        powCoeff w' d * powCoeff w c * ∫ y, ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ ∂ν := by
  have hT : ⇑(T (f.map (powSignVec w))) =ᵐ[ν]
      fun y => ∑ c ∈ f.range, powCoeff w c • T (fiberInd f c) y := by
    rw [map_powSignVec_eq_sum, map_sum]
    simp_rw [map_smul]
    filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun c _ => AEEqFun.coeFn_smul (powCoeff w c) (T (fiberInd f c)))]
      with y hy
    rw [hy, Finset.sum_apply]
    rfl
  have hterm : ∀ d ∈ g.range, ∀ c ∈ f.range, Integrable (fun y =>
      powCoeff w' d * powCoeff w c * ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ) ν := by
    intro d hd c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [powCoeff_zero_right]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [powCoeff_zero_right]
    exact (hint c hc hc0 d hd hd0).const_mul _
  have hg_sum : ⇑(g.map (powSignVec (star w'))) =
      ∑ d ∈ g.range, ⇑(powCoeff (star w') d • fiberInd g d) := by
    rw [map_powSignVec_eq_sum]
    exact map_sum (⟨⟨_, FunLike.coe_zero⟩, FunLike.coe_add⟩ : SimpleFunc β E →+ β → E) _ _
  calc ∫ y, ⟪g.map (powSignVec (star w')) y, T (f.map (powSignVec w)) y⟫_ℂ ∂ν
      = ∫ y, ∑ d ∈ g.range, ∑ c ∈ f.range,
          powCoeff w' d * powCoeff w c * ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hT] with y hy
        rw [hy, hg_sum, Finset.sum_apply, sum_inner]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_left, inner_smul_right,
          ← RCLike.star_def, star_powCoeff_star, mul_assoc]
    _ = ∑ d ∈ g.range, ∑ c ∈ f.range,
          powCoeff w' d * powCoeff w c * ∫ y, ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ ∂ν := by
        rw [integral_finsetSum _ fun d hd => integrable_finsetSum _ fun c hc => hterm d hd c hc]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [integral_finsetSum _ fun c hc => hterm d hd c hc]
        exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _

private theorem ofReal_re_expo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.2 hz.2
  have hre := re_expo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹)) (ENNReal.toReal_nonneg (a := s₁⁻¹))
    hθ z
  have hnn := re_expo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs, ← ENNReal.ofReal_mul hnn,
    hre, ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1, ENNReal.ofReal_toReal h₀,
    ENNReal.ofReal_toReal h₁]

private theorem eLpNorm_map_powSignVec_le_one {γ : Type*} {mγ : MeasurableSpace γ}
    {ρ : Measure γ} (u : SimpleFunc γ E) {s t : ℝ≥0∞} {w : ℂ}
    (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s ρ ≤ 1) :
    eLpNorm (u.map (powSignVec w)) t ρ ≤ 1 :=
  (eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x => norm_powSignVec_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private theorem eLpNorm_map_powSignVec_of_re_eq_zero
    {γ : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ} (u : SimpleFunc γ E)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z w : ℂ} (hz : z.re = 0)
    (hw : w.re = (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re) :
    eLpNorm (u.map (powSignVec w)) s₀ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSignVec_le_one u (hw ▸ re_expo_nonneg
    (ENNReal.toReal_nonneg (a := s₀⁻¹)) (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz') ?_ hu
  rw [hw, ofReal_re_expo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero]

private theorem eLpNorm_map_powSignVec_of_re_eq_one
    {γ : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ} (u : SimpleFunc γ E)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z w : ℂ} (hz : z.re = 1)
    (hw : w.re = (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re) :
    eLpNorm (u.map (powSignVec w)) s₁ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSignVec_le_one u (hw ▸ re_expo_nonneg
    (ENNReal.toReal_nonneg (a := s₀⁻¹)) (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz') ?_ hu
  rw [hw, ofReal_re_expo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp only [sub_self, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_one, one_mul, zero_add]

private theorem norm_integral_inner_le_of_eLpNorm_le_one
    (T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E))
    {s t t' : ℝ≥0∞} [t.HolderConjugate t'] {M : ℝ≥0}
    (hT : ∀ f, eLpNorm (T f) t ν ≤ M * eLpNorm f s μ) {u : SimpleFunc α E}
    {v : SimpleFunc β E} (hu : eLpNorm u s μ ≤ 1) (hv : eLpNorm v t' ν ≤ 1) :
    ‖∫ y, ⟪v y, T u y⟫_ℂ ∂ν‖ ≤ M := by
  have h : ‖∫ y, ⟪v y, T u y⟫_ℂ ∂ν‖ₑ ≤ M := by
    calc ‖∫ y, ⟪v y, T u y⟫_ℂ ∂ν‖ₑ ≤ eLpNorm v t' ν * eLpNorm (T u) t ν :=
          enorm_integral_inner_le
      _ ≤ 1 * (M * eLpNorm u s μ) := by gcongr; exact hT u
      _ ≤ 1 * (M * 1) := by gcongr
      _ = M := by simp
  exact_mod_cast eNorm_le_coe.1 h

private theorem integrable_inner_fiberInd (T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E))
    {p₀ p₁ p q₀ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hq₀' : q₀' ≠ 0)
    (hq₁' : q₁' ≠ 0)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ) {f : SimpleFunc α E}
    {g : SimpleFunc β E} (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y => ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ) ν := by
  intro c _ hc d _ hd
  have hχ : MemLp (fiberInd f c) p₀ μ :=
    memLp_fiberInd f (w := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ 0) hc <|
      (memLp_iff_eLpNorm_of_ne_zero hp₀).2 <|
        (eLpNorm_map_powSignVec_of_re_eq_zero f hp₀ hp₁ hθ hp hf (by simp) rfl).trans_lt
          ENNReal.one_lt_top
  have hTχ : MemLp (T (fiberInd f c)) q₀ ν :=
    (memLp_iff_eLpNorm_of_ne_zero hq₀.ne_zero).2
      ((h₀ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hχ.eLpNorm_lt_top))
  have hχ' : MemLp (fiberInd g d) q₀' ν :=
    memLp_fiberInd g (w := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ 0) hd <|
      (memLp_iff_eLpNorm_of_ne_zero hq₀').2 <|
        (eLpNorm_map_powSignVec_of_re_eq_zero g hq₀' hq₁' hθ hq' hg (by simp) rfl).trans_lt
          ENNReal.one_lt_top
  exact integrable_inner_of_memLp hχ' hTχ

private theorem norm_integral_inner_le_of_le_one (T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : SimpleFunc α E}
    {g : SimpleFunc β E} (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1) :
    ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  have hq₀' : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁' : q₁' ≠ 0 := hq₁.symm.ne_zero
  set P := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ with hP
  set Q := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ with hQ
  have hint := integrable_inner_fiberInd T hp₀ hp₁ hθ hp hq₀' hq₁' hq' h₀ hf hg
  set I : E → E → ℂ := fun d c => ∫ y, ⟪fiberInd g d y, T (fiberInd f c) y⟫_ℂ ∂ν
  set Φ : ℂ → ℂ := fun z =>
    ∑ d ∈ g.range, ∑ c ∈ f.range, powCoeff (Q z) d * powCoeff (P z) c * I d c with hΦ_def
  have hΦ : ∀ z, Φ z =
      ∫ y, ⟪g.map (powSignVec (star (Q z))) y, T (f.map (powSignVec (P z))) y⟫_ℂ ∂ν :=
    fun z => (integral_inner_map_powSignVec_eq_sum T f g _ _ hint).symm
  have hdiff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun d _ => Differentiable.fun_sum fun c _ => ?_
    have hQd : Differentiable ℂ (fun z => powCoeff (Q z) d) :=
      (differentiable_powCoeff d).comp (hQ ▸ differentiable_expo _ _ _)
    have hPc : Differentiable ℂ (fun z => powCoeff (P z) c) :=
      (differentiable_powCoeff c).comp (hP ▸ differentiable_expo _ _ _)
    exact (hQd.mul hPc).mul_const (I d c)
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ d ∈ g.range, ∑ c ∈ f.range,
      Real.exp (|slope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ| * |Real.log ‖d‖|) *
        Real.exp (|slope (p₀⁻¹).toReal (p₁⁻¹).toReal θ| * |Real.log ‖c‖|) * ‖I d c‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun c _ => ?_))
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_powCoeff_expo_le hθ hz d
    · exact norm_powCoeff_expo_le hθ hz c
  have hb₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := by
    intro z hz
    rw [hΦ]
    exact norm_integral_inner_le_of_eLpNorm_le_one T h₀
      (eLpNorm_map_powSignVec_of_re_eq_zero f hp₀ hp₁ hθ hp hf hz rfl)
      (eLpNorm_map_powSignVec_of_re_eq_zero g hq₀' hq₁' hθ hq' hg hz (by simp [hQ]))
  have hb₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := by
    intro z hz
    rw [hΦ]
    exact norm_integral_inner_le_of_eLpNorm_le_one T h₁
      (eLpNorm_map_powSignVec_of_re_eq_one f hp₀ hp₁ hθ hp hf hz rfl)
      (eLpNorm_map_powSignVec_of_re_eq_one g hq₀' hq₁' hθ hq' hg hz (by simp [hQ]))
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  rw [hΦ, hP, hQ, expo_self, expo_self, star_one, map_powSignVec_one, map_powSignVec_one] at key
  simpa using key

private theorem enorm_integral_inner_le_mul (T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ≠ 0) (hq'0 : q' ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : SimpleFunc α E}
    {g : SimpleFunc β E} (hf : eLpNorm f p μ ≠ ∞) (hg : eLpNorm g q' ν ≠ ∞) :
    ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ * eLpNorm g q' ν := by
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · have hf0' : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp).1 hf0
    have hT0 : eLpNorm (T f) q₀ ν = 0 :=
      nonpos_iff_eq_zero.1 ((h₀ f).trans_eq (by rw [eLpNorm_congr_ae hf0']; simp))
    have hT0' : ⇑(T f) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq₀.ne_zero).1 hT0
    rw [integral_eq_zero_of_ae (hT0'.mono fun y hy => by simp [hy])]
    simp
  rcases eq_or_ne (eLpNorm g q' ν) 0 with hg0 | hg0
  · have hg0' : g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq'0).1 hg0
    rw [integral_eq_zero_of_ae (hg0'.mono fun y hy => by simp [hy])]
    simp
  set a := (eLpNorm f p μ).toReal
  set b := (eLpNorm g q' ν).toReal
  have ha : 0 < a := ENNReal.toReal_pos hf0 hf
  have hb : 0 < b := ENNReal.toReal_pos hg0 hg
  have hfa : eLpNorm (((a⁻¹ : ℝ) : ℂ) • f) p μ ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hf, ENNReal.inv_mul_cancel hf0 hf]
  have hgb : eLpNorm (((b⁻¹ : ℝ) : ℂ) • g) q' ν ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hb.le), ENNReal.ofReal_inv_of_pos hb,
      ENNReal.ofReal_toReal hg, ENNReal.inv_mul_cancel hg0 hg]
  have key := norm_integral_inner_le_of_le_one T hp₀ hp₁ hθ hpθ hq' h₀ h₁ hfa hgb
  have hscale : ∫ y, ⟪(((b⁻¹ : ℝ) : ℂ) • g) y, T (((a⁻¹ : ℝ) : ℂ) • f) y⟫_ℂ ∂ν =
      ((a⁻¹ * b⁻¹ : ℝ) : ℂ) * ∫ y, ⟪g y, T f y⟫_ℂ ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [show ⇑(T (((a⁻¹ : ℝ) : ℂ) • f)) =ᵐ[ν] ((a⁻¹ : ℝ) : ℂ) • ⇑(T f) by
      rw [map_smul]; exact AEEqFun.coeFn_smul _ _] with y hy
    rw [hy, smul_apply, Pi.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [hscale, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] at key
  have hle : ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b := by
    refine ((le_div_iff₀' (by positivity)).2 key).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  calc ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ₑ = ENNReal.ofReal ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ :=
        (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a * b) := ENNReal.ofReal_le_ofReal hle
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ * eLpNorm g q' ν := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]
        congr
        rw [← NNReal.coe_rpow, ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

private theorem eLpNorm_le_of_ne_top_or_sigmaFinite
    {T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α E) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 := one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hq' := inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have := ENNReal.HolderConjugate.conjExponent hq₀
  have := ENNReal.HolderConjugate.conjExponent hq₁
  have := ENNReal.HolderConjugate.conjExponent hq1
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · exact eLpNorm_le_of_le_mul_eq_zero hq₀0 (h₀ f)
      (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]) _
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · exact eLpNorm_le_of_le_mul_eq_zero hq₁0 (h₁ f)
      (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]) _
  by_cases hM : M₀ ^ (1 - θ) * M₁ ^ θ = 0
  · rcases mul_eq_zero.1 hM with h | h
    · exact eLpNorm_le_of_le_mul_eq_zero hq₀0 (h₀ f) (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]) _
    · exact eLpNorm_le_of_le_mul_eq_zero hq₁0 (h₁ f) (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]) _
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hf | hf
  · rw [hf, ENNReal.mul_top (by exact_mod_cast hM)]
    exact le_top
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hf₀, hf₁⟩ : MemLp f p₀ μ ∧ MemLp f p₁ μ := by
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hptop
      exact ⟨f.memLp_top μ, f.memLp_top μ⟩
    · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hptop f
        ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hf.lt_top)
      exact ⟨SimpleFunc.memLp_of_finite_measure_preimage p₀ hfib,
        SimpleFunc.memLp_of_finite_measure_preimage p₁ hfib⟩
  have hT₀ : MemLp (T f) q₀ ν :=
    (memLp_iff_eLpNorm_of_ne_zero hq₀0).2
      ((h₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₀.eLpNorm_lt_top))
  have hT₁ : MemLp (T f) q₁ ν :=
    (memLp_iff_eLpNorm_of_ne_zero hq₁0).2
      ((h₁ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁.eLpNorm_lt_top))
  have hTq : MemLp (T f) q ν := by
    rcases Set.mem_uIcc.1 (mem_uIcc_of_inv_eq hθ' hq) with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact hT₀.of_le_of_le hT₁ hq₀0 h₁' h₂'
    · exact hT₁.of_le_of_le hT₀ hq₁0 h₁' h₂'
  have key : ∀ g : SimpleFunc β E, MemLp g q.conjExponent ν →
      ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ *
        eLpNorm g q.conjExponent ν := fun g hg =>
    enorm_integral_inner_le_mul T hp₀ hp₁ hp0 (ENNReal.HolderConjugate.ne_zero _ q) hθ hp hq'
      h₀ h₁ hf hg.eLpNorm_lt_top.ne
  rcases hν with hqtop | hν
  · exact eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top hTq hqtop key
  · rcases eq_or_ne q ∞ with rfl | hqtop
    · have hkey1 : ∀ g : SimpleFunc β E, MemLp g 1 ν →
          ‖∫ y, ⟪g y, T f y⟫_ℂ ∂ν‖ₑ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ *
            eLpNorm g 1 ν := by
        simpa [ENNReal.HolderConjugate.top_one.conjExponent_eq] using key
      exact eLpNorm_top_le_of_forall_enorm_integral_inner_le (T f).aestronglyMeasurable hkey1
    · exact eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top hTq hqtop key

end ThreeLines

end HilbertRieszThorin

open HilbertRieszThorin in
/-- **The Riesz–Thorin interpolation theorem for complex Hilbert spaces**, for a finite target
exponent on an arbitrary measure space `(β, ν)`. Let `T` be a complex-linear map from
`E`-valued simple functions on `(α, μ)` to almost-everywhere classes on `(β, ν)` with
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for all simple `f`, where
`p₀, p₁ ∈ [0, ∞]` and `1 ≤ q₀, q₁ ≤ ∞`. For `0 < θ < 1` and the intermediate exponents
`1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁` with `q < ∞`,

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every simple `f : SimpleFunc α E`. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top
    {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hqtop : q ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α E) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_le_of_ne_top_or_sigmaFinite hq₀ hq₁ hθ hp hq (Or.inl hqtop) h₀ h₁ f

open HilbertRieszThorin in
/-- **The Riesz–Thorin interpolation theorem for complex Hilbert spaces**, on a σ-finite target
measure space `(β, ν)`. Under the hypotheses of
`MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top`, for every `0 < θ < 1` and
intermediate exponents `1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`
(including `q = ∞`),

`‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`

for every simple `f : SimpleFunc α E`. -/
theorem eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert
    {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SigmaFinite ν]
    {T : SimpleFunc α E →ₗ[ℂ] (β →ₘ[ν] E)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : SimpleFunc α E) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  eLpNorm_le_of_ne_top_or_sigmaFinite hq₀ hq₁ hθ hp hq (Or.inr ‹_›) h₀ h₁ f

end MeasureTheory
