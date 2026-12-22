module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Unitary Schrödinger Evolution, Wiener Local Escape, and RAGE Dynamical Tightness

For a bounded self-adjoint operator `T` on a complex Hilbert space `H` (without assuming
separability of `H` unless an explicit `ℤ`-indexed orthonormal basis is given), this module
formalizes the unitary Schrödinger evolution group and the dynamical characterizations of the
continuous and pure-point spectral subspaces:
1. **Unitary Schrödinger evolution group**: `T.schrodingerGroup hT t = ∫ exp(-i t λ) dE_T(λ)`
   forms a strongly continuous one-parameter unitary group acting on every eigenspace
   `ker (T - μ • id)` by scalar multiplication with `exp(-i t μ)`.
2. **Wiener Cesàro local escape**: for every `ψ ∈ (T.realSpectralPVM hT).continuousSubspace` and
   every `ϕ ∈ H`, `(2 * R)⁻¹ * ∫ t in (-R)..R, ‖⟪ϕ, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2 → 0` as
   `R → +∞`.
3. **RAGE dynamical tightness equivalence**: with respect to any orthonormal Hilbert basis
   `b : HilbertBasis ℤ ℂ H`, uniform-in-time spatial tightness
   `sSup ((fun t : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.1, U_T(t) ψ⟫_ℂ‖ ^ 2) '' Set.univ) → 0`
   holds if and only if `ψ ∈ (T.realSpectralPVM hT).purePointSubspace`, guarded by explicit
   `Summable` and `BddAbove` theorems.

## Main declarations

- `TauCeti.BoundedBorelFunction.schrodingerSymbol`,
  `TauCeti.ProjValMeasure.tendsto_cesaro_inner_sq_of_mem_continuousSubspace`: oscillatory
  exponential Borel symbols and PVM-level Wiener Cesàro local escape.
- `ContinuousLinearMap.schrodingerGroup`, `ContinuousLinearMap.schrodingerGroup_mem_unitary`,
  `ContinuousLinearMap.schrodingerGroup_apply_of_mem_ker`,
  `ContinuousLinearMap.continuous_schrodingerGroup_apply`: unitary Schrödinger evolution API.
- `ContinuousLinearMap.tendsto_cesaro_inner_schrodingerGroup_sq`,
  `ContinuousLinearMap.summable_tail_schrodingerGroup`,
  `ContinuousLinearMap.bddAbove_image_tail_schrodingerGroup`,
  `ContinuousLinearMap.tendsto_sSup_tsum_tail_schrodingerGroup_iff_mem_purePointSubspace`,
  `ContinuousLinearMap.tendsto_sSup_tsum_tail_schrodingerGroup_of_purePointSubspace_eq_top`:
  Wiener local escape and RAGE dynamical tightness equivalence.
- `ContinuousLinearMap.exists_nontrivial_rage_tight`,
  `ContinuousLinearMap.exists_nontrivial_not_rage_tight`: `[Nontrivial]` RAGE witnesses.

## References

* Michael Landrigan, Matthew Powell, *Fine dimensional properties of spectral measures*,
  arXiv:2107.10883 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal ComplexConjugate lp

private lemma finset_sum_prop {ι : Type*} (P : (ℝ → ℝ) → Prop) (h0 : P fun _ ↦ 0)
    (hadd : ∀ {f g}, P f → P g → P fun x ↦ f x + g x) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, P (f i)) : P fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact hadd (hf j (Finset.mem_insert_self j t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t))
      (finset_sum_prop (fun g ↦ IntervalIntegrable g volume a b) intervalIntegrable_const
        (fun h₁ h₂ ↦ h₁.add h₂) t
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Bounded Borel exponential symbols and scalar Wiener lemma -/

namespace TauCeti.BoundedBorelFunction

private lemma norm_exp_neg_I_mul_ofReal (t x : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  have hrew : -Complex.I * (t : ℂ) * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

/-- The bounded Borel oscillatory exponential symbol `x ↦ exp(-i t x)` on `ℝ`. -/
def schrodingerSymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  ofFunction (fun x : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) (by fun_prop)
    ⟨1, zero_le_one, fun x ↦ (norm_exp_neg_I_mul_ofReal t x).le⟩

/-- Pointwise evaluation `schrodingerSymbol t x = exp(-i t x)`. -/
@[simp] theorem schrodingerSymbol_apply (t x : ℝ) :
    schrodingerSymbol t x = Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) := by
  rw [schrodingerSymbol, ofFunction_apply]

/-- Function-level characterization of `schrodingerSymbol t`. -/
theorem schrodingerSymbol_def (t : ℝ) :
    (schrodingerSymbol t : ℝ → ℂ) = fun x : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) := by
  ext x; exact schrodingerSymbol_apply t x

/-- Zero-time identity `schrodingerSymbol 0 = 1`. -/
@[simp] theorem schrodingerSymbol_zero : schrodingerSymbol 0 = 1 := by ext x; simp

/-- Exponential group law
`schrodingerSymbol (s + t) = schrodingerSymbol s * schrodingerSymbol t`. -/
theorem schrodingerSymbol_add (s t : ℝ) :
    schrodingerSymbol (s + t) = schrodingerSymbol s * schrodingerSymbol t := by
  ext x
  simp only [schrodingerSymbol_apply, mul_apply, Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

/-- Complex-conjugation involution `star (schrodingerSymbol t) = schrodingerSymbol (-t)`. -/
@[simp] theorem star_schrodingerSymbol (t : ℝ) :
    star (schrodingerSymbol t) = schrodingerSymbol (-t) := by
  ext x
  simp only [star_apply, schrodingerSymbol_apply, RCLike.star_def, ← Complex.exp_conj, map_mul,
    map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1; ring

/-- Pointwise eigenvalue collapse of `schrodingerSymbol t` against the indicator of `{μ}`. -/
theorem schrodingerSymbol_mul_indicator_singleton (t μ : ℝ) :
    schrodingerSymbol t * indicator {μ} (measurableSet_singleton μ) 1 =
      Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) •
        indicator {μ} (measurableSet_singleton μ) 1 := by
  ext x; by_cases hx : x = μ <;> simp [hx]

end TauCeti.BoundedBorelFunction

section ScalarWiener

private lemma integral_cos_mul_symm {R δ : ℝ} (hδ : δ ≠ 0) :
    ∫ t in (-R)..R, Real.cos (t * δ) = 2 * Real.sin (R * δ) / δ := by
  have hcomp : ∫ t in (-R)..R, Real.cos (t * δ) = δ⁻¹ • ∫ u in (-R) * δ..R * δ, Real.cos u :=
    intervalIntegral.integral_comp_mul_right (f := Real.cos) (a := -R) (b := R) hδ
  rw [hcomp, integral_cos, neg_mul, Real.sin_neg, smul_eq_mul]
  ring

private lemma norm_fourier_sq_eq_integral_prod_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ‖∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) ∂μ‖ ^ 2 =
      ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
  have he_int : Integrable e μ :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun x ↦ (TauCeti.BoundedBorelFunction.norm_exp_neg_I_mul_ofReal t x).le)
  have hconj_int : Integrable (fun y : ℝ ↦ conj (e y)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_conj]
        exact (TauCeti.BoundedBorelFunction.norm_exp_neg_I_mul_ofReal t x).le)
  have hsq : (‖∫ x, e x ∂μ‖ ^ 2 : ℝ) = ((∫ x, e x ∂μ) * conj (∫ y, e y ∂μ)).re := by
    have h := Complex.mul_conj (∫ x, e x ∂μ)
    rw [← Complex.normSq_eq_norm_sq]; simpa using congrArg Complex.re h.symm
  have hmul_int : (∫ x, e x ∂μ) * conj (∫ y, e y ∂μ) =
      ∫ p : ℝ × ℝ, e p.1 * conj (e p.2) ∂(μ.prod μ) := by
    rw [← integral_conj]
    exact (integral_prod_mul (μ := μ) (ν := μ) e fun y ↦ conj (e y)).symm
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ e p.1 * conj (e p.2)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [norm_mul, Complex.norm_conj, TauCeti.BoundedBorelFunction.norm_exp_neg_I_mul_ofReal,
        TauCeti.BoundedBorelFunction.norm_exp_neg_I_mul_ofReal, mul_one])
  rw [hsq, hmul_int, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change (e p.1 * conj (e p.2)).re = Real.cos (t * (p.1 - p.2))
  simp only [e, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  have hexp : -Complex.I * (t : ℂ) * (p.1 : ℂ) + - -Complex.I * (t : ℂ) * (p.2 : ℂ) =
      ((-(t * (p.1 - p.2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Real.cos_neg]

private lemma tendsto_cesaro_fourier_sq_of_atomless (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ x : ℝ, μ {x} = 0) :
    Tendsto (fun R : ℝ ↦
      (2 * R)⁻¹ * ∫ t in (-R)..R, ‖∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) ∂μ‖ ^ 2)
      atTop (𝓝 0) := by
  let K : ℝ → ℝ × ℝ → ℝ := fun R p ↦ (2 * R)⁻¹ * ∫ t in (-R)..R, Real.cos (t * (p.1 - p.2))
  have hdiag_null : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp [hμ]
  have hK_eq :
      (fun R : ℝ ↦ ∫ p : ℝ × ℝ, K R p ∂(μ.prod μ)) =ᶠ[atTop]
      (fun R : ℝ ↦
        (2 * R)⁻¹ * ∫ t in (-R)..R,
          ‖∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) ∂μ‖ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp_rw [norm_fourier_sq_eq_integral_prod_cos μ]
    have hle : -R ≤ R := by linarith
    rw [intervalIntegral.integral_of_le hle]
    let νR : Measure ℝ := volume.restrict (Ioc (-R) R)
    have : IsFiniteMeasure νR := ⟨by simp [νR, Real.volume_Ioc]⟩
    have hfub : Integrable (Function.uncurry fun t (p : ℝ × ℝ) ↦ Real.cos (t * (p.1 - p.2)))
        (νR.prod (μ.prod μ)) :=
      Integrable.of_bound (by fun_prop) 1
        (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [integral_integral_swap hfub, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      simp only [K, νR, intervalIntegral.integral_of_le hle])
  refine Tendsto.congr' hK_eq ?_
  have hzero : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂(μ.prod μ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hle : -R ≤ R := by linarith
    have hcont : Continuous fun q : (ℝ × ℝ) × ℝ ↦ Real.cos (q.2 * (q.1.1 - q.1.2)) := by fun_prop
    have hcos_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ Real.cos (q.2 * (q.1.1 - q.1.2)))
        ((μ.prod μ).prod (volume.restrict (Ioc (-R) R))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (-R) R)) := ⟨by simp [Real.volume_Ioc]⟩
      exact Integrable.of_bound hcont.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hint_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ∫ t in Ioc (-R) R, Real.cos (t * (p.1 - p.2))) (μ.prod μ) :=
      hcos_int.aestronglyMeasurable.integral_prod_right'
    refine (hint_meas.const_mul (2 * R)⁻¹).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [K, intervalIntegral.integral_of_le hle]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (by positivity)), ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := 1)
      (f := fun t ↦ Real.cos (t * (p.1 - p.2))) fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [one_mul, habs] at hb
    calc
      (2 * R)⁻¹ * ‖∫ t in (-R)..R, Real.cos (t * (p.1 - p.2))‖ ≤ (2 * R)⁻¹ * (2 * R) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext; simp
      rw [hset]; exact hdiag_null
    filter_upwards [hae] with p hp
    have hδ : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have hK_bound : ∀ᶠ R : ℝ in atTop, ‖K R p‖ ≤ |p.1 - p.2|⁻¹ * R⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simp only [K, integral_cos_mul_symm hδ, Real.norm_eq_abs]
      have hsimp : (2 * R)⁻¹ * (2 * Real.sin (R * (p.1 - p.2)) / (p.1 - p.2)) =
          Real.sin (R * (p.1 - p.2)) / (R * (p.1 - p.2)) := by field_simp [hR.ne', hδ]
      rw [hsimp, abs_div, abs_mul, abs_of_pos hR]
      calc
        |Real.sin (R * (p.1 - p.2))| / (R * |p.1 - p.2|) ≤ 1 / (R * |p.1 - p.2|) := by
          gcongr; exact Real.abs_sin_le_one _
        _ = |p.1 - p.2|⁻¹ * R⁻¹ := by rw [one_div, mul_inv_rev]
    refine squeeze_zero_norm' hK_bound ?_
    simpa using tendsto_inv_atTop_zero.const_mul |p.1 - p.2|⁻¹

end ScalarWiener

/-! ### PVM Wiener Cesàro local escape -/

namespace TauCeti.ProjValMeasure

section PVMWiener

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strong continuity `t ↦ P.integral (schrodingerSymbol t) ψ` for any Borel PVM `P` on `ℝ`. -/
theorem continuous_integral_schrodingerSymbol_apply (P : ProjValMeasure ℝ H) (ψ : H) :
    Continuous fun t : ℝ ↦ P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto
      (fun t : ℝ ↦ ‖P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ -
        P.integral (BoundedBorelFunction.schrodingerSymbol t₀) ψ‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have heq (t : ℝ) :
        ‖P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ -
          P.integral (BoundedBorelFunction.schrodingerSymbol t₀) ψ‖ ^ 2 =
          ∫ x : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) -
            Complex.exp (-Complex.I * (t₀ : ℂ) * (x : ℂ))‖ ^ 2 ∂(P.diag ψ) := by
      have hsub : P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ -
          P.integral (BoundedBorelFunction.schrodingerSymbol t₀) ψ =
          P.integral (BoundedBorelFunction.schrodingerSymbol t -
            BoundedBorelFunction.schrodingerSymbol t₀) ψ := by
        rw [map_sub, sub_apply]
      rw [hsub, P.norm_sq_integral_apply]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [sub_apply, BoundedBorelFunction.schrodingerSymbol_apply,
          BoundedBorelFunction.schrodingerSymbol_apply])
    simp_rw [heq]
    have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂(P.diag ψ) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ))
      (Eventually.of_forall fun t ↦ by fun_prop)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_)
      (integrable_const 4) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) -
          Complex.exp (-Complex.I * (t₀ : ℂ) * (x : ℂ))‖ ≤ 2 := by
        calc
          _ ≤ ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ +
              ‖Complex.exp (-Complex.I * (t₀ : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by
            rw [BoundedBorelFunction.norm_exp_neg_I_mul_ofReal,
              BoundedBorelFunction.norm_exp_neg_I_mul_ofReal]; norm_num
      nlinarith [norm_nonneg (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) -
        Complex.exp (-Complex.I * (t₀ : ℂ) * (x : ℂ)))]
    · have hcont : Continuous fun t : ℝ ↦
          ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) -
            Complex.exp (-Complex.I * (t₀ : ℂ) * (x : ℂ))‖ ^ 2 := by fun_prop
      simpa using hcont.tendsto t₀
  have hsqrt := hsq.sqrt; rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Wiener Cesàro local escape** for a Borel projection-valued measure `P` on `ℝ`. -/
theorem tendsto_cesaro_inner_sq_of_mem_continuousSubspace (P : ProjValMeasure ℝ H) {ψ : H}
    (hψ : ψ ∈ P.continuousSubspace) (ϕ : H) :
    Tendsto (fun R : ℝ ↦
      (2 * R)⁻¹ * ∫ t in (-R)..R,
        ‖⟪ϕ, P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ⟫_ℂ‖ ^ 2)
      atTop (𝓝 0) := by
  let ϕ_c := P.continuousSubspace.starProjection ϕ
  let ϕ_pp := P.ppProjection ϕ
  have hϕ_sum : ϕ_c + ϕ_pp = ϕ := by
    simpa [ϕ_c, ϕ_pp] using
      DFunLike.congr_fun P.starProjection_continuousSubspace_add_ppProjection ϕ
  have hU_mem (t : ℝ) :
      P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ ∈ P.continuousSubspace := by
    rw [P.continuousSubspace_eq_purePointSubspace_orthogonal] at hψ ⊢
    have hpp0 : P.ppProjection ψ = 0 := by
      rw [P.ppProjection_def]
      exact P.purePointSubspace.eq_starProjection_of_mem_orthogonal
        P.purePointSubspace.zero_mem (by simpa using hψ)
    have hcomm : P.ppProjection (P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ) = 0 := by
      have hc := DFunLike.congr_fun
        (P.commute_ppProjection_integral (BoundedBorelFunction.schrodingerSymbol t)).eq ψ
      simpa [mul_apply_eq_comp, hpp0] using hc
    have north := P.purePointSubspace.sub_starProjection_mem_orthogonal
      (P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ)
    rwa [← P.ppProjection_def, hcomm, sub_zero] at north
  have hinner_eq (t : ℝ) :
      ⟪ϕ, P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ⟫_ℂ =
        ⟪ϕ_c, P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ⟫_ℂ := by
    rw [← hϕ_sum, inner_add_left]
    have north : ⟪ϕ_pp, P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1
        (P.continuousSubspace_eq_purePointSubspace_orthogonal ▸ hU_mem t)
        ϕ_pp (P.ppProjection_apply_mem ϕ)
    rw [north, add_zero]
  simp_rw [hinner_eq]
  let v₀ := ψ + ϕ_c; let v₁ := ψ + Complex.I • ϕ_c
  let v₂ := ψ - ϕ_c; let v₃ := ψ - Complex.I • ϕ_c
  have hϕc_mem : ϕ_c ∈ P.continuousSubspace := Submodule.starProjection_apply_mem _ ϕ
  have hv₀ : v₀ ∈ P.continuousSubspace := P.continuousSubspace.add_mem hψ hϕc_mem
  have hv₁ : v₁ ∈ P.continuousSubspace :=
    P.continuousSubspace.add_mem hψ (P.continuousSubspace.smul_mem Complex.I hϕc_mem)
  have hv₂ : v₂ ∈ P.continuousSubspace := P.continuousSubspace.sub_mem hψ hϕc_mem
  have hv₃ : v₃ ∈ P.continuousSubspace :=
    P.continuousSubspace.sub_mem hψ (P.continuousSubspace.smul_mem Complex.I hϕc_mem)
  let I_v (v : H) (R : ℝ) : ℝ :=
    (2 * R)⁻¹ * ∫ t in (-R)..R, ‖⟪v, P.integral (BoundedBorelFunction.schrodingerSymbol t) v⟫_ℂ‖ ^ 2
  have hdiag_tendsto {v : H} (hv : v ∈ P.continuousSubspace) : Tendsto (I_v v) atTop (𝓝 0) := by
    have hdiag_int (t : ℝ) :
        ⟪v, P.integral (BoundedBorelFunction.schrodingerSymbol t) v⟫_ℂ =
          ∫ x : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) ∂(P.diag v) := by
      rw [← P.integral_diag_eq_inner_integral (BoundedBorelFunction.schrodingerSymbol t) v]
      simp
    dsimp only [I_v]; simp_rw [hdiag_int]
    exact tendsto_cesaro_fourier_sq_of_atomless (P.diag v) ((P.mem_continuousSubspace_iff v).1 hv)
  have hpol_le (t : ℝ) :
      ‖⟪ϕ_c, P.integral (BoundedBorelFunction.schrodingerSymbol t) ψ⟫_ℂ‖ ^ 2 ≤
        (1 / 4 : ℝ) *
          (‖⟪v₀, P.integral (BoundedBorelFunction.schrodingerSymbol t) v₀⟫_ℂ‖ ^ 2 +
            ‖⟪v₁, P.integral (BoundedBorelFunction.schrodingerSymbol t) v₁⟫_ℂ‖ ^ 2 +
            ‖⟪v₂, P.integral (BoundedBorelFunction.schrodingerSymbol t) v₂⟫_ℂ‖ ^ 2 +
            ‖⟪v₃, P.integral (BoundedBorelFunction.schrodingerSymbol t) v₃⟫_ℂ‖ ^ 2) := by
    let U := P.integral (BoundedBorelFunction.schrodingerSymbol t)
    have hpol := LinearMap.inner_polarization (U : H →ₗ[ℂ] H) ϕ_c ψ
    simp only [ContinuousLinearMap.coe_coe] at hpol
    have htri : ‖⟪ϕ_c, U ψ⟫_ℂ‖ ≤ (1 / 4 : ℝ) *
        (‖⟪v₀, U v₀⟫_ℂ‖ + ‖⟪v₁, U v₁⟫_ℂ‖ + ‖⟪v₂, U v₂⟫_ℂ‖ + ‖⟪v₃, U v₃⟫_ℂ‖) := by
      rw [← hpol, norm_mul, (by norm_num : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ))]
      gcongr
      calc
        ‖⟪v₀, U v₀⟫_ℂ + Complex.I * ⟪v₁, U v₁⟫_ℂ - ⟪v₂, U v₂⟫_ℂ - Complex.I * ⟪v₃, U v₃⟫_ℂ‖
          ≤ ‖⟪v₀, U v₀⟫_ℂ + Complex.I * ⟪v₁, U v₁⟫_ℂ - ⟪v₂, U v₂⟫_ℂ‖ +
            ‖Complex.I * ⟪v₃, U v₃⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ ‖⟪v₀, U v₀⟫_ℂ + Complex.I * ⟪v₁, U v₁⟫_ℂ‖ + ‖⟪v₂, U v₂⟫_ℂ‖ +
            ‖Complex.I * ⟪v₃, U v₃⟫_ℂ‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖⟪v₀, U v₀⟫_ℂ‖ + ‖Complex.I * ⟪v₁, U v₁⟫_ℂ‖ + ‖⟪v₂, U v₂⟫_ℂ‖ +
            ‖Complex.I * ⟪v₃, U v₃⟫_ℂ‖ := by gcongr; exact norm_add_le _ _
        _ = ‖⟪v₀, U v₀⟫_ℂ‖ + ‖⟪v₁, U v₁⟫_ℂ‖ + ‖⟪v₂, U v₂⟫_ℂ‖ + ‖⟪v₃, U v₃⟫_ℂ‖ := by simp
    nlinarith [norm_nonneg ⟪ϕ_c, U ψ⟫_ℂ,
      sq_nonneg (‖⟪v₀, U v₀⟫_ℂ‖ - ‖⟪v₁, U v₁⟫_ℂ‖), sq_nonneg (‖⟪v₀, U v₀⟫_ℂ‖ - ‖⟪v₂, U v₂⟫_ℂ‖),
      sq_nonneg (‖⟪v₀, U v₀⟫_ℂ‖ - ‖⟪v₃, U v₃⟫_ℂ‖), sq_nonneg (‖⟪v₁, U v₁⟫_ℂ‖ - ‖⟪v₂, U v₂⟫_ℂ‖),
      sq_nonneg (‖⟪v₁, U v₁⟫_ℂ‖ - ‖⟪v₃, U v₃⟫_ℂ‖), sq_nonneg (‖⟪v₂, U v₂⟫_ℂ‖ - ‖⟪v₃, U v₃⟫_ℂ‖)]
  have hint_cont (u v : H) :
      Continuous fun t : ℝ ↦
        ‖⟪u, P.integral (BoundedBorelFunction.schrodingerSymbol t) v⟫_ℂ‖ ^ 2 :=
    ((continuous_const.inner (P.continuous_integral_schrodingerSymbol_apply v)).norm).pow 2
  have hsum_tendsto :
      Tendsto (fun R : ℝ ↦ (1 / 4 : ℝ) * (I_v v₀ R + I_v v₁ R + I_v v₂ R + I_v v₃ R))
        atTop (𝓝 0) := by
    have h4 := (((hdiag_tendsto hv₀).add (hdiag_tendsto hv₁)).add
      (hdiag_tendsto hv₂)).add (hdiag_tendsto hv₃)
    have h4' : Tendsto (fun R : ℝ ↦ (1 / 4 : ℝ) * (I_v v₀ R + I_v v₁ R + I_v v₂ R + I_v v₃ R))
        atTop (𝓝 ((1 / 4 : ℝ) * (0 + 0 + 0 + 0))) := h4.const_mul (1 / 4 : ℝ)
    simpa using h4'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (inv_nonneg.2 (by positivity))
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hle : -R ≤ R := by linarith
    have hi (u v : H) : IntervalIntegrable
        (fun t : ℝ ↦ ‖⟪u, P.integral (BoundedBorelFunction.schrodingerSymbol t) v⟫_ℂ‖ ^ 2)
        volume (-R) R := (hint_cont u v).intervalIntegrable (-R) R
    have hint_mono := intervalIntegral.integral_mono_on hle (hi ϕ_c ψ)
      ((((hi v₀ v₀).add (hi v₁ v₁)).add (hi v₂ v₂)).add (hi v₃ v₃) |>.const_mul (1 / 4 : ℝ))
      fun t _ ↦ hpol_le t
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hi v₀ v₀).add (hi v₁ v₁)).add (hi v₂ v₂)) (hi v₃ v₃),
      intervalIntegral.integral_add ((hi v₀ v₀).add (hi v₁ v₁)) (hi v₂ v₂),
      intervalIntegral.integral_add (hi v₀ v₀) (hi v₁ v₁)] at hint_mono
    have hmul := mul_le_mul_of_nonneg_left hint_mono
      (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * R))
    refine hmul.trans_eq ?_
    dsimp only [I_v]; ring

end PVMWiener

end TauCeti.ProjValMeasure

/-! ### Spatial tail bounds and RAGE dynamical tightness -/

section HilbertBasisTail

private lemma tendsto_tsum_tail_fixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℤ ℂ H) (w : H) :
    Tendsto (fun R : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, w⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
  have heq (R : ℝ) : (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, w⟫_ℂ‖ ^ 2) =
      ∑' n : ℤ, {n : ℤ | R < |(n : ℝ)|}.indicator (fun k ↦ ‖⟪b k, w⟫_ℂ‖ ^ 2) n :=
    tsum_subtype {n : ℤ | R < |(n : ℝ)|} fun k ↦ ‖⟪b k, w⟫_ℂ‖ ^ 2
  simp_rw [heq]
  have hzero : (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_tsum_of_dominated_convergence (b.summable_norm_inner_sq w)
    (fun n ↦ tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun R n ↦ ?_)
  · filter_upwards [eventually_ge_atTop |(n : ℝ)|] with R hR
    have hn : n ∉ {k : ℤ | R < |(k : ℝ)|} := not_lt.2 hR
    simp [hn]
  · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) n

private lemma tsum_tail_le_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℤ ℂ H) (R : ℝ) (w : H) :
    (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, w⟫_ℂ‖ ^ 2) ≤ ‖w‖ ^ 2 := by
  rw [← b.tsum_norm_inner_sq w]
  exact Summable.tsum_subtype_le (fun i : ℤ ↦ ‖⟪b i, w⟫_ℂ‖ ^ 2) {n : ℤ | R < |(n : ℝ)|}
    (fun _ ↦ sq_nonneg _) (b.summable_norm_inner_sq w)

private lemma tsum_tail_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℤ ℂ H) (R : ℝ) (u v : H) :
    (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, u + v⟫_ℂ‖ ^ 2) ≤
      2 * (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, u⟫_ℂ‖ ^ 2) +
        2 * (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, v⟫_ℂ‖ ^ 2) := by
  have hu : Summable fun n : {n : ℤ // R < |(n : ℝ)|} ↦ ‖⟪b n.val, u⟫_ℂ‖ ^ 2 :=
    (b.summable_norm_inner_sq u).subtype _
  have hv : Summable fun n : {n : ℤ // R < |(n : ℝ)|} ↦ ‖⟪b n.val, v⟫_ℂ‖ ^ 2 :=
    (b.summable_norm_inner_sq v).subtype _
  have huv : Summable fun n : {n : ℤ // R < |(n : ℝ)|} ↦ ‖⟪b n.val, u + v⟫_ℂ‖ ^ 2 :=
    (b.summable_norm_inner_sq (u + v)).subtype _
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hu.mul_left 2).tsum_add (hv.mul_left 2)]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) huv ((hu.mul_left 2).add (hv.mul_left 2))
  rw [inner_add_right]
  have htri : ‖⟪b n.val, u⟫_ℂ + ⟪b n.val, v⟫_ℂ‖ ≤ ‖⟪b n.val, u⟫_ℂ‖ + ‖⟪b n.val, v⟫_ℂ‖ :=
      norm_add_le _ _
  nlinarith [norm_nonneg (⟪b n.val, u⟫_ℂ +
      ⟪b n.val, v⟫_ℂ), sq_nonneg (‖⟪b n.val, u⟫_ℂ‖ - ‖⟪b n.val, v⟫_ℂ‖)]

end HilbertBasisTail

namespace ContinuousLinearMap

section RAGE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unitary Schrödinger evolution group `U_T(t) = exp(-i t T) = ∫ exp(-i t λ) dE_T(λ)` of a
bounded self-adjoint operator `T` on a complex Hilbert space `H`. -/
def schrodingerGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) : H →L[ℂ] H :=
  (T.realSpectralPVM hT).integral (TauCeti.BoundedBorelFunction.schrodingerSymbol t)

/-- Definitional equality for `T.schrodingerGroup hT t`. -/
theorem schrodingerGroup_def (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    T.schrodingerGroup hT t =
      (T.realSpectralPVM hT).integral (TauCeti.BoundedBorelFunction.schrodingerSymbol t) := (rfl)

/-- Zero-time identity `T.schrodingerGroup hT 0 = id`. -/
@[simp] theorem schrodingerGroup_zero (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    T.schrodingerGroup hT 0 = ContinuousLinearMap.id ℂ H := by
  rw [schrodingerGroup_def, TauCeti.BoundedBorelFunction.schrodingerSymbol_zero, map_one,
    ContinuousLinearMap.one_def]

/-- One-parameter group law `U_T(s + t) = U_T(s) * U_T(t)`. -/
theorem schrodingerGroup_add (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (s t : ℝ) :
    T.schrodingerGroup hT (s + t) = T.schrodingerGroup hT s * T.schrodingerGroup hT t := by
  rw [schrodingerGroup_def, schrodingerGroup_def, schrodingerGroup_def,
    TauCeti.BoundedBorelFunction.schrodingerSymbol_add, map_mul]

/-- Star involution `star (U_T(t)) = U_T(-t)`. -/
@[simp] theorem star_schrodingerGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    star (T.schrodingerGroup hT t) = T.schrodingerGroup hT (-t) := by
  rw [schrodingerGroup_def, schrodingerGroup_def, ← map_star,
    TauCeti.BoundedBorelFunction.star_schrodingerSymbol]

/-- Adjoint identity `U_T(t).adjoint = U_T(-t)`. -/
@[simp] theorem adjoint_schrodingerGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    (T.schrodingerGroup hT t).adjoint = T.schrodingerGroup hT (-t) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_schrodingerGroup]

/-- Right inverse law `U_T(t) * U_T(-t) = id`. -/
theorem schrodingerGroup_mul_neg (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    T.schrodingerGroup hT t * T.schrodingerGroup hT (-t) = ContinuousLinearMap.id ℂ H := by
  rw [← T.schrodingerGroup_add hT t (-t), add_neg_cancel, schrodingerGroup_zero]

/-- Left inverse law `U_T(-t) * U_T(t) = id`. -/
theorem schrodingerGroup_neg_mul (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    T.schrodingerGroup hT (-t) * T.schrodingerGroup hT t = ContinuousLinearMap.id ℂ H := by
  rw [← T.schrodingerGroup_add hT (-t) t, neg_add_cancel, schrodingerGroup_zero]

/-- Each operator `T.schrodingerGroup hT t` is unitary on `H`. -/
theorem schrodingerGroup_mem_unitary (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ) :
    T.schrodingerGroup hT t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, star_schrodingerGroup, schrodingerGroup_neg_mul, schrodingerGroup_mul_neg,
    ContinuousLinearMap.one_def]
  exact ⟨rfl, rfl⟩

/-- Preservation of inner products under `T.schrodingerGroup hT t`. -/
theorem inner_schrodingerGroup_self_left (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ)
    (u v : H) : ⟪T.schrodingerGroup hT t u, T.schrodingerGroup hT t v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_schrodingerGroup, ← mul_apply_eq_comp,
    schrodingerGroup_neg_mul, ContinuousLinearMap.id_apply]

/-- Unitarity norm preservation `‖T.schrodingerGroup hT t ψ‖ = ‖ψ‖`. -/
@[simp] theorem norm_schrodingerGroup_apply (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (t : ℝ)
    (ψ : H) : ‖T.schrodingerGroup hT t ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    T.inner_schrodingerGroup_self_left hT t ψ ψ]

/-- On `ker (T - μ • id)`, `T.schrodingerGroup hT t` acts as `exp(-i t μ) • ·`. -/
theorem schrodingerGroup_apply_of_mem_ker (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {μ : ℝ} {ψ : H}
    (hψ : ψ ∈ (T - (μ : ℂ) • ContinuousLinearMap.id ℂ H).ker) (t : ℝ) :
    T.schrodingerGroup hT t ψ = Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) • ψ := by
  have hrange : ψ ∈ ((T.realSpectralPVM hT).proj {μ} (measurableSet_singleton μ)).range := by
    rwa [← T.ker_sub_smul_eq_range_realSpectralPVM_singleton hT μ]
  have hproj : (T.realSpectralPVM hT).proj {μ} (measurableSet_singleton μ) ψ = ψ :=
    ((T.realSpectralPVM hT).mem_range_proj_iff (measurableSet_singleton μ) ψ).1 hrange
  have hop := congrArg (T.realSpectralPVM hT).integral
    (TauCeti.BoundedBorelFunction.schrodingerSymbol_mul_indicator_singleton t μ)
  rw [map_mul, map_smul, (T.realSpectralPVM hT).integral_indicator (measurableSet_singleton μ),
    ← schrodingerGroup_def] at hop
  simpa only [mul_apply_eq_comp, smul_apply, hproj] using DFunLike.congr_fun hop ψ

/-- Strong continuity of `t ↦ T.schrodingerGroup hT t ψ` for every `ψ : H`. -/
theorem continuous_schrodingerGroup_apply (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (ψ : H) :
    Continuous fun t : ℝ ↦ T.schrodingerGroup hT t ψ :=
  (T.realSpectralPVM hT).continuous_integral_schrodingerSymbol_apply ψ

/-- **Wiener Cesàro local escape**: for every vector `ψ` in the continuous spectral subspace of
`T.realSpectralPVM hT` and every `ϕ : H`, the symmetric Cesàro time average of
`‖⟪ϕ, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2` vanishes as `R → +∞`. -/
theorem tendsto_cesaro_inner_schrodingerGroup_sq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {ψ : H}
    (hψ : ψ ∈ (T.realSpectralPVM hT).continuousSubspace) (ϕ : H) :
    Tendsto (fun R : ℝ ↦ (2 * R)⁻¹ * ∫ t in (-R)..R, ‖⟪ϕ, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2)
      atTop (𝓝 0) :=
  (T.realSpectralPVM hT).tendsto_cesaro_inner_sq_of_mem_continuousSubspace hψ ϕ

/-- Summability of `n ↦ ‖⟪b n, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2` on `ℤ`. -/
theorem summable_norm_inner_schrodingerGroup_sq (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℤ ℂ H) (t : ℝ) (ψ : H) :
    Summable fun n : ℤ ↦ ‖⟪b n, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2 :=
  b.summable_norm_inner_sq (T.schrodingerGroup hT t ψ)

/-- Summability of the spatial tail series on `{n : ℤ // R < |(n : ℝ)|}` (guarding `tsum`). -/
theorem summable_tail_schrodingerGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℤ ℂ H) (R t : ℝ) (ψ : H) :
    Summable fun n : {n : ℤ // R < |(n : ℝ)|} ↦ ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2 :=
  (T.summable_norm_inner_schrodingerGroup_sq hT b t ψ).subtype _

/-- Uniform boundedness above in `t ∈ ℝ` of the spatial tail mass (guarding `sSup`). -/
theorem bddAbove_image_tail_schrodingerGroup (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℤ ℂ H) (R : ℝ) (ψ : H) :
    BddAbove ((fun t : ℝ ↦
      ∑' n : {n : ℤ // R < |(n : ℝ)|},
        ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) '' Set.univ) := by
  refine ⟨‖ψ‖ ^ 2, ?_⟩; rintro _ ⟨t, -, rfl⟩
  exact (tsum_tail_le_norm_sq b R _).trans_eq (by rw [T.norm_schrodingerGroup_apply hT t ψ])

private lemma mem_image_univ_tail (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (b : HilbertBasis ℤ ℂ H)
    (R t : ℝ) (ψ : H) :
    (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) ≤
      sSup ((fun s : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
        ‖⟪b n.val, T.schrodingerGroup hT s ψ⟫_ℂ‖ ^ 2) '' Set.univ) :=
  le_csSup (T.bddAbove_image_tail_schrodingerGroup hT b R ψ) ⟨t, mem_univ t, rfl⟩

private def rageTightSubspace (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℤ ℂ H) : Submodule ℂ H where
  carrier := {ψ : H | Tendsto
    (fun R : ℝ ↦ sSup ((fun t : ℝ ↦
      ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) '' Set.univ))
    atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    have hlim : Tendsto (fun R : ℝ ↦
        2 * sSup ((fun s : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
          ‖⟪b n.val, T.schrodingerGroup hT s u⟫_ℂ‖ ^ 2) '' Set.univ) +
        2 * sSup ((fun s : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
          ‖⟪b n.val, T.schrodingerGroup hT s v⟫_ℂ‖ ^ 2) '' Set.univ)) atTop (𝓝 0) := by
      have h := (hu.const_mul 2).add (hv.const_mul 2)
      rwa [mul_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun R ↦ (tsum_nonneg fun _ ↦ sq_nonneg _).trans
        (mem_image_univ_tail T hT b R 0 (u + v)))
      (Eventually.of_forall fun R ↦ csSup_le (univ_nonempty.image _) ?_)
    rintro _ ⟨t, -, rfl⟩
    change (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t (u + v)⟫_ℂ‖ ^ 2) ≤ _
    rw [map_add]
    exact (tsum_tail_add_le b R _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mem_image_univ_tail T hT b R t u) zero_le_two)
        (mul_le_mul_of_nonneg_left (mem_image_univ_tail T hT b R t v) zero_le_two))
  smul_mem' c {u} hu := by
    have hlim : Tendsto (fun R : ℝ ↦
        ‖c‖ ^ 2 * sSup ((fun s : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
          ‖⟪b n.val, T.schrodingerGroup hT s u⟫_ℂ‖ ^ 2) '' Set.univ)) atTop (𝓝 0) := by
      have h := hu.const_mul (‖c‖ ^ 2)
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun R ↦ (tsum_nonneg fun _ ↦ sq_nonneg _).trans
        (mem_image_univ_tail T hT b R 0 (c • u)))
      (Eventually.of_forall fun R ↦ csSup_le (univ_nonempty.image _) ?_)
    rintro _ ⟨t, -, rfl⟩
    change (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t (c • u)⟫_ℂ‖ ^ 2) ≤ _
    simp_rw [map_smul, inner_smul_right, norm_mul, mul_pow, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (mem_image_univ_tail T hT b R t u) (sq_nonneg ‖c‖)

private lemma isClosed_rageTightSubspace (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℤ ℂ H) : IsClosed (rageTightSubspace T hT b : Set H) := by
  rw [← closure_subset_iff_isClosed]; intro w hw
  change Tendsto _ atTop (𝓝 0); rw [Metric.tendsto_nhds]; intro ε hε
  have hrad : 0 < Real.sqrt (ε / 4) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨v, hv_mem, hdist⟩ := Metric.mem_closure_iff.1 hw (Real.sqrt (ε / 4)) hrad
  rw [dist_eq_norm] at hdist
  have hnorm_sq : ‖w - v‖ ^ 2 < ε / 4 :=
    ((sq_lt_sq₀ (norm_nonneg _) hrad.le).2 hdist).trans_eq (Real.sq_sqrt (by positivity))
  filter_upwards [(Metric.tendsto_nhds.1 hv_mem) (ε / 4) (by positivity)] with R hR
  rw [Real.dist_eq, sub_zero] at hR ⊢
  have hnonneg (x : H) : 0 ≤ sSup ((fun t : ℝ ↦
      ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t x⟫_ℂ‖ ^ 2) '' Set.univ) :=
    (tsum_nonneg fun _ ↦ sq_nonneg _).trans (mem_image_univ_tail T hT b R 0 x)
  rw [abs_of_nonneg (hnonneg v)] at hR; rw [abs_of_nonneg (hnonneg w)]
  have hle : sSup ((fun t : ℝ ↦
      ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t w⟫_ℂ‖ ^ 2) '' Set.univ) ≤
      2 * sSup ((fun t : ℝ ↦
        ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t v⟫_ℂ‖ ^ 2) ''
            Set.univ) +
      2 * ‖w - v‖ ^ 2 := by
    refine csSup_le (univ_nonempty.image _) ?_; rintro _ ⟨t, -, rfl⟩
    change (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t w⟫_ℂ‖ ^ 2) ≤ _
    have hw_eq : T.schrodingerGroup hT t w =
        T.schrodingerGroup hT t v + T.schrodingerGroup hT t (w - v) := by
      rw [← map_add, add_sub_cancel]
    rw [hw_eq]
    have hbwv : (∑' n : {n : ℤ // R < |(n : ℝ)|},
        ‖⟪b n.val, T.schrodingerGroup hT t (w - v)⟫_ℂ‖ ^ 2) ≤ ‖w - v‖ ^ 2 :=
      (tsum_tail_le_norm_sq b R _).trans_eq (by rw [T.norm_schrodingerGroup_apply hT t (w - v)])
    exact (tsum_tail_add_le b R _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mem_image_univ_tail T hT b R t v) zero_le_two)
        (mul_le_mul_of_nonneg_left hbwv zero_le_two))
  linarith

private lemma purePointSubspace_le_rageTightSubspace (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (b : HilbertBasis ℤ ℂ H) :
    (T.realSpectralPVM hT).purePointSubspace ≤ rageTightSubspace T hT b := by
  rw [T.purePointSubspace_realSpectralPVM hT]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun μ w hw ↦ ?_)
    (isClosed_rageTightSubspace T hT b)
  change Tendsto _ atTop (𝓝 0)
  have hconst (R : ℝ) :
      sSup ((fun t : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
        ‖⟪b n.val, T.schrodingerGroup hT t w⟫_ℂ‖ ^ 2) '' Set.univ) =
      ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, w⟫_ℂ‖ ^ 2 := by
    have ht (t : ℝ) :
        (∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t w⟫_ℂ‖ ^ 2) =
          ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, w⟫_ℂ‖ ^ 2 :=
      tsum_congr fun n ↦ by
        rw [T.schrodingerGroup_apply_of_mem_ker hT hw t, inner_smul_right, norm_mul,
          TauCeti.BoundedBorelFunction.norm_exp_neg_I_mul_ofReal, one_mul]
    have himg : ((fun t : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
        ‖⟪b n.val, T.schrodingerGroup hT t w⟫_ℂ‖ ^ 2) '' Set.univ) =
        {∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, w⟫_ℂ‖ ^ 2} := by
      ext y; simp [ht]
    rw [himg, csSup_singleton]
  simp_rw [hconst]; exact tendsto_tsum_tail_fixed b w

/-- **RAGE dynamical tightness equivalence**: for any orthonormal Hilbert basis
`b : HilbertBasis ℤ ℂ H` and arbitrary `ψ : H`, uniform-in-time spatial tightness holds if and only
if `ψ ∈ (T.realSpectralPVM hT).purePointSubspace`. -/
theorem tendsto_sSup_tsum_tail_schrodingerGroup_iff_mem_purePointSubspace (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (b : HilbertBasis ℤ ℂ H) (ψ : H) :
    Tendsto (fun R : ℝ ↦ sSup ((fun t : ℝ ↦
      ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) '' Set.univ))
      atTop (𝓝 0) ↔ ψ ∈ (T.realSpectralPVM hT).purePointSubspace := by
  refine ⟨fun htight ↦ ?_, fun hpp ↦ purePointSubspace_le_rageTightSubspace T hT b hpp⟩
  let P := T.realSpectralPVM hT
  let ψ_c := P.continuousSubspace.starProjection ψ
  let ψ_pp := P.ppProjection ψ
  have hsum : ψ_c + ψ_pp = ψ := by
    simpa [ψ_c, ψ_pp] using
      DFunLike.congr_fun P.starProjection_continuousSubspace_add_ppProjection ψ
  have hψc_tight : ψ_c ∈ rageTightSubspace T hT b := by
    rw [eq_sub_of_add_eq hsum]
    exact (rageTightSubspace T hT b).sub_mem htight
      (purePointSubspace_le_rageTightSubspace T hT b (P.ppProjection_apply_mem ψ))
  have hnorm_le_sSup : ∀ R : ℝ, 0 ≤ R →
      ‖ψ_c‖ ^ 2 ≤ sSup ((fun t : ℝ ↦
        ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2) ''
        Set.univ) := by
    intro R hR
    let N : ℤ := ⌈R⌉₊; let F : Finset ℤ := Finset.Icc (-N) N
    let C_R := sSup ((fun s : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
      ‖⟪b n.val, T.schrodingerGroup hT s ψ_c⟫_ℂ‖ ^ 2) '' Set.univ)
    have hparseval (t : ℝ) :
        ‖ψ_c‖ ^ 2 ≤ (∑ n ∈ F, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2) + C_R := by
      let f : ℤ → ℝ := fun n ↦ ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2
      let s_tail : Set ℤ := {n : ℤ | R < |(n : ℝ)|}
      have hf_sum : Summable f := T.summable_norm_inner_schrodingerGroup_sq hT b t ψ_c
      have hsplit : (∑' n : ↥s_tail, f n.val) + (∑' n : ↥s_tailᶜ, f n.val) = ∑' n : ℤ, f n :=
        Summable.tsum_add_tsum_compl (f := f) (s := s_tail) (hf_sum.subtype _) (hf_sum.subtype _)
      have hcompl_le : (∑' n : ↥s_tailᶜ, f n.val) ≤ ∑ n ∈ F, f n := by
        rw [tsum_subtype]
        calc
          (∑' n : ℤ, s_tailᶜ.indicator f n) ≤ ∑' n : ℤ, (F : Set ℤ).indicator f n := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) (hf_sum.indicator _) (hf_sum.indicator _)
            refine indicator_le_indicator_of_subset (fun k hk ↦ ?_) (fun _ ↦ sq_nonneg _) n
            simp only [s_tail, mem_compl_iff, mem_ofPred_eq, not_lt] at hk
            have hk' : |(k : ℝ)| ≤ (N : ℝ) := hk.trans (Nat.le_ceil R)
            have habs : |k| ≤ N := by exact_mod_cast hk'
            exact Finset.mem_coe.2 (Finset.mem_Icc.2 (abs_le.1 habs))
          _ = ∑ n ∈ F, f n := by
            rw [tsum_eq_sum fun k hk ↦ indicator_of_notMem hk f]
            exact Finset.sum_congr rfl fun k hk ↦ indicator_of_mem (Finset.mem_coe.2 hk) f
      have htail_le : (∑' n : ↥s_tail, f n.val) ≤ C_R := mem_image_univ_tail T hT b R t ψ_c
      calc
        ‖ψ_c‖ ^ 2 = ‖T.schrodingerGroup hT t ψ_c‖ ^ 2 :=
          (T.norm_schrodingerGroup_apply hT t ψ_c).symm ▸ rfl
        _ = ∑' n : ℤ, f n := (b.tsum_norm_inner_sq _).symm
        _ = (∑' n : ↥s_tail, f n.val) + ∑' n : ↥s_tailᶜ, f n.val := hsplit.symm
        _ ≤ C_R + ∑ n ∈ F, f n := add_le_add htail_le hcompl_le
        _ = (∑ n ∈ F, f n) + C_R := add_comm _ _
    have hcesaro_F : Tendsto
        (fun M : ℝ ↦ ∑ n ∈ F,
          ((2 * M)⁻¹ * ∫ t in (-M)..M, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2))
        atTop (𝓝 0) :=
      finset_sum_prop (fun g ↦ Tendsto g atTop (𝓝 0)) tendsto_const_nhds
        (fun h₁ h₂ ↦ by simpa using h₁.add h₂) F fun n _ ↦
        T.tendsto_cesaro_inner_schrodingerGroup_sq hT (Submodule.starProjection_apply_mem _ ψ) (b n)
    have hcesaro_rhs : Tendsto
        (fun M : ℝ ↦ (∑ n ∈ F,
          ((2 * M)⁻¹ * ∫ t in (-M)..M, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2)) + C_R)
        atTop (𝓝 C_R) := by simpa using hcesaro_F.add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hcesaro_rhs ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have hleM : -M ≤ M := by linarith
    have hsum_cont : Continuous
        (fun t : ℝ ↦ ∑ n ∈ F, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2) :=
      finset_sum_prop Continuous continuous_const (fun h₁ h₂ ↦ h₁.add h₂) F fun n _ ↦
        ((continuous_const.inner (T.continuous_schrodingerGroup_apply hT ψ_c)).norm).pow 2
    have hsum_int : IntervalIntegrable
        (fun t : ℝ ↦ ∑ n ∈ F, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2) volume (-M) M :=
      hsum_cont.intervalIntegrable (-M) M
    have hint_le := intervalIntegral.integral_mono_on hleM intervalIntegrable_const
      (hsum_int.add intervalIntegrable_const) fun t _ ↦ hparseval t
    have hsum_eq : (∫ t in (-M)..M, ∑ n ∈ F, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2) =
        ∑ n ∈ F, ∫ t in (-M)..M, ‖⟪b n, T.schrodingerGroup hT t ψ_c⟫_ℂ‖ ^ 2 :=
      intervalIntegral_finset_sum F fun n _ ↦
        (((continuous_const.inner (T.continuous_schrodingerGroup_apply hT ψ_c)).norm).pow
          2).intervalIntegrable (-M) M
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hsum_int
      intervalIntegrable_const, intervalIntegral.integral_const, hsum_eq,
      sub_neg_eq_add, ← two_mul, smul_eq_mul, smul_eq_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * M))
    rw [inv_mul_cancel_left₀ (by positivity) (‖ψ_c‖ ^ 2), mul_add, Finset.mul_sum,
      inv_mul_cancel_left₀ (by positivity) C_R] at hmul
    exact hmul
  have hsq0 : ‖ψ_c‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hψc_tight
      ((eventually_ge_atTop (0 : ℝ)).mono hnorm_le_sSup)
  have hψc0 : ψ_c = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
  rw [← hsum, hψc0, zero_add]; exact P.ppProjection_apply_mem ψ

/-- Global pure-point RAGE corollary: if `(T.realSpectralPVM hT).purePointSubspace = ⊤`, then every
state `ψ : H` is uniformly tight in space along `T.schrodingerGroup hT`. -/
theorem tendsto_sSup_tsum_tail_schrodingerGroup_of_purePointSubspace_eq_top (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hpp : (T.realSpectralPVM hT).purePointSubspace = ⊤)
    (b : HilbertBasis ℤ ℂ H) (ψ : H) :
    Tendsto (fun R : ℝ ↦ sSup ((fun t : ℝ ↦
      ∑' n : {n : ℤ // R < |(n : ℝ)|}, ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) '' Set.univ))
      atTop (𝓝 0) :=
  (T.tendsto_sSup_tsum_tail_schrodingerGroup_iff_mem_purePointSubspace hT b ψ).2
    (hpp.symm ▸ Submodule.mem_top)

end RAGE

/-! ### Non-vacuity witnesses for RAGE dynamical tightness -/

section RAGEWitnesses

/-- Positive RAGE witness: on the nontrivial Hilbert space `ℓ²(ℤ, ℂ)` with its canonical
`HilbertBasis`, the bounded self-adjoint zero operator has pure-point spectrum and every nonzero
basis state satisfies uniform-in-time RAGE tightness. -/
theorem exists_nontrivial_rage_tight :
    Nontrivial ℓ²(ℤ, ℂ) ∧ ∃ (T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) (hT : IsSelfAdjoint T)
      (b : HilbertBasis ℤ ℂ ℓ²(ℤ, ℂ)) (ψ : ℓ²(ℤ, ℂ)), ψ ≠ 0 ∧
        Tendsto (fun R : ℝ ↦ sSup ((fun t : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
          ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) '' Set.univ)) atTop (𝓝 0) := by
  let b : HilbertBasis ℤ ℂ ℓ²(ℤ, ℂ) := default
  have hb0 : b 0 ≠ 0 := b.orthonormal.ne_zero 0
  have h0_sa : IsSelfAdjoint (0 : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) := IsSelfAdjoint.zero _
  refine ⟨⟨⟨b 0, 0, hb0⟩⟩, 0, h0_sa, b, b 0, hb0, ?_⟩
  refine (tendsto_sSup_tsum_tail_schrodingerGroup_iff_mem_purePointSubspace 0 h0_sa b (b 0)).2 ?_
  rw [purePointSubspace_realSpectralPVM]
  exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (0 : ℝ) (by simp))

private def shiftL2 (d : ℤ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ f (n + d), by
          change Memℓp (fun n ↦ f (n + d)) 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          exact (Equiv.addRight d).summable_iff.2
            ((lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal))⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact le_of_eq (by congr 1; exact (Equiv.addRight d).tsum_eq fun n ↦ ‖f n‖ ^ (2 : ℝ))

private lemma shiftL2_apply (d : ℤ) (f : ℓ²(ℤ, ℂ)) (n : ℤ) : shiftL2 d f n = f (n + d) := rfl

private lemma inner_shiftL2_one_eq (f : ℓ²(ℤ, ℂ)) :
    ⟪f, shiftL2 1 f⟫_ℂ = ⟪shiftL2 (-1) f, f⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine (tsum_congr fun n ↦ ?_).trans
    ((Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ ↦ ⟪f (m + -1), f m⟫_ℂ)
  change ⟪f n, f (n + 1)⟫_ℂ = ⟪f (n + 1 + -1), f (n + 1)⟫_ℂ
  have h : n + 1 + -1 = n := by omega
  rw [h]

private lemma discrete_laplacian_ker_bot (lam : ℝ) (f : ℓ²(ℤ, ℂ))
    (hrec : ∀ n : ℤ, f (n + 1) + f (n - 1) = (lam : ℂ) * f n) : f = 0 := by
  by_contra hf_ne
  have hex : ∃ m : ℤ, f m ≠ 0 := by
    by_contra hall; push Not at hall; exact hf_ne (lp.ext (funext hall))
  obtain ⟨m, hm⟩ := hex
  have hf_sum : Summable fun n : ℤ ↦ ‖f n‖ ^ 2 := by
    have hs := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    exact hs.congr fun n ↦ by simp
  have hnorm_step (m₀ : ℤ) : ‖f (m₀ + 1)‖ ^ 2 = ‖f m₀‖ ^ 2 := by
    let v₀ : ℤ → ℂ := fun n ↦ conj (f (2 * m₀ + 1 - n))
    have hv₀_rec (n : ℤ) : v₀ (n + 1) + v₀ (n - 1) = (lam : ℂ) * v₀ n := by
      have h := congrArg (starRingEnd ℂ) (hrec (2 * m₀ + 1 - n))
      have idx1 : 2 * m₀ + 1 - n + 1 = 2 * m₀ + 1 - (n - 1) := by omega
      have idx2 : 2 * m₀ + 1 - n - 1 = 2 * m₀ + 1 - (n + 1) := by omega
      rw [idx1, idx2, map_add, map_mul, Complex.conj_ofReal] at h
      dsimp only [v₀]; linear_combination h
    let W : ℤ → ℂ := fun n ↦ f (n + 1) * v₀ n - f n * v₀ (n + 1)
    have hW_step (n : ℤ) : W n = W (n - 1) := by
      have hf_n := hrec n; have hv_n := hv₀_rec n
      have h1 : n - 1 + 1 = n := by omega
      dsimp only [W]; rw [h1]
      linear_combination v₀ n * hf_n - f n * hv_n
    have hW_const (k : ℕ) : W (m₀ + (k : ℤ)) = W m₀ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hidx : m₀ + ((k + 1 : ℕ) : ℤ) - 1 = m₀ + (k : ℤ) := by omega
        exact (hW_step (m₀ + ((k + 1 : ℕ) : ℤ))).trans (hidx ▸ ih)
    have hf_add (a : ℤ) : Summable fun k : ℕ ↦ ‖f (a + (k : ℤ))‖ ^ 2 :=
      hf_sum.comp_injective fun i j (hij : a + (i : ℤ) = a + (j : ℤ)) ↦
        Nat.cast_injective (by omega : (i : ℤ) = (j : ℤ))
    have hf_sub_idx (a : ℤ) : Summable fun k : ℕ ↦ ‖f (a - (k : ℤ))‖ ^ 2 :=
      hf_sum.comp_injective fun i j (hij : a - (i : ℤ) = a - (j : ℤ)) ↦
        Nat.cast_injective (by omega : (i : ℤ) = (j : ℤ))
    have hv₀_sum : Summable fun k : ℕ ↦ ‖v₀ (m₀ + (k : ℤ))‖ ^ 2 :=
      (hf_sub_idx (m₀ + 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply, v₀]; rw [Complex.norm_conj]
        have h : m₀ + 1 - (k : ℤ) = 2 * m₀ + 1 - (m₀ + (k : ℤ)) := by omega
        rw [h]
    have hf_sub : Summable fun k : ℕ ↦ ‖f (m₀ + (k : ℤ))‖ ^ 2 := hf_add m₀
    have hf1_sub : Summable fun k : ℕ ↦ ‖f (m₀ + (k : ℤ) + 1)‖ ^ 2 :=
      (hf_add (m₀ + 1)).congr fun k ↦ by
        have h : m₀ + 1 + (k : ℤ) = m₀ + (k : ℤ) + 1 := by omega
        rw [h]
    have hv1_sum : Summable fun k : ℕ ↦ ‖v₀ (m₀ + (k : ℤ) + 1)‖ ^ 2 :=
      (hf_sub_idx m₀).congr fun k ↦ by
        dsimp only [Function.comp_apply, v₀]; rw [Complex.norm_conj]
        have h : m₀ - (k : ℤ) = 2 * m₀ + 1 - (m₀ + (k : ℤ) + 1) := by omega
        rw [h]
    have hW_tendsto : Tendsto (fun k : ℕ ↦ ‖W (m₀ + (k : ℤ))‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((hf1_sub.add hv₀_sum).add (hf_sub.add hv1_sum)).tendsto_atTop_zero)
      dsimp only [W]
      let a := ‖f (m₀ + (k : ℤ) + 1)‖; let b := ‖v₀ (m₀ + (k : ℤ))‖
      let c := ‖f (m₀ + (k : ℤ))‖; let d := ‖v₀ (m₀ + (k : ℤ) + 1)‖
      have hsub := (norm_sub_le (f (m₀ + (k : ℤ) + 1) * v₀ (m₀ + (k : ℤ)))
        (f (m₀ + (k : ℤ)) * v₀ (m₀ + (k : ℤ) + 1))).trans_eq (by rw [norm_mul, norm_mul])
      change _ ≤ (a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)
      nlinarith [hsub, sq_nonneg (a - b), sq_nonneg (c - d), norm_nonneg (f (m₀ + (k : ℤ) + 1)),
        norm_nonneg (v₀ (m₀ + (k : ℤ))), norm_nonneg (f (m₀ + (k : ℤ))),
        norm_nonneg (v₀ (m₀ + (k : ℤ) + 1))]
    simp_rw [hW_const] at hW_tendsto
    have hW0 : W m₀ = 0 := norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hW_tendsto)
    have hWm₀ : W m₀ = ((‖f (m₀ + 1)‖ ^ 2 : ℝ) : ℂ) - ((‖f m₀‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [W, v₀]
      rw [(by omega : 2 * m₀ + 1 - m₀ = m₀ + 1), (by omega : 2 * m₀ + 1 - (m₀ + 1) = m₀),
        Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    rw [hWm₀, sub_eq_zero] at hW0
    exact Complex.ofReal_injective hW0
  have hconst_norm (k : ℕ) : ‖f (m + (k : ℤ))‖ ^ 2 = ‖f m‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 := by omega
      rw [hidx, hnorm_step, ih]
  have hinj_m : Function.Injective (fun k : ℕ ↦ m + (k : ℤ)) :=
    fun i j (hij : m + (i : ℤ) = m + (j : ℤ)) ↦
      Nat.cast_injective (by omega : (i : ℤ) = (j : ℤ))
  have hsub_tendsto : Tendsto (fun k : ℕ ↦ ‖f (m + (k : ℤ))‖ ^ 2) atTop (𝓝 0) :=
    (hf_sum.comp_injective hinj_m).tendsto_atTop_zero
  simp_rw [hconst_norm] at hsub_tendsto
  exact hm (norm_eq_zero.1 (sq_eq_zero_iff.1 (tendsto_nhds_unique tendsto_const_nhds hsub_tendsto)))

/-- Negative RAGE witness: on the nontrivial Hilbert space `ℓ²(ℤ, ℂ)` with its canonical
`HilbertBasis`, the discrete Laplacian `shiftLeft + shiftRight` is bounded and self-adjoint with
trivial point spectrum (`ker (Δ - λ • id) = ⊥`), so `b 0 ≠ 0` fails uniform-in-time RAGE
tightness. -/
theorem exists_nontrivial_not_rage_tight :
    Nontrivial ℓ²(ℤ, ℂ) ∧ ∃ (T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) (hT : IsSelfAdjoint T)
      (b : HilbertBasis ℤ ℂ ℓ²(ℤ, ℂ)) (ψ : ℓ²(ℤ, ℂ)), ψ ≠ 0 ∧
        ¬ Tendsto (fun R : ℝ ↦ sSup ((fun t : ℝ ↦ ∑' n : {n : ℤ // R < |(n : ℝ)|},
          ‖⟪b n.val, T.schrodingerGroup hT t ψ⟫_ℂ‖ ^ 2) '' Set.univ)) atTop (𝓝 0) := by
  let b : HilbertBasis ℤ ℂ ℓ²(ℤ, ℂ) := default
  have hb0 : b 0 ≠ 0 := b.orthonormal.ne_zero 0
  let T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := shiftL2 1 + shiftL2 (-1)
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    apply ContinuousLinearMap.eq_of_diagonal; intro f
    rw [ContinuousLinearMap.adjoint_inner_right, add_apply, inner_add_left, inner_add_right,
      inner_shiftL2_one_eq f]
    have hsym : ⟪shiftL2 1 f, f⟫_ℂ = ⟪f, shiftL2 (-1) f⟫_ℂ := by
      rw [← inner_conj_symm, inner_shiftL2_one_eq f, inner_conj_symm]
    rw [hsym, add_comm]
  have hker_bot (lam : ℝ) : (T - (lam : ℂ) • ContinuousLinearMap.id ℂ ℓ²(ℤ, ℂ)).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hf_eq : T f = (lam : ℂ) • f := sub_eq_zero.1 (LinearMap.mem_ker.1 hf)
    refine discrete_laplacian_ker_bot lam f fun n ↦ ?_
    have hn := congrArg (fun g : ℓ²(ℤ, ℂ) ↦ g n) hf_eq
    simpa only [T, add_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      shiftL2_apply, ← sub_eq_add_neg, smul_eq_mul] using hn
  refine ⟨⟨⟨b 0, 0, hb0⟩⟩, T, hT_sa, b, b 0, hb0, ?_⟩
  rw [T.tendsto_sSup_tsum_tail_schrodingerGroup_iff_mem_purePointSubspace hT_sa b (b 0),
    T.purePointSubspace_realSpectralPVM hT_sa]
  simp_rw [hker_bot, iSup_bot]
  have hbot_closed : (⊥ : Submodule ℂ ℓ²(ℤ, ℂ)).topologicalClosure = ⊥ :=
    le_bot_iff.1 (Submodule.topologicalClosure_minimal _ le_rfl isClosed_singleton)
  rw [hbot_closed, Submodule.mem_bot]
  exact hb0

end RAGEWitnesses

end ContinuousLinearMap
