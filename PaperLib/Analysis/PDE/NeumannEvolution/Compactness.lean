module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Bochner–Sobolev Lipschitz Chain Rule, Stampacchia Truncation Identities, and Weak Heat Bridge

For homogeneous Neumann parabolic trajectories `u ∈ H¹(0, T; L²(Ω)) ∩ C⁰([0, T]; W^{1,2}(Ω))` on
bounded domains `Ω`, this module establishes:
1. the general **Bochner–Sobolev Lipschitz primitive chain rule**: for any `K`-Lipschitz scalar
   function `φ : ℝ → ℝ` with antiderivative `Φ(r) = ∫_c^r φ`, the functional
   `t ↦ ∫_{x ∈ Ω} Φ(w(t)(x)) dx` along any Bochner primitive `w(t) = w₀ + ∫₀ᵗ w'(s) ds`
   (`w' ∈ L²(0, T; L²(Ω))`) is `AbsolutelyContinuousOnInterval` on `[0, T]` with a.e. derivative
   `∫_{x ∈ Ω} w'(t)(x) φ(w(t)(x)) dx` and exact fundamental-theorem-of-calculus identity;
2. the **Stampacchia parabolic level-set truncation energy identities** obtained by testing
   `IsLinearNeumannParabolicSolution` against `(u(s) - c)⁺` and `-(c - u(s))⁺` in `W^{1,2}(Ω)`;
3. the **compatibility bridge** from `IsLinearNeumannParabolicSolution` to canonical Bochner
   `H¹(0, T; L²(Ω))` (`BochnerW1p`) and space-time `IsWeakNeumannHeatSolution`.

## Main declarations

* `TauCeti.PDE.lipschitzCompLp`, `TauCeti.PDE.lipschitzCompLp_def`,
  `TauCeti.PDE.coeFn_lipschitzCompLp`, `TauCeti.PDE.lipschitzWith_lipschitzCompLp`: `L²(μ)`
  Nemytskii composition.
* `TauCeti.PDE.absolutelyContinuousOnInterval_integral_lipschitz_primitive`,
  `TauCeti.PDE.ae_hasDerivAt_integral_lipschitz_primitive`,
  `TauCeti.PDE.integral_lipschitz_primitive_bochner_eq`: Bochner–Sobolev Lipschitz chain rule.
* `TauCeti.PDE.linearNeumannParabolic_posPart_sub_const_energy_identity`,
  `TauCeti.PDE.linearNeumannParabolic_const_sub_posPart_energy_identity`,
  `TauCeti.PDE.ae_le_const_of_isLinearNeumannParabolicSolution`,
  `TauCeti.PDE.ae_ge_const_of_isLinearNeumannParabolicSolution`,
  `TauCeti.PDE.linearNeumannParabolic_gradient_energy_identity`: exact Stampacchia parabolic
  truncation energy identities, upper/lower constant comparison principles, and gradient energy
  identity on smooth bounded domains.
* `TauCeti.PDE.exists_bochnerW1p_of_isLinearNeumannParabolicSolution`,
  `TauCeti.PDE.isWeakNeumannHeatSolution_of_isLinearNeumannParabolicSolution`,
  `TauCeti.PDE.exists_isWeakNeumannHeatSolution_of_isLinearNeumannParabolicSolution`: canonical
  bridge into `BochnerW1p` and `IsWeakNeumannHeatSolution`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.PDE

/-! ### Bochner–Sobolev Lipschitz primitive chain rule -/

section LipschitzChainRule

private lemma isFiniteMeasure_restrict_Ioo_compact (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Pointwise quadratic Taylor remainder bound for `r ↦ ∫ s in c..r, φ s` under
`LipschitzWith K φ`. -/
private lemma abs_intervalIntegral_lipschitz_taylor {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (c a b : ℝ) :
    |(∫ r in c..b, φ r) - (∫ r in c..a, φ r) - (b - a) * φ a| ≤ (K : ℝ) * (b - a) ^ 2 := by
  have hcont : Continuous φ := hφ.continuous
  have hsub : (∫ r in c..b, φ r) - (∫ r in c..a, φ r) = ∫ r in a..b, φ r :=
    intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable c b)
      (hcont.intervalIntegrable c a)
  have hconst : (b - a) * φ a = ∫ _ in a..b, φ a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hsub, hconst, ← intervalIntegral.integral_sub (hcont.intervalIntegrable a b)
    intervalIntegrable_const]
  have hlip_pt : ∀ r ∈ uIoc a b, ‖φ r - φ a‖ ≤ (K : ℝ) * |b - a| := fun r hr ↦ by
    rw [← Real.dist_eq]
    refine (hφ.dist_le_mul r a).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [Real.dist_eq, Real.dist_eq]; rcases le_total a b with hab | hba
    · rw [uIoc_of_le hab] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le), abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [hr.2]
    · rw [uIoc_of_ge hba] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith [hr.1]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hlip_pt
  rw [Real.norm_eq_abs] at hbd
  exact hbd.trans_eq (by rw [← sq_abs]; ring)

/-- Pointwise increment bound for `r ↦ ∫ s in c..r, φ s` under `LipschitzWith K φ`. -/
private lemma abs_intervalIntegral_lipschitz_sub_le {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (c a b : ℝ) :
    |(∫ r in c..b, φ r) - (∫ r in c..a, φ r)| ≤
      (|φ c| + (K : ℝ) * (|a - c| + |b - c|)) * |b - a| := by
  have hcont : Continuous φ := hφ.continuous
  rw [intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable c b)
    (hcont.intervalIntegrable c a)]
  have hpt : ∀ r ∈ uIoc a b, ‖φ r‖ ≤ |φ c| + (K : ℝ) * (|a - c| + |b - c|) := fun r hr ↦ by
    have h1 : |φ r - φ c| ≤ (K : ℝ) * |r - c| := by
      simpa only [Real.dist_eq] using hφ.dist_le_mul r c
    have hrc : |r - c| ≤ |a - c| + |b - c| := by
      rcases le_total a b with hab | hba
      · rw [uIoc_of_le hab] at hr
        exact abs_le.mpr ⟨by linarith [neg_abs_le (a - c), abs_nonneg (b - c), hr.1],
          by linarith [le_abs_self (b - c), abs_nonneg (a - c), hr.2]⟩
      · rw [uIoc_of_ge hba] at hr
        exact abs_le.mpr ⟨by linarith [neg_abs_le (b - c), abs_nonneg (a - c), hr.1],
          by linarith [le_abs_self (a - c), abs_nonneg (b - c), hr.2]⟩
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (φ r) (φ c), mul_le_mul_of_nonneg_left hrc K.coe_nonneg]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [Real.norm_eq_abs] at hbd

/-- Integrability of `x ↦ ∫ r in c..(u x), φ r` on a finite-measure space `(α, μ)` for `u ∈ L²(μ)`
and `K`-Lipschitz `φ`. -/
private lemma integrable_lipschitz_primitive_of_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (c : ℝ)
    (u : Lp ℝ 2 μ) :
    Integrable (fun x ↦ ∫ r in c..(u x), φ r) μ := by
  have hcont_P : Continuous (fun y : ℝ ↦ ∫ r in c..y, φ r) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hφ.continuous.intervalIntegrable _ _) c
  have hu_l1 : Integrable (fun x ↦ |u x - c|) μ :=
    ((Lp.memLp u).integrable one_le_two |>.sub (integrable_const c)).norm
  have hu_l2 : Integrable (fun x ↦ (u x - c) ^ 2) μ :=
    ((Lp.memLp u).sub (memLp_const c)).integrable_sq
  refine ((hu_l1.const_mul |φ c|).add (hu_l2.const_mul (K : ℝ))).mono'
    (hcont_P.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) (.of_forall fun x ↦ ?_)
  have hbd := abs_intervalIntegral_lipschitz_sub_le hφ c c (u x)
  rw [intervalIntegral.integral_same, sub_zero, sub_self, abs_zero, zero_add] at hbd
  rw [Real.norm_eq_abs]
  have hrhs : (|φ c| + (K : ℝ) * |u x - c|) * |u x - c| =
      |φ c| * |u x - c| + (K : ℝ) * (u x - c) ^ 2 := by rw [← sq_abs]; ring
  exact hbd.trans_eq hrhs

/-- `L²(μ)` increment bound for `u ↦ ∫ x, ∫ r in c..(u x), φ r` on a finite-measure space. -/
private lemma abs_integral_lipschitz_primitive_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (c : ℝ)
    (u v : Lp ℝ 2 μ) :
    |(∫ x, (∫ r in c..(v x), φ r) ∂μ) - ∫ x, (∫ r in c..(u x), φ r) ∂μ| ≤
      ((|φ c| + 2 * (K : ℝ) * |c|) * Real.sqrt (μ.real univ) + (K : ℝ) * (‖u‖ + ‖v‖)) *
        ‖v - u‖ := by
  rw [← integral_sub (integrable_lipschitz_primitive_of_lp hφ c v)
    (integrable_lipschitz_primitive_of_lp hφ c u)]
  let C₀ : ℝ := |φ c| + 2 * (K : ℝ) * |c|
  have hC₀ : 0 ≤ C₀ := by positivity
  have hg_mem : MemLp (fun x ↦ C₀ + (K : ℝ) * (|u x| + |v x|)) 2 μ :=
    (memLp_const C₀).add (((Lp.memLp u).abs.add (Lp.memLp v).abs).const_mul (K : ℝ))
  have hd_mem : MemLp (fun x ↦ |(v - u : Lp ℝ 2 μ) x|) 2 μ := (Lp.memLp (v - u)).abs
  set gLp := hg_mem.toLp (fun x ↦ C₀ + (K : ℝ) * (|u x| + |v x|))
  set dLp := hd_mem.toLp (fun x ↦ |(v - u : Lp ℝ 2 μ) x|)
  have hpt : ∀ᵐ x ∂μ, |(∫ r in c..(v x), φ r) - ∫ r in c..(u x), φ r| ≤ gLp x * dLp x := by
    filter_upwards [hg_mem.coeFn_toLp, hd_mem.coeFn_toLp, Lp.coeFn_sub v u] with x hg hd hsub
    have hbd := abs_intervalIntegral_lipschitz_sub_le hφ c (u x) (v x)
    have hac : |u x - c| + |v x - c| ≤ 2 * |c| + (|u x| + |v x|) := by
      linarith [abs_sub (u x) c, abs_sub (v x) c]
    have h1 : |φ c| + (K : ℝ) * (|u x - c| + |v x - c|) ≤ C₀ + (K : ℝ) * (|u x| + |v x|) := by
      dsimp only [C₀]; linarith [mul_le_mul_of_nonneg_left hac K.coe_nonneg]
    rw [hg, hd, hsub, Pi.sub_apply]
    exact hbd.trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  have hint_prod : Integrable (fun x ↦ gLp x * dLp x) μ :=
    (Lp.memLp gLp).integrable_mul (Lp.memLp dLp)
  have hle1 : |(∫ x, ((∫ r in c..(v x), φ r) - ∫ r in c..(u x), φ r) ∂μ)| ≤
      ∫ x, gLp x * dLp x ∂μ :=
    abs_integral_le_integral_abs.trans <| integral_mono_ae
      ((integrable_lipschitz_primitive_of_lp hφ c v).sub
        (integrable_lipschitz_primitive_of_lp hφ c u)).abs hint_prod hpt
  have hcs : ∫ x, gLp x * dLp x ∂μ ≤ ‖gLp‖ * ‖dLp‖ := by
    have heq : ∫ x, gLp x * dLp x ∂μ = ⟪gLp, dLp⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x ↦ by
        change gLp x * dLp x = ⟪gLp x, dLp x⟫_ℝ; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [heq]; exact real_inner_le_norm gLp dLp
  have hd_norm : ‖dLp‖ ≤ ‖v - u‖ :=
    Lp.norm_le_norm_of_ae_le (hd_mem.coeFn_toLp.mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  have hc_norm : ‖(Lp.const 2 μ C₀ : Lp ℝ 2 μ)‖ = C₀ * Real.sqrt (μ.real univ) := by
    have hsq : ‖(Lp.const 2 μ C₀ : Lp ℝ 2 μ)‖ ^ 2 = (C₀ * Real.sqrt (μ.real univ)) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (Lp.const 2 μ C₀), integral_congr_ae
        ((Lp.coeFn_const 2 μ C₀).mono fun x hx ↦ by rw [hx, Function.const_apply,
          Real.norm_eq_abs, sq_abs]), integral_const, smul_eq_mul, mul_pow,
        Real.sq_sqrt measureReal_nonneg, mul_comm]
    nlinarith [norm_nonneg (Lp.const 2 μ C₀ : Lp ℝ 2 μ),
      mul_nonneg hC₀ (Real.sqrt_nonneg (μ.real univ))]
  have huv_mem : MemLp (fun x ↦ |u x| + |v x|) 2 μ := (Lp.memLp u).abs.add (Lp.memLp v).abs
  set uvLp := huv_mem.toLp (fun x ↦ |u x| + |v x|)
  have huv_norm : ‖uvLp‖ ≤ ‖u‖ + ‖v‖ := by
    simpa only [one_mul] using Lp.norm_le_add_of_ae_norm_le (g := u) (h := v)
      zero_le_one zero_le_one (huv_mem.coeFn_toLp.mono fun x hx ↦ by
        rw [hx, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
          Real.norm_eq_abs, Real.norm_eq_abs, one_mul, one_mul])
  have hg_norm : ‖gLp‖ ≤ C₀ * Real.sqrt (μ.real univ) + (K : ℝ) * (‖u‖ + ‖v‖) := by
    have hle_add := Lp.norm_le_add_of_ae_norm_le (g := Lp.const 2 μ C₀) (h := uvLp)
      zero_le_one K.coe_nonneg <| by
        filter_upwards [hg_mem.coeFn_toLp, Lp.coeFn_const 2 μ C₀, huv_mem.coeFn_toLp]
          with x hg hc huv
        rw [hg, Real.norm_of_nonneg (by positivity), hc, Function.const_apply,
          Real.norm_of_nonneg hC₀, one_mul, huv,
          Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    rw [one_mul, hc_norm] at hle_add
    exact hle_add.trans (add_le_add_right (mul_le_mul_of_nonneg_left huv_norm K.coe_nonneg) _)
  exact (hle1.trans hcs).trans (mul_le_mul hg_norm hd_norm (norm_nonneg _) (by positivity))

/-- Canonical `L²(μ)` Nemytskii composition `u ↦ φ ∘ u` on a finite-measure space `(α, μ)`. -/
def lipschitzCompLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (((LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_sub_right] using hφ.dist_le_mul x y :
        LipschitzWith K (fun r ↦ φ r - φ 0)).comp_memLp (sub_self (φ 0))
    (Lp.memLp u)).add (memLp_const (φ 0)) |>.ae_eq
      (.of_forall fun x ↦ sub_add_cancel (φ (u x)) (φ 0))).toLp (fun x ↦ φ (u x))

/-- Unfolding equality for `lipschitzCompLp`. -/
theorem lipschitzCompLp_def {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (u : Lp ℝ 2 μ) :
    lipschitzCompLp hφ u =
      (((LipschitzWith.of_dist_le_mul fun x y ↦ by
          simpa only [dist_sub_right] using hφ.dist_le_mul x y :
            LipschitzWith K (fun r ↦ φ r - φ 0)).comp_memLp (sub_self (φ 0))
        (Lp.memLp u)).add (memLp_const (φ 0)) |>.ae_eq
          (.of_forall fun x ↦ sub_add_cancel (φ (u x)) (φ 0))).toLp (fun x ↦ φ (u x)) := by
  rw [lipschitzCompLp]

/-- Almost-everywhere evaluation of `lipschitzCompLp`. -/
theorem coeFn_lipschitzCompLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (u : Lp ℝ 2 μ) :
    (lipschitzCompLp hφ u : α → ℝ) =ᵐ[μ] fun x ↦ φ (u x) :=
  MemLp.coeFn_toLp _

/-- Global `K`-Lipschitz continuity of `lipschitzCompLp hφ` on `L²(μ)`. -/
theorem lipschitzWith_lipschitzCompLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    LipschitzWith K (lipschitzCompLp (μ := μ) hφ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hae : ∀ᵐ x ∂μ, ‖(lipschitzCompLp hφ u - lipschitzCompLp hφ v : Lp ℝ 2 μ) x‖ ≤
      (K : ℝ) * ‖(u - v : Lp ℝ 2 μ) x‖ := by
    filter_upwards [Lp.coeFn_sub (lipschitzCompLp hφ u) (lipschitzCompLp hφ v),
      coeFn_lipschitzCompLp hφ u, coeFn_lipschitzCompLp hφ v, Lp.coeFn_sub u v]
      with x hsub1 hu hv hsub2
    rw [hsub1, Pi.sub_apply, hu, hv, hsub2, Pi.sub_apply, ← dist_eq_norm, ← dist_eq_norm]
    exact hφ.dist_le_mul (u x) (v x)
  simpa only [norm_zero, mul_zero, add_zero] using
    Lp.norm_le_add_of_ae_norm_le (g := u - v) (h := (0 : Lp ℝ 2 μ)) K.coe_nonneg zero_le_one
      (hae.mono fun x hx ↦ by linarith [norm_nonneg ((0 : Lp ℝ 2 μ) x)])

/-- **Absolute continuity of Lipschitz primitives along `H¹(0, T; L²(μ))` curves.** For any finite
measure `μ`, `K`-Lipschitz `φ : ℝ → ℝ`, `c ∈ ℝ`, `w₀ ∈ L²(μ)`, and `w' ∈ L²(0, T; L²(μ))`, the
functional `t ↦ ∫ x, (∫ r in c..((w₀ + ∫₀ᵗ w') x), φ r) ∂μ` is `AbsolutelyContinuousOnInterval` on
`[0, T]`. -/
theorem absolutelyContinuousOnInterval_integral_lipschitz_primitive {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (c : ℝ) (w₀ : Lp ℝ 2 μ)
    {w' : ℝ → Lp ℝ 2 μ} (hw' : MemLp w' 2 (volume.restrict (Ioo 0 T))) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ ∫ x, (∫ r in c..((w₀ + ∫ s in (0 : ℝ)..t, w' s : Lp ℝ 2 μ) x), φ r) ∂μ) 0 T := by
  have := isFiniteMeasure_restrict_Ioo_compact 0 T
  set w : ℝ → Lp ℝ 2 μ := fun t ↦ w₀ + ∫ s in (0 : ℝ)..t, w' s
  set F : ℝ → ℝ := fun t ↦ ∫ x, (∫ r in c..(w t x), φ r) ∂μ
  have hw'_int : IntegrableOn w' (Ioo 0 T) volume := hw'.integrable one_le_two
  have hw_cont : ContinuousOn w (Icc 0 T) := continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hw'_int
      ⟨le_rfl, hT⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hB0 : 0 ≤ B := (norm_nonneg (w 0)).trans (hB 0 ⟨le_rfl, hT⟩)
  let M : ℝ := (|φ c| + 2 * (K : ℝ) * |c|) * Real.sqrt (μ.real univ) + 2 * (K : ℝ) * B
  have hM0 : 0 ≤ M := by positivity
  have hMw_int : IntegrableOn (fun s ↦ M * ‖w' s‖) (Ioo 0 T) volume := hw'_int.norm.const_mul M
  have hint_norm : IntervalIntegrable (fun s ↦ M * ‖w' s‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr hMw_int
  have hac_norm := hint_norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hac_norm ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_ac⟩ := hac_norm ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ (Finset.sum_le_sum fun i hi ↦ ?_).trans_lt (hδ_ac E hE hlen)⟩
  have hmem := hE.1 i hi; rw [uIcc_of_le hT] at hmem
  have ht1 : IntervalIntegrable w' volume 0 (E.2 i).1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hmem.1.1).mpr
      (hw'_int.mono_set (Ioo_subset_Ioo_right hmem.1.2))
  have ht2 : IntervalIntegrable w' volume 0 (E.2 i).2 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hmem.2.1).mpr
      (hw'_int.mono_set (Ioo_subset_Ioo_right hmem.2.2))
  have htn1 : IntervalIntegrable (fun s ↦ M * ‖w' s‖) volume 0 (E.2 i).1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hmem.1.1).mpr
      (hMw_int.mono_set (Ioo_subset_Ioo_right hmem.1.2))
  have htn2 : IntervalIntegrable (fun s ↦ M * ‖w' s‖) volume 0 (E.2 i).2 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hmem.2.1).mpr
      (hMw_int.mono_set (Ioo_subset_Ioo_right hmem.2.2))
  have hw_sub : w (E.2 i).2 - w (E.2 i).1 = ∫ s in (E.2 i).1..(E.2 i).2, w' s := by
    dsimp only [w]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left ht2 ht1]
  have hinc := abs_integral_lipschitz_primitive_sub_le hφ c (w (E.2 i).1) (w (E.2 i).2)
  have hcoeff : (|φ c| + 2 * (K : ℝ) * |c|) * Real.sqrt (μ.real univ) +
      (K : ℝ) * (‖w (E.2 i).1‖ + ‖w (E.2 i).2‖) ≤ M := by
    dsimp only [M]
    linarith [mul_le_mul_of_nonneg_left (add_le_add (hB _ hmem.1) (hB _ hmem.2)) K.coe_nonneg]
  rw [Real.dist_eq, abs_sub_comm]
  calc |F (E.2 i).2 - F (E.2 i).1|
      ≤ M * ‖w (E.2 i).2 - w (E.2 i).1‖ :=
        hinc.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
    _ = M * ‖∫ s in (E.2 i).1..(E.2 i).2, w' s‖ := by rw [hw_sub]
    _ ≤ M * |∫ s in (E.2 i).1..(E.2 i).2, ‖w' s‖| :=
        mul_le_mul_of_nonneg_left intervalIntegral.norm_integral_le_abs_integral_norm hM0
    _ = |∫ s in (E.2 i).1..(E.2 i).2, M * ‖w' s‖| := by
        rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hM0]
    _ = dist (∫ s in (0 : ℝ)..(E.2 i).1, M * ‖w' s‖)
          (∫ s in (0 : ℝ)..(E.2 i).2, M * ‖w' s‖) := by
        rw [Real.dist_eq, abs_sub_comm, intervalIntegral.integral_interval_sub_left htn2 htn1]

/-- Quadratic `L²(μ)` Taylor remainder bound for `u ↦ ∫ x, ∫ r in c..(u x), φ r`. -/
private lemma abs_integral_lipschitz_taylor_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (c : ℝ)
    (u v : Lp ℝ 2 μ) :
    |(∫ x, (∫ r in c..(v x), φ r) ∂μ) - (∫ x, (∫ r in c..(u x), φ r) ∂μ) -
        ⟪v - u, lipschitzCompLp hφ u⟫_ℝ| ≤ (K : ℝ) * ‖v - u‖ ^ 2 := by
  set ψ := lipschitzCompLp hφ u
  have hinner_eq : ⟪v - u, ψ⟫_ℝ = ∫ x, (v x - u x) * φ (u x) ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v u, coeFn_lipschitzCompLp hφ u] with x hsub hψ
    change ⟪(v - u : Lp ℝ 2 μ) x, ψ x⟫_ℝ = _
    rw [hsub, Pi.sub_apply, hψ, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_lin : Integrable (fun x ↦ (v x - u x) * φ (u x)) μ := by
    refine ((Lp.memLp (v - u)).integrable_inner (Lp.memLp ψ)).congr ?_
    filter_upwards [Lp.coeFn_sub v u, coeFn_lipschitzCompLp hφ u] with x hsub hψ
    change ⟪(v - u : Lp ℝ 2 μ) x, ψ x⟫_ℝ = _
    rw [hsub, Pi.sub_apply, hψ, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_diff : Integrable (fun x ↦ (∫ r in c..(v x), φ r) - ∫ r in c..(u x), φ r) μ :=
    (integrable_lipschitz_primitive_of_lp hφ c v).sub (integrable_lipschitz_primitive_of_lp hφ c u)
  rw [hinner_eq, ← integral_sub (integrable_lipschitz_primitive_of_lp hφ c v)
    (integrable_lipschitz_primitive_of_lp hφ c u), ← integral_sub hint_diff hint_lin]
  have hsq_int : Integrable (fun x ↦ (K : ℝ) * (v x - u x) ^ 2) μ := by
    refine (((Lp.memLp (v - u)).norm.integrable_sq).const_mul (K : ℝ)).congr ?_
    filter_upwards [Lp.coeFn_sub v u] with x hsub
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hle_int : |(∫ x, ((∫ r in c..(v x), φ r) - (∫ r in c..(u x), φ r) -
        (v x - u x) * φ (u x)) ∂μ)| ≤ ∫ x, (K : ℝ) * (v x - u x) ^ 2 ∂μ :=
    abs_integral_le_integral_abs.trans <| integral_mono_ae (hint_diff.sub hint_lin).abs hsq_int
      (.of_forall fun x ↦ abs_intervalIntegral_lipschitz_taylor hφ c (u x) (v x))
  refine hle_int.trans_eq ?_
  rw [integral_const_mul, ← Lp.integral_norm_sq_eq_norm_sq (v - u)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v u] with x hsub
  rw [hsub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]

/-- **Almost-everywhere time derivative of Lipschitz primitives along `H¹(0, T; L²(μ))` curves.** -/
theorem ae_hasDerivAt_integral_lipschitz_primitive {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (c : ℝ) (w₀ : Lp ℝ 2 μ) {w' : ℝ → Lp ℝ 2 μ}
    (hw' : MemLp w' 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt (fun t ↦ ∫ x, (∫ r in c..((w₀ + ∫ s in (0 : ℝ)..t, w' s : Lp ℝ 2 μ) x), φ r) ∂μ)
        ⟪w' t, lipschitzCompLp hφ (w₀ + ∫ s in (0 : ℝ)..t, w' s)⟫_ℝ t := by
  have := isFiniteMeasure_restrict_Ioo_compact 0 T
  set w : ℝ → Lp ℝ 2 μ := fun t ↦ w₀ + ∫ s in (0 : ℝ)..t, w' s
  set F : ℝ → ℝ := fun t ↦ ∫ x, (∫ r in c..(w t x), φ r) ∂μ
  have hint : IntervalIntegrable w' volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hw'.integrable one_le_two)
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
  have hdw : HasDerivAt w (w' t) t :=
    ((hasDerivAt_const t w₀).fun_add (ht ht_mem 0 left_mem_uIcc)).congr_deriv (zero_add (w' t))
  set ψt : Lp ℝ 2 μ := lipschitzCompLp hφ (w t)
  have hd_lin : HasDerivAt (fun r ↦ ⟪w r - w t, ψt⟫_ℝ) ⟪w' t, ψt⟫_ℝ t := by
    have hclm := (innerSL ℝ ψt).hasFDerivAt.comp_hasDerivAt t (hdw.sub_const (w t))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm ψt] using hclm
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdw hd_lin ⊢
  rw [Asymptotics.isLittleO_iff] at hdw hd_lin ⊢
  intro ε hε
  have h1 := @hdw 1 zero_lt_one
  have h2 := @hd_lin (ε / 2) (by positivity)
  let C : ℝ := 1 + ‖w' t‖
  have hC : 0 < C := by positivity
  filter_upwards [h1, h2, Metric.ball_mem_nhds (0 : ℝ)
    (show 0 < (ε / 2) / (((K : ℝ) + 1) * C ^ 2) by positivity)] with h hh1 hh2 hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hw_bd : ‖w (t + h) - w t‖ ≤ C * ‖h‖ := by
    have htri := norm_add_le (w (t + h) - w t - h • w' t) (h • w' t)
    rw [sub_add_cancel, norm_smul] at htri
    linarith [htri, hh1]
  have hrem : |F (t + h) - F t - ⟪w (t + h) - w t, ψt⟫_ℝ| ≤ (ε / 2) * ‖h‖ := by
    have htay := abs_integral_lipschitz_taylor_lp hφ c (w t) (w (t + h))
    have hsq : ‖w (t + h) - w t‖ ^ 2 ≤ C ^ 2 * ‖h‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hw_bd 2
    calc |F (t + h) - F t - ⟪w (t + h) - w t, ψt⟫_ℝ|
        ≤ (K : ℝ) * ‖w (t + h) - w t‖ ^ 2 := htay
      _ ≤ ((K : ℝ) + 1) * (C ^ 2 * ‖h‖ ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hsq K.coe_nonneg]
      _ = (((K : ℝ) + 1) * C ^ 2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ (ε / 2) * ‖h‖ := mul_le_mul_of_nonneg_right
          ((lt_div_iff₀' (by positivity)).mp hball).le (norm_nonneg h)
  rw [sub_self, inner_zero_left, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hh2
  rw [Real.norm_eq_abs, smul_eq_mul]
  have hsplit : F (t + h) - F t - h * ⟪w' t, ψt⟫_ℝ =
      (F (t + h) - F t - ⟪w (t + h) - w t, ψt⟫_ℝ) +
        (⟪w (t + h) - w t, ψt⟫_ℝ - h * ⟪w' t, ψt⟫_ℝ) := by ring
  rw [hsplit]
  linarith [abs_add_le (F (t + h) - F t - ⟪w (t + h) - w t, ψt⟫_ℝ)
    (⟪w (t + h) - w t, ψt⟫_ℝ - h * ⟪w' t, ψt⟫_ℝ)]

/-- **Bochner–Sobolev Lipschitz primitive chain rule (FTC form).** Along any curve `w : ℝ → L²(μ)`
on a finite-measure space `(α, μ)` satisfying `w(t) = w₀ + ∫₀ᵗ w'(s) ds` on `[0, T]` with
`w' ∈ L²(0, T; L²(μ))`, and for any `K`-Lipschitz `φ : ℝ → ℝ` and basepoint `c ∈ ℝ`:
`∫ x, (∫ r in c..(w t x), φ r) ∂μ = ∫ x, (∫ r in c..(w₀ x), φ r) ∂μ + ∫₀ᵗ ⟪w'(s), φ(w(s))⟫ ds`. -/
theorem integral_lipschitz_primitive_bochner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (c : ℝ) {w₀ : Lp ℝ 2 μ} {w w' : ℝ → Lp ℝ 2 μ}
    (hw' : MemLp w' 2 (volume.restrict (Ioo 0 T)))
    (hw_ftc : ∀ t ∈ Icc 0 T, w t = w₀ + ∫ s in (0 : ℝ)..t, w' s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x, (∫ r in c..(w t x), φ r) ∂μ =
      (∫ x, (∫ r in c..(w₀ x), φ r) ∂μ) +
        ∫ s in (0 : ℝ)..t, ⟪w' s, lipschitzCompLp hφ (w s)⟫_ℝ := by
  set P : ℝ → Lp ℝ 2 μ := fun s ↦ w₀ + ∫ r in (0 : ℝ)..s, w' r
  set F : ℝ → ℝ := fun s ↦ ∫ x, (∫ r in c..(P s x), φ r) ∂μ
  have hac := (absolutelyContinuousOnInterval_integral_lipschitz_primitive hT hφ c w₀ hw').mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hftc : ∫ s in (0 : ℝ)..t, deriv F s = F t - F 0 := hac.integral_deriv_eq_sub
  have hF0 : F 0 = ∫ x, (∫ r in c..(w₀ x), φ r) ∂μ := by simp [F, P]
  have hFt : F t = ∫ x, (∫ r in c..(w t x), φ r) ∂μ := by
    dsimp only [F, P]; rw [← hw_ftc t ht]
  have hd_eq : ∫ s in (0 : ℝ)..t, deriv F s =
      ∫ s in (0 : ℝ)..t, ⟪w' s, lipschitzCompLp hφ (w s)⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_hasDerivAt_integral_lipschitz_primitive hT hφ c w₀ hw'] with s hs hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_Icc : s ∈ Icc 0 T := ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    have hd := (hs (by rw [uIcc_of_le hT]; exact hs_Icc)).deriv
    change deriv F s = _ at hd; rw [hd, ← hw_ftc s hs_Icc]
  linarith

end LipschitzChainRule

/-! ### Stampacchia parabolic level-set truncation energy identities -/

section StampacchiaParabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_posPart_primitive_eq_half_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (c : ℝ) (u : Lp ℝ 2 μ) :
    ∫ x, (∫ r in c..(u x), max (r - c) 0) ∂μ =
      (1 / 2 : ℝ) * ‖Lp.posPart (u - Lp.const 2 μ c)‖ ^ 2 := by
  have hprim : ∀ y : ℝ, ∫ r in c..y, max (r - c) 0 = (1 / 2 : ℝ) * max (y - c) 0 ^ 2 := fun y ↦ by
    rcases le_total c y with hcy | hyc
    · have heq : ∫ r in c..y, max (r - c) 0 = ∫ r in c..y, (r - c) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hcy] at hr; exact max_eq_left (sub_nonneg.mpr hr.1)
      have hderiv : ∀ r ∈ uIcc c y,
          HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - c) ^ 2) (r - c) r := fun r _ ↦
        (((hasDerivAt_id r).sub_const c).pow 2).const_mul (1 / 2 : ℝ) |>.congr_deriv
          (by simp only [id_eq]; ring)
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub continuous_const).intervalIntegrable c y),
        max_eq_left (sub_nonneg.mpr hcy)]; ring
    · have heq : ∫ r in c..y, max (r - c) 0 = ∫ _ in c..y, (0 : ℝ) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_ge hyc] at hr; exact max_eq_right (sub_nonpos.mpr hr.2)
      rw [heq, intervalIntegral.integral_zero, max_eq_right (sub_nonpos.mpr hyc),
        zero_pow two_ne_zero, mul_zero]
  simp_rw [hprim, integral_const_mul]; congr 1
  rw [← Lp.integral_norm_sq_eq_norm_sq (Lp.posPart (u - Lp.const 2 μ c))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_posPart (u - Lp.const 2 μ c), Lp.coeFn_sub u (Lp.const 2 μ c),
    Lp.coeFn_const 2 μ c] with x hp hsub hc
  rw [hp, hsub, Pi.sub_apply, hc, Function.const_apply, Real.norm_eq_abs, sq_abs]

/-- **Stampacchia upper level-set parabolic energy identity.** Testing a strong-in-time linear
Neumann parabolic solution `u` on a finite-measure open domain `Ω` against `(u(s) - c)⁺` at any
level `c ∈ ℝ` yields:
`(κ / 2) ‖(u(t) - c)⁺‖_{L²}² + ∫₀ᵗ ‖∇(u(s) - c)⁺‖_{L²}² ds =
  (κ / 2) ‖(u₀ - c)⁺‖_{L²}² + ∫₀ᵗ ⟪h(s), (u(s) - c)⁺⟫_{L²} ds`. -/
theorem linearNeumannParabolic_posPart_sub_const_energy_identity {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T κ : ℝ} (hT : 0 ≤ T) (c : ℝ)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u') {t : ℝ} (ht : t ∈ Icc 0 T) :
    (κ / 2) * ‖W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (u t - W1p.const c))‖ ^ 2 +
        ∫ s in (0 : ℝ)..t,
          ‖W1p.gradient (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (u s - W1p.const c))‖ ^ 2 =
      (κ / 2) * ‖W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (u₀ - W1p.const c))‖ ^ 2 +
        ∫ s in (0 : ℝ)..t,
          ⟪h s, W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (u s - W1p.const c))⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_compact 0 T
  let hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, _, hu'_mem, hu_ftc, hpde⟩
  have hφ : LipschitzWith 1 (fun r : ℝ ↦ max (r - c) 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total (x - c) 0 with hx | hx <;> rcases le_total (y - c) 0 with hy | hy
      · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
        linarith [neg_abs_le (x - y)]
      · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
        linarith [le_abs_self (x - y)]
      · rw [max_eq_left hx, max_eq_left hy, sub_sub_sub_cancel_right]
  have hchain := integral_lipschitz_primitive_bochner_eq hT hφ c hu'_mem hu_ftc ht
  let v : ℝ → W1p volume Ω 2 := fun s ↦ W1p.posPart hp2 (u s - W1p.const c)
  have hv_val : ∀ w : W1p volume Ω 2,
      W1p.value (W1p.posPart hp2 (w - W1p.const c)) =
        Lp.posPart (W1p.value w - Lp.const 2 (volume.restrict (Ω : Set E)) c) := fun w ↦ by
    rw [W1p.value_posPart, map_sub, W1p.value_const]
  have hcomp_eq : ∀ s, lipschitzCompLp hφ (W1p.value (u s)) = W1p.value (v s) := fun s ↦ by
    rw [hv_val (u s)]; apply Lp.ext
    filter_upwards [coeFn_lipschitzCompLp hφ (W1p.value (u s)),
      Lp.coeFn_posPart (W1p.value (u s) - Lp.const 2 _ c),
      Lp.coeFn_sub (W1p.value (u s)) (Lp.const 2 _ c),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.sub_apply, h4, Function.const_apply]
  rw [integral_posPart_primitive_eq_half_norm_sq, integral_posPart_primitive_eq_half_norm_sq,
    ← hv_val (u t), ← hv_val u₀] at hchain
  simp_rw [hcomp_eq] at hchain
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    (W1p.continuous_posPart hp2).comp_continuousOn (hu_cont.sub continuousOn_const)
  have hval_cont : ContinuousOn (fun s ↦ W1p.value (v s)) (Icc 0 T) :=
    (W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn hv_cont
  have hgrad_cont : ContinuousOn (fun s ↦ ‖W1p.gradient (v s)‖ ^ 2) (Icc 0 T) :=
    (((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hv_cont).norm).pow 2
  have hv_mem : MemLp (fun s ↦ W1p.value (v s)) 2 (volume.restrict (Ioo 0 T)) :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hu'_int : IntervalIntegrable (fun s ↦ κ * ⟪u' s, W1p.value (v s)⟫_ℝ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (((hu'_mem.integrable_inner hv_mem).const_mul κ).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hgrad_int : IntervalIntegrable (fun s ↦ ‖W1p.gradient (v s)‖ ^ 2) volume 0 t :=
    (hgrad_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hgrad_self : ∀ s, ⟪W1p.gradient (u s), W1p.gradient (v s)⟫_ℝ = ‖W1p.gradient (v s)‖ ^ 2 :=
    fun s ↦ by
      have hg_sub : W1p.gradient (u s - W1p.const c) = W1p.gradient (u s) := by
        rw [map_sub, W1p.gradient_const, sub_zero]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_posPart_ae hp2 (u s - W1p.const c)] with x hx
      dsimp only [v]; rw [hx, hg_sub]
      by_cases hpos : 0 < W1p.value (u s - W1p.const c) x <;>
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hpos, ↓reduceIte, inner_zero_right]
  have hpde_int : (∫ s in (0 : ℝ)..t, κ * ⟪u' s, W1p.value (v s)⟫_ℝ) +
      (∫ s in (0 : ℝ)..t, ‖W1p.gradient (v s)‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (v s)⟫_ℝ := by
    rw [← intervalIntegral.integral_add hu'_int hgrad_int, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hpde_t := (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hpde).mono
      fun s hs ↦ by simpa only [hgrad_self s] using hs (v s)
    rwa [ae_restrict_iff' measurableSet_Ioo] at hpde_t
  have hkint : ∫ s in (0 : ℝ)..t, κ * ⟪u' s, W1p.value (v s)⟫_ℝ =
      κ * ∫ s in (0 : ℝ)..t, ⟪u' s, W1p.value (v s)⟫_ℝ :=
    intervalIntegral.integral_const_mul κ _
  linarith [congrArg (κ * ·) hchain, hkint]

/-- **Stampacchia lower level-set parabolic energy identity.** Testing a strong-in-time linear
Neumann parabolic solution `u` on a finite-measure open domain `Ω` against `-(c - u(s))⁺` at any
level `c ∈ ℝ` yields:
`(κ / 2) ‖(c - u(t))⁺‖_{L²}² + ∫₀ᵗ ‖∇(c - u(s))⁺‖_{L²}² ds =
  (κ / 2) ‖(c - u₀)⁺‖_{L²}² - ∫₀ᵗ ⟪h(s), (c - u(s))⁺⟫_{L²} ds`. -/
theorem linearNeumannParabolic_const_sub_posPart_energy_identity {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T κ : ℝ} (hT : 0 ≤ T) (c : ℝ)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u') {t : ℝ} (ht : t ∈ Icc 0 T) :
    (κ / 2) * ‖W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const c - u t))‖ ^ 2 +
        ∫ s in (0 : ℝ)..t,
          ‖W1p.gradient (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const c - u s))‖ ^ 2 =
      (κ / 2) * ‖W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const c - u₀))‖ ^ 2 -
        ∫ s in (0 : ℝ)..t,
          ⟪h s, W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const c - u s))⟫_ℝ := by
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  have hneg_sol : IsLinearNeumannParabolicSolution Ω T κ (-u₀) (-h) (-u) (-u') := by
    refine isLinearNeumannParabolicSolution_iff.mpr
      ⟨hu_cont.neg, by simp [hu0], hu'_mem.neg, fun s hs ↦ ?_, ?_⟩
    · have hv_neg : ∀ w : W1p volume Ω 2, W1p.value (-w) = -W1p.value w := fun w ↦ map_neg _ w
      rw [Pi.neg_apply, hv_neg, hv_neg, hu_ftc s hs,
        show ∫ r in (0 : ℝ)..s, (-u') r = -∫ r in (0 : ℝ)..s, u' r from
          intervalIntegral.integral_neg, neg_add]
    · filter_upwards [hpde] with s hs v
      have hg_neg : W1p.gradient (-u s) = -W1p.gradient (u s) := map_neg _ (u s)
      rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, hg_neg, inner_neg_left, inner_neg_left,
        inner_neg_left]
      linarith [hs v]
  have hid := linearNeumannParabolic_posPart_sub_const_energy_identity hT (-c) hneg_sol ht
  have hconst_all : ∀ w : W1p volume Ω 2, -w - W1p.const (-c) = W1p.const c - w := fun w ↦ by
    apply W1p.ext_value
    rw [map_sub, map_neg, W1p.value_const]
    symm
    rw [map_sub, W1p.value_const]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (-W1p.value w) (Lp.const 2 _ (-c)),
      Lp.coeFn_neg (W1p.value w), Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) (-c),
      Lp.coeFn_sub (Lp.const 2 _ c) (W1p.value w),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, Function.const_apply, h4, Pi.sub_apply, h5,
      Function.const_apply]; ring
  simp_rw [Pi.neg_apply, hconst_all, inner_neg_left, intervalIntegral.integral_neg] at hid
  linarith

/-- **Stampacchia upper constant comparison principle.** On a finite-measure open domain `Ω`, if
`u₀ ≤ c` a.e. on `Ω` and `h(s)(x) ≤ 0` a.e. on `{x ∈ Ω | c < u(s)(x)}` for a.e. `s ∈ (0, T)`, then
for every `t ∈ [0, T]` (`κ > 0`), `(u(t) - c)⁺ = 0` in `W^{1,2}(Ω)` and `u(t) ≤ c` a.e. on `Ω`. -/
theorem ae_le_const_of_isLinearNeumannParabolicSolution {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (c : ℝ)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u')
    (hu₀ : (W1p.value u₀ : E → ℝ) ≤ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ c)
    (hh : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      c < (W1p.value (u s) : E → ℝ) x → (h s : E → ℝ) x ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    W1p.posPart (p := 2) ENNReal.ofNat_ne_top (u t - W1p.const c) = 0 ∧
      (W1p.value (u t) : E → ℝ) ≤ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ c := by
  let hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let v : ℝ → W1p volume Ω 2 := fun s ↦ W1p.posPart hp2 (u s - W1p.const c)
  have hv_ae : ∀ w : W1p volume Ω 2, (W1p.value (W1p.posPart hp2 (w - W1p.const c)) : E → ℝ) =ᵐ[
      volume.restrict (Ω : Set E)] fun x ↦ max ((W1p.value w : E → ℝ) x - c) 0 := fun w ↦ by
    rw [W1p.value_posPart, map_sub, W1p.value_const]
    filter_upwards [Lp.coeFn_posPart (W1p.value w - Lp.const 2 _ c),
      Lp.coeFn_sub (W1p.value w) (Lp.const 2 _ c),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c] with x hp hs hc
    rw [hp, hs, Pi.sub_apply, hc, Function.const_apply]
  have hv0 : W1p.value (W1p.posPart hp2 (u₀ - W1p.const c)) = 0 := by
    apply Lp.ext; filter_upwards [hv_ae u₀, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
      hu₀] with x hx hz hle
    rw [hx, hz, Pi.zero_apply]; exact max_eq_right (sub_nonpos.mpr hle)
  have hrhs_le : ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (v s)⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine integral_nonpos_of_ae <| (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right ht.2) hh).mono fun s hs ↦ ?_
    change ⟪h s, W1p.value (v s)⟫_ℝ ≤ 0; rw [L2.inner_def]
    refine integral_nonpos_of_ae <| (hs.and (hv_ae (u s))).mono fun x ⟨hsx, hvx⟩ ↦ ?_
    change ⟪(h s : E → ℝ) x, (W1p.value (v s) : E → ℝ) x⟫_ℝ ≤ 0
    rw [RCLike.inner_apply, conj_trivial, hvx]; dsimp only
    by_cases hgt : c < (W1p.value (u s) : E → ℝ) x
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (hsx hgt)
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hgt)), zero_mul]
  have hen := linearNeumannParabolic_posPart_sub_const_energy_identity hT c hsol ht
  rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hen
  have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
  have hvt0 : W1p.value (v t) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖W1p.value (v t)‖]
  have hv_zero : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
  refine ⟨W1p.ext_value (hvt0.trans hv_zero.symm), ?_⟩
  filter_upwards [hv_ae (u t), hvt0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx hz
  have hmax0 : max ((W1p.value (u t) : E → ℝ) x - c) 0 = 0 := hx.symm.trans hz
  linarith [le_max_left ((W1p.value (u t) : E → ℝ) x - c) 0]

/-- **Stampacchia lower constant comparison principle.** On a finite-measure open domain `Ω`, if
`c ≤ u₀` a.e. on `Ω` and `0 ≤ h(s)(x)` a.e. on `{x ∈ Ω | u(s)(x) < c}` for a.e. `s ∈ (0, T)`, then
for every `t ∈ [0, T]` (`κ > 0`), `(c - u(t))⁺ = 0` in `W^{1,2}(Ω)` and `c ≤ u(t)` a.e. on `Ω`. -/
theorem ae_ge_const_of_isLinearNeumannParabolicSolution {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (c : ℝ)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u')
    (hu₀ : (fun _ ↦ c) ≤ᵐ[volume.restrict (Ω : Set E)] (W1p.value u₀ : E → ℝ))
    (hh : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      (W1p.value (u s) : E → ℝ) x < c → 0 ≤ (h s : E → ℝ) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const c - u t) = 0 ∧
      (fun _ ↦ c) ≤ᵐ[volume.restrict (Ω : Set E)] (W1p.value (u t) : E → ℝ) := by
  let hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let v : ℝ → W1p volume Ω 2 := fun s ↦ W1p.posPart hp2 (W1p.const c - u s)
  have hv_ae : ∀ w : W1p volume Ω 2, (W1p.value (W1p.posPart hp2 (W1p.const c - w)) : E → ℝ) =ᵐ[
      volume.restrict (Ω : Set E)] fun x ↦ max (c - (W1p.value w : E → ℝ) x) 0 := fun w ↦ by
    rw [W1p.value_posPart, map_sub, W1p.value_const]
    filter_upwards [Lp.coeFn_posPart (Lp.const 2 _ c - W1p.value w),
      Lp.coeFn_sub (Lp.const 2 _ c) (W1p.value w),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c] with x hp hs hc
    rw [hp, hs, Pi.sub_apply, hc, Function.const_apply]
  have hv0 : W1p.value (W1p.posPart hp2 (W1p.const c - u₀)) = 0 := by
    apply Lp.ext; filter_upwards [hv_ae u₀, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
      hu₀] with x hx hz hge
    rw [hx, hz, Pi.zero_apply]; exact max_eq_right (sub_nonpos.mpr hge)
  have hrhs_ge : 0 ≤ ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (v s)⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae <| (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right ht.2) hh).mono fun s hs ↦ ?_
    change 0 ≤ ⟪h s, W1p.value (v s)⟫_ℝ; rw [L2.inner_def]
    refine integral_nonneg_of_ae <| (hs.and (hv_ae (u s))).mono fun x ⟨hsx, hvx⟩ ↦ ?_
    change 0 ≤ ⟪(h s : E → ℝ) x, (W1p.value (v s) : E → ℝ) x⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial, hvx]; dsimp only
    by_cases hlt : (W1p.value (u s) : E → ℝ) x < c
    · exact mul_nonneg (le_max_right _ _) (hsx hlt)
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt)), zero_mul]
  have hen := linearNeumannParabolic_const_sub_posPart_energy_identity hT c hsol ht
  rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub] at hen
  have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
  have hvt0 : W1p.value (v t) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖W1p.value (v t)‖]
  have hv_zero : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
  refine ⟨W1p.ext_value (hvt0.trans hv_zero.symm), ?_⟩
  filter_upwards [hv_ae (u t), hvt0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx hz
  have hmax0 : max (c - (W1p.value (u t) : E → ℝ) x) 0 = 0 := hx.symm.trans hz
  linarith [le_max_left (c - (W1p.value (u t) : E → ℝ) x) 0]

/-- **Gradient energy identity for arbitrary strong-in-time linear Neumann parabolic solutions.**
On a smooth bounded domain `Ω ⊂ ℝ^N` (`1 ≤ N`) with `T > 0`, `κ > 0`, and `h ∈ L²(0, T; L²(Ω))`,
every solution `IsLinearNeumannParabolicSolution Ω T κ u₀ h u u'` satisfies
`κ ∫₀ᵗ ‖u'(s)‖² ds + (1 / 2) ‖∇u(t)‖² = (1 / 2) ‖∇u₀‖² + ∫₀ᵗ ⟪h(s), u'(s)⟫ ds` on `[0, T]`. -/
theorem linearNeumannParabolic_gradient_energy_identity {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {u₀ : W1p volume Ω 2}
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T)))
    {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u') {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
      (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ := by
  obtain ⟨v, v', _, henergy, huniq⟩ :=
    existsUnique_linearNeumannParabolic_H1H_C0V hN hΩ hT hκ u₀ hh
  obtain ⟨hu_eq, hu'_ae⟩ := huniq u u' hsol
  have hu'_t := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hu'_ae
  have h1 : ∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2 = ∫ s in (0 : ℝ)..t, ‖v' s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu'_t.mono fun s hs ↦ by dsimp only; rw [hs])
  have h2 : ∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪h s, v' s⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hu'_t.mono fun s hs ↦ by dsimp only; rw [hs])
  rw [h1, h2, hu_eq ht]; exact henergy t ht

end StampacchiaParabolic

/-! ### Variational bridge into `BochnerW1p` and `IsWeakNeumannHeatSolution` -/

section WeakHeatBridge

/-- Canonical lift of a strong-in-time parabolic trajectory `u, u'` on `[0, T]` (`T > 0`) into
`BochnerW1p T 2 (L²(Ω))` and `L²(0, T; W^{1,2}(Ω))`, with initial trace `W1p.value u₀`. -/
theorem exists_bochnerW1p_of_isLinearNeumannParabolicSolution {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T κ : ℝ} (hT : 0 < T)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u') :
    ∃ (U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set E))))
      (uH1 : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
      bochnerW1pHasTraceZero U_tm (W1p.value u₀) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pValue U_tm t = W1p.value (u t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pDeriv U_tm t = u' t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), uH1 t = u t) := by
  have := isFiniteMeasure_restrict_Ioo_compact 0 T
  let H := Lp ℝ 2 (volume.restrict (Ω : Set E))
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, _⟩
  have hval_cont : ContinuousOn (fun t ↦ W1p.value (u t)) (Icc 0 T) :=
    (W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn hu_cont
  have hval_mem : MemLp (fun t ↦ W1p.value (u t)) 2 ν :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hu_mem : MemLp u 2 ν :=
    hu_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let smulR : H →L[ℝ] (ℝ →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight v
        map_add' := fun x y ↦ ContinuousLinearMap.ext fun r ↦ by simp [smul_add]
        map_smul' := fun c x ↦ ContinuousLinearMap.ext fun r ↦ by simp [smul_comm r c x] }
      1 (fun v ↦ by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun r ↦ by
          simp [norm_smul, mul_comm])
  let U_val : Lp H 2 ν := hval_mem.toLp (fun t ↦ W1p.value (u t))
  have hsmul_mem : MemLp (fun t ↦ smulR (u' t)) 2 ν := smulR.comp_memLp' hu'_mem
  let U_der : Lp (ℝ →L[ℝ] H) 2 ν := hsmul_mem.toLp (fun t ↦ smulR (u' t))
  have hwd_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) u' 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (W1p.value u₀)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hu'_mem.integrable one_le_two)))
      |>.congr_ae_deriv (.of_forall fun t ↦ zero_add (u' t))
  have hwd_f_prim : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) (fun t ↦ smulR (u' t)) :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun r ↦ by
      have hr := (hwd_prim.smul_direction r).congr_ae_deriv (.of_forall fun _ ↦ rfl)
      rwa [smul_eq_mul, mul_one] at hr
  have hwd_f : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ W1p.value (u t)) (fun t ↦ smulR (u' t)) :=
    hwd_f_prim.congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hu_ftc t (Ioo_subset_Icc_self ht)).symm
  have hwd_U : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp H 2 ν)) U_val) U_der :=
    (hwd_f.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv hsmul_mem.coeFn_toLp.symm
  let U_tm : BochnerW1p T 2 H := bochnerW1pMk U_val U_der hwd_U
  have hUtm_val : ∀ᵐ t ∂ν, bochnerW1pValue U_tm t = W1p.value (u t) := by
    rw [bochnerW1pValue_mk]; exact hval_mem.coeFn_toLp
  have hUtm_der : ∀ᵐ t ∂ν, bochnerW1pDeriv U_tm t = u' t := by
    rw [bochnerW1pDeriv_mk]
    filter_upwards [(ContinuousLinearMap.apply ℝ H (1 : ℝ)).coeFn_compLpL U_der,
      hsmul_mem.coeFn_toLp] with t h1 h2
    rw [h1, ContinuousLinearMap.apply_apply]
    change (U_der t) 1 = u' t; rw [h2]; exact one_smul ℝ (u' t)
  exact ⟨U_tm, hu_mem.toLp u, bochnerW1pHasTraceZero_iff.mpr
    ⟨hT, fun t ↦ W1p.value (u t), hval_cont, hUtm_val, congrArg W1p.value hu0⟩,
    hUtm_val, hUtm_der, hu_mem.coeFn_toLp⟩

/-- Piecewise-constant time-step approximants `fn n` on `Q_T` for a curve `v : ℝ → L²(Ω)`. -/
private lemma memLp_parabolicCylinder_stepApprox {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) (T : ℝ)
    (v : ℝ → Lp ℝ 2 (volume.restrict Ω)) (n : ℕ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        if Nat.floor ((z.2 / T) * (n + 1 : ℝ)) = k then
          (v (((k : ℝ) / (n + 1 : ℝ)) * T) : _ → ℝ) z.1
        else 0) 2 (parabolicCylinderMeasure Ω T) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_restrict_Ioo_compact 0 T
  refine memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦ ?_
  let E_k : Set ℝ := {t | Nat.floor ((t / T) * (n + 1 : ℝ)) = k}
  have hEk : MeasurableSet E_k :=
    (((measurable_id.div_const T).mul_const _).nat_floor) (MeasurableSet.singleton k)
  let vk := v (((k : ℝ) / (n + 1 : ℝ)) * T)
  have hprod_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      (if z.2 ∈ E_k then (1 : ℝ) else 0) * (vk : _ → ℝ) z.1) (parabolicCylinderMeasure Ω T) := by
    rw [parabolicCylinderMeasure_def]
    exact ((measurable_const.ite (hEk.preimage measurable_snd) measurable_const)
      |>.aestronglyMeasurable).mul ((Lp.aestronglyMeasurable vk).comp_fst)
  have hdom : MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ |(vk : _ → ℝ) z.1|) 2
      (parabolicCylinderMeasure Ω T) := by
    let μ := volume.restrict Ω
    let ν := volume.restrict (Ioo (0 : ℝ) T)
    have hvk_sq : Integrable (fun x ↦ ‖(vk : _ → ℝ) x‖ ^ 2) μ :=
      (Lp.memLp vk).integrable_norm_pow two_ne_zero
    have hvk_meas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ |(vk : _ → ℝ) z.1|) (μ.prod ν) :=
      (Lp.aestronglyMeasurable vk).norm.comp_fst
    rw [parabolicCylinderMeasure_def, memLp_two_iff_integrable_sq_norm hvk_meas]
    have hmeas_sq : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ ‖(vk : _ → ℝ) z.1‖ ^ 2) (μ.prod ν) :=
      ((Lp.aestronglyMeasurable vk).norm.pow 2).comp_fst
    refine ((integrable_prod_iff hmeas_sq).mpr
      ⟨.of_forall fun x ↦ integrable_const (‖(vk : _ → ℝ) x‖ ^ 2), ?_⟩).congr
      (.of_forall fun z ↦ by dsimp only; rw [Real.norm_of_nonneg (abs_nonneg _), sq_abs,
        Real.norm_eq_abs, sq_abs])
    refine (hvk_sq.const_mul (ν.real univ)).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), integral_const, smul_eq_mul]
  refine (hdom.mono' hprod_meas (.of_forall fun z ↦ ?_)).ae_eq (.of_forall fun z ↦ ?_)
  · by_cases hz : z.2 ∈ E_k <;> simp [hz]
  · by_cases hz : z.2 ∈ E_k
    · have hzk : Nat.floor ((z.2 / T) * (n + 1 : ℝ)) = k := hz
      simp [hz, hzk, vk]
    · have hzk : Nat.floor ((z.2 / T) * (n + 1 : ℝ)) ≠ k := hz
      simp [hz, hzk]

/-- Properties of the uniform time-grid map `stepT n t = (⌊(t / T)(n + 1)⌋ / (n + 1)) T`. -/
private lemma stepT_mem_and_dist {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (((Nat.floor ((t / T) * (n + 1 : ℝ)) : ℝ) / (n + 1 : ℝ)) * T) ∈ Icc 0 T ∧
    |(((Nat.floor ((t / T) * (n + 1 : ℝ)) : ℝ) / (n + 1 : ℝ)) * T) - t| ≤ T / (n + 1 : ℝ) := by
  set s := ((Nat.floor ((t / T) * (n + 1 : ℝ)) : ℝ) / (n + 1 : ℝ)) * T
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have ht0 : 0 < t := ht.1
  have hle : s ≤ t := by
    calc ((Nat.floor ((t / T) * (n + 1 : ℝ)) : ℝ) / (n + 1 : ℝ)) * T
        ≤ (((t / T) * (n + 1 : ℝ)) / (n + 1 : ℝ)) * T := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = t := by field_simp [hT.ne', hn.ne']
  refine ⟨⟨by positivity, hle.trans ht.2.le⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h2 := (Nat.lt_floor_add_one ((t / T) * (n + 1 : ℝ))).le
    have h3 : t - T / (n + 1 : ℝ) = (((t / T) * (n + 1 : ℝ) - 1) / (n + 1 : ℝ)) * T := by
      field_simp [hT.ne', hn.ne']
    have h4 : (((t / T) * (n + 1 : ℝ) - 1) / (n + 1 : ℝ)) * T ≤ s :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hn.le) hT.le
    linarith
  · linarith [show 0 ≤ T / (n + 1 : ℝ) by positivity]

/-- Construction of a joint `L²(Q_T)` space-time cylinder representative for any continuous
trajectory `v : [0, T] → L²(Ω)` on a bounded spatial set `Ω`. -/
private lemma exists_memLp_parabolicCylinder_of_continuousOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T)
    {v : ℝ → Lp ℝ 2 (volume.restrict Ω)} (hv : ContinuousOn v (Icc 0 T)) :
    ∃ u_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      MemLp u_cyl 2 (parabolicCylinderMeasure Ω T) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (v t : _ → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u_cyl (x, t) := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ T
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_restrict_Ioo_compact 0 T
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let Q := parabolicCylinderMeasure Ω T
  let stepT : ℕ → ℝ → ℝ := fun n t ↦
    ((Nat.floor ((t / T) * (n + 1 : ℝ)) : ℝ) / (n + 1 : ℝ)) * T
  let fn : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun n z ↦
    ∑ k ∈ Finset.range (n + 1),
      if Nat.floor ((z.2 / T) * (n + 1 : ℝ)) = k then
        (v (((k : ℝ) / (n + 1 : ℝ)) * T) : _ → ℝ) z.1 else 0
  have hfn_eq : ∀ n, ∀ t ∈ Ioo 0 T, ∀ x, fn n (x, t) = (v (stepT n t) : _ → ℝ) x :=
    fun n t ht x ↦ by
      have ht0 : 0 < t := ht.1
      have hlt : (t / T) * (n + 1 : ℝ) < (n + 1 : ℕ) := by
        push_cast
        exact (mul_lt_mul_of_pos_right ((div_lt_one hT).mpr ht.2) (by positivity)).trans_eq
          (one_mul _)
      have hmem : Nat.floor ((t / T) * (n + 1 : ℝ)) ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr ((Nat.floor_lt (by positivity)).mpr hlt)
      dsimp only [fn, stepT]; rw [Finset.sum_ite_eq, ite_eq_left hmem]
  have hfn_mem : ∀ n, MemLp (fn n) 2 Q := memLp_parabolicCylinder_stepApprox hΩ T v
  have hunif : UniformContinuousOn v (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hv
  let Fn : ℕ → Lp ℝ 2 Q := fun n ↦ (hfn_mem n).toLp (fn n)
  have hcauchy : CauchySeq Fn := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hunif
      (ε / (Real.sqrt T + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * T / δ)
    refine ⟨N₀, fun n hn m hm ↦ ?_⟩
    have hslice_dist : ∀ t ∈ Ioo 0 T, ‖v (stepT n t) - v (stepT m t)‖ < ε / (Real.sqrt T + 1) :=
      fun t ht ↦ by
        obtain ⟨hmn, hdn0⟩ := stepT_mem_and_dist hT n ht
        obtain ⟨hmm, hdm0⟩ := stepT_mem_and_dist hT m ht
        change stepT n t ∈ Icc 0 T at hmn
        change |stepT n t - t| ≤ T / (n + 1 : ℝ) at hdn0
        change stepT m t ∈ Icc 0 T at hmm
        change |stepT m t - t| ≤ T / (m + 1 : ℝ) at hdm0
        rw [← dist_eq_norm]
        refine hδ_u (stepT n t) hmn (stepT m t) hmm ?_
        have hdn : T / (n + 1 : ℝ) < δ / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have : 2 * T / δ < (n + 1 : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
          linarith [(div_lt_iff₀ hδ).mp this]
        have hdm : T / (m + 1 : ℝ) < δ / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have : 2 * T / δ < (m + 1 : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_of_le hm)
          linarith [(div_lt_iff₀ hδ).mp this]
        rw [Real.dist_eq]
        rw [abs_sub_comm (stepT m t) t] at hdm0
        linarith [abs_sub_le (stepT n t) t (stepT m t)]
    rw [dist_eq_norm]
    have hsq : ‖Fn n - Fn m‖ ^ 2 ≤ (ε / (Real.sqrt T + 1)) ^ 2 * T := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (Fn n - Fn m), integral_congr_ae
        ((Lp.coeFn_sub (Fn n) (Fn m)).and ((hfn_mem n).coeFn_toLp.and (hfn_mem m).coeFn_toLp)
          |>.mono fun z ⟨hs, h1, h2⟩ ↦ by rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs])]
      have hint_diff : Integrable (fun z ↦ (fn n z - fn m z) ^ 2) Q :=
        ((hfn_mem n).sub (hfn_mem m)).integrable_sq
      dsimp only [Q] at hint_diff ⊢
      rw [parabolicCylinderMeasure_def] at hint_diff ⊢; rw [integral_prod_symm _ hint_diff]
      have hsec : ∀ t ∈ Ioo 0 T, ∫ x, (fn n (x, t) - fn m (x, t)) ^ 2 ∂μ ≤
          (ε / (Real.sqrt T + 1)) ^ 2 := fun t ht ↦ by
        have heq_t : ∫ x, (fn n (x, t) - fn m (x, t)) ^ 2 ∂μ =
            ‖v (stepT n t) - v (stepT m t)‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (v (stepT n t) - v (stepT m t))]
          exact integral_congr_ae ((Lp.coeFn_sub (v (stepT n t)) (v (stepT m t))).mono fun x hx ↦ by
            dsimp only
            rw [hfn_eq n t ht x, hfn_eq m t ht x, hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs])
        rw [heq_t]; exact pow_le_pow_left₀ (norm_nonneg _) (hslice_dist t ht).le 2
      calc ∫ t, (∫ x, (fn n (x, t) - fn m (x, t)) ^ 2 ∂μ) ∂ν
          ≤ ∫ _, (ε / (Real.sqrt T + 1)) ^ 2 ∂ν :=
            integral_mono_ae hint_diff.integral_prod_right (integrable_const _)
              ((ae_restrict_mem measurableSet_Ioo).mono hsec)
        _ = (ε / (Real.sqrt T + 1)) ^ 2 * T := by
            rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm]
    have h2 : (ε / (Real.sqrt T + 1)) * Real.sqrt T < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg T]
    have hlt_sq : (ε / (Real.sqrt T + 1)) ^ 2 * T < ε ^ 2 := by
      calc (ε / (Real.sqrt T + 1)) ^ 2 * T = ((ε / (Real.sqrt T + 1)) * Real.sqrt T) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hT.le]
        _ < ε ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    nlinarith [norm_nonneg (Fn n - Fn m)]
  obtain ⟨U_cyl, hU_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨U_cyl, Lp.memLp U_cyl, ?_⟩
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_lim).exists_seq_tendsto_ae
  have hconv_Q : ∀ᵐ z ∂Q, Tendsto (fun k ↦ fn (ns k) z) atTop (𝓝 (U_cyl z)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun n ↦ (hfn_mem n).coeFn_toLp] with z hz hfnz
    exact hz.congr fun k ↦ hfnz (ns k)
  have hslice_ae : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Tendsto (fun k ↦ fn (ns k) (x, t)) atTop (𝓝 (U_cyl (x, t))) :=
    Measure.ae_ae_of_ae_prod <|
      (measurePreserving_swap_parabolicCylinderMeasure Ω T).quasiMeasurePreserving.ae hconv_Q
  filter_upwards [hslice_ae, ae_restrict_mem measurableSet_Ioo] with t ht_ae ht_mem
  have hstep_tend : Tendsto (fun k ↦ stepT (ns k) t) atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (T / ε)
    refine ⟨M, fun k hk ↦ ?_⟩
    have hnk : (M : ℝ) ≤ ns k := Nat.cast_le.mpr (hk.trans (hns.id_le k))
    rw [Real.dist_eq]; refine (stepT_mem_and_dist hT (ns k) ht_mem).2.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hε).mp hM
    have h2 : (M : ℝ) * ε < (ns k + 1 : ℝ) * ε := mul_lt_mul_of_pos_right (by linarith) hε
    linarith
  have hv_tend : Tendsto (fun k ↦ v (stepT (ns k) t)) atTop (𝓝 (v t)) :=
    (hv.continuousWithinAt (Ioo_subset_Icc_self ht_mem)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstep_tend
        (.of_forall fun k ↦ (stepT_mem_and_dist hT (ns k) ht_mem).1))
  obtain ⟨ms, hms, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_tend).exists_seq_tendsto_ae
  filter_upwards [ht_ae, hms_ae] with x hx1 hx2
  exact tendsto_nhds_unique
    (hx2.congr fun j ↦ (hfn_eq (ns (ms j)) t ht_mem x).symm) (hx1.comp hms.tendsto_atTop)

/-- Slicewise `C¹(ℝ^N)` test-function identity for a strong-in-time linear Neumann parabolic
solution on a bounded open set `Ω`. -/
private lemma slice_test_of_isLinearNeumannParabolicSolution {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T κ : ℝ}
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u')
    {U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {uH1 : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {f_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hUtm_der : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pDeriv U_tm t = u' t)
    (huH1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), uH1 t = u t)
    (hf_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (h t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ f_cyl (x, t))
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      κ * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        (bochnerW1pDeriv U_tm t : _ → ℝ) x * ψ x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          inner ℝ (W1p.gradient (uH1 t) x) (gradient ψ x)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f_cyl (x, t) * ψ x := by
  obtain ⟨vψ, hvψ_val, hvψ_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω) (p := 2)
      isOpen_univ hψ.contDiffOn hΩ.isCompact_closure subset_closure (subset_univ _)
  filter_upwards [(isLinearNeumannParabolicSolution_iff.mp hsol).2.2.2.2, hUtm_der, huH1, hf_slice]
    with t hpde hder hu1 hfs
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (bochnerW1pDeriv U_tm t : _ → ℝ) x * ψ x = ⟪u' t, W1p.value vψ⟫_ℝ := by
    rw [hder, L2.inner_def]
    exact integral_congr_ae (hvψ_val.mono fun x hx ↦ by
      change (u' t : _ → ℝ) x * ψ x = ⟪(u' t : _ → ℝ) x, W1p.value vψ x⟫_ℝ
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (W1p.gradient (uH1 t) x) (gradient ψ x) =
      ⟪W1p.gradient (u t), W1p.gradient vψ⟫_ℝ := by
    rw [hu1, L2.inner_def]
    exact integral_congr_ae (hvψ_grad.mono fun x hx ↦ by
      change inner ℝ (W1p.gradient (u t) x) (gradient ψ x) =
        inner ℝ (W1p.gradient (u t) x) (W1p.gradient vψ x)
      rw [hx])
  have h3 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f_cyl (x, t) * ψ x =
      ⟪h t, W1p.value vψ⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hfs.and hvψ_val).mono fun x ⟨hfx, hvx⟩ ↦ by
      change f_cyl (x, t) * ψ x = ⟪(h t : _ → ℝ) x, W1p.value vψ x⟫_ℝ
      rw [hfx, hvx, RCLike.inner_apply, conj_trivial, mul_comm])
  rw [h1, h2, h3]; exact hpde vψ

/-- **Bridge from `IsLinearNeumannParabolicSolution` to `IsWeakNeumannHeatSolution`** given
explicit space-time cylinder representatives `f_cyl` and `u_cyl` (`T > 0`, `κ > 0`). -/
theorem isWeakNeumannHeatSolution_of_isLinearNeumannParabolicSolution {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u')
    {f_cyl u_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hu_l2 : MemLp u_cyl 2 (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hf_l1 : Integrable f_cyl (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hf_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (h t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ f_cyl (x, t))
    (hu_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (W1p.value (u t) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ u_cyl (x, t))
    (huH1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), uH1 t = u t) :
    IsWeakNeumannHeatSolution Ω T κ (W1p.value u₀ : EuclideanSpace ℝ (Fin N) → ℝ) f_cyl u_cyl
      uH1 := by
  obtain ⟨U_tm, _, htr0, hUtm_val, hUtm_der, _⟩ :=
    exists_bochnerW1p_of_isLinearNeumannParabolicSolution hT hsol
  have hUtm_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pValue U_tm t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ u_cyl (x, t) := by
    filter_upwards [hUtm_val, hu_slice] with t h1 h2
    rw [h1]; exact h2
  have huH1_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ u_cyl (x, t) := by
    filter_upwards [huH1, hu_slice] with t h1 h2
    rw [h1]; exact h2
  have hslice := slice_test_of_isLinearNeumannParabolicSolution hΩ hsol hUtm_der huH1 hf_slice
  exact @isWeakNeumannHeatSolution_of_bochnerH1 N Ω hΩ T κ hκ (W1p.value u₀) f_cyl u_cyl U_tm uH1
    hu_l2 hf_l1 htr0 hUtm_u huH1_u (fun ψ hψ _ ↦ hslice ψ hψ)

/-- **Automatic cylinder lift into `IsWeakNeumannHeatSolution`.** From any strong-in-time solution
`IsLinearNeumannParabolicSolution Ω T κ u₀ h u u'` on a bounded open set `Ω` (`T > 0`, `κ > 0`)
and any integrable space-time representative `f_cyl` of `h`, there exist a space-time
representative `u_cyl ∈ L²(Q_T)` and `uH1 ∈ L²(0, T; W^{1,2}(Ω))` satisfying
`IsWeakNeumannHeatSolution`. -/
theorem exists_isWeakNeumannHeatSolution_of_isLinearNeumannParabolicSolution {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u₀ : W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u')
    {f_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hf_l1 : Integrable f_cyl (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hf_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (h t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ f_cyl (x, t)) :
    ∃ (u_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (uH1 : Lp (W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
      MemLp u_cyl 2 (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (W1p.value (u t) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
          fun x ↦ u_cyl (x, t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), uH1 t = u t) ∧
      IsWeakNeumannHeatSolution Ω T κ (W1p.value u₀ : EuclideanSpace ℝ (Fin N) → ℝ) f_cyl u_cyl
        uH1 := by
  have hval_cont : ContinuousOn (fun t ↦ W1p.value (u t)) (Icc 0 T) :=
    (W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      (isLinearNeumannParabolicSolution_iff.mp hsol).1
  have h1 := exists_memLp_parabolicCylinder_of_continuousOn hΩ hT hval_cont
  have h2 := exists_bochnerW1p_of_isLinearNeumannParabolicSolution hT hsol
  let u_cyl := h1.choose
  have hu_l2 := h1.choose_spec.1
  have hu_slice := h1.choose_spec.2
  let uH1 := h2.choose_spec.choose
  have huH1 := h2.choose_spec.choose_spec.2.2.2
  have hwk := @isWeakNeumannHeatSolution_of_isLinearNeumannParabolicSolution N Ω hΩ T κ hT hκ u₀ h
    u u' hsol f_cyl u_cyl uH1 hu_l2 hf_l1 hf_slice hu_slice huH1
  exact Exists.intro u_cyl (Exists.intro uH1 ⟨hu_l2, hu_slice, huH1, hwk⟩)

end WeakHeatBridge

/-! ### `[Nontrivial]` positive and negative sharpness witnesses -/

section Witnesses

private lemma const_one_lp_ne_zero_ball {N : ℕ}
    [IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))] :
    (Lp.const 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) (1 : ℝ)) ≠ 0 := by
  intro h0
  let Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  have hΩ : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hvol_pos : 0 < volume Ω :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  let c1 : Lp ℝ 2 (volume.restrict Ω) := Lp.const 2 (volume.restrict Ω) (1 : ℝ)
  have hsq : ∫ x, ‖(c1 : _ → ℝ) x‖ ^ 2 ∂volume.restrict Ω = ‖c1‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq c1
  have hint_eq : ∫ _ : EuclideanSpace ℝ (Fin N), (1 : ℝ) ∂volume.restrict Ω =
      ∫ x, ‖(c1 : _ → ℝ) x‖ ^ 2 ∂volume.restrict Ω := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)] with x hx
    dsimp only [c1]; rw [hx, Function.const_apply, norm_one, one_pow]
  have hint : ∫ _ : EuclideanSpace ℝ (Fin N), (1 : ℝ) ∂volume.restrict Ω = 0 := by
    rw [hint_eq, hsq]; dsimp only [c1]; rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] at hint
  exact (ENNReal.toReal_pos hvol_pos.ne' hΩ.measure_lt_top.ne).ne' hint

/-- **Positive nontrivial witness on the 1D Euclidean unit ball.** On
`Ω = Metric.ball (0 : ℝ¹) 1` (`isSmoothBoundedDomain_ball`), the spatially constant linear ramp
`u(t) = W1p.const (1 + t)` solves `IsLinearNeumannParabolicSolution Ω 1 1 (W1p.const 1) 1 u 1`
with `u 1 ≠ u 0` and nonvanishing `W^{1,2}(Ω)` norm. -/
theorem exists_nontrivial_linearNeumannParabolicSolution_ball :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
    ∃ (u₀ : W1p volume Ω 2)
      (h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
      (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
      IsLinearNeumannParabolicSolution Ω 1 1 u₀ h u u' ∧ u 1 ≠ u 0 ∧ u₀ ≠ 0 := by
  intro Ω
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isSmoothBoundedDomain_ball 0 zero_lt_one
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_restrict_Ioo_compact 0 1
  let c1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := Lp.const 2 _ 1
  have hc1_ne : c1 ≠ 0 := const_one_lp_ne_zero_ball
  let constL : ℝ →L[ℝ] W1p volume Ω 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (W1p.const 1)
  have hconst_eq : ∀ r : ℝ, W1p.const r = constL r := fun r ↦ by
    apply W1p.ext_value
    rw [W1p.value_const, show constL r = r • W1p.const 1 from rfl,
      map_smul, W1p.value_const]
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) r,
      Lp.coeFn_smul r c1,
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)]
      with x h1 h2 h3
    rw [h1, Function.const_apply, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul, mul_one]
  let u : ℝ → W1p volume Ω 2 := fun t ↦ W1p.const (1 + t)
  refine ⟨hΩ, W1p.const 1, fun _ ↦ c1, u, fun _ ↦ c1, ?_, ?_, ?_⟩
  · refine isLinearNeumannParabolicSolution_iff.mpr
      ⟨(constL.continuous.comp (continuous_const.add continuous_id)).continuousOn.congr
        fun t _ ↦ hconst_eq (1 + t), by simp [u], memLp_const c1, fun t _ ↦ ?_,
      .of_forall fun _ _ ↦ by simp only [u, W1p.gradient_const, inner_zero_left, add_zero, one_mul]⟩
    rw [W1p.value_const, W1p.value_const, intervalIntegral.integral_const, sub_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (1 + t),
      Lp.coeFn_add c1 (t • c1), Lp.coeFn_smul t c1,
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)]
      with x h1 h2 h3 h4
    rw [h1, Function.const_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Function.const_apply,
      smul_eq_mul, mul_one]
  · intro heq
    have hv := congrArg W1p.value heq
    simp only [u, add_zero, W1p.value_const] at hv
    have hc1_eq : (Lp.const 2 (volume.restrict ↑Ω) ((1 : ℝ) + 1) - c1 : Lp ℝ 2 _) = c1 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (Lp.const 2 _ ((1 : ℝ) + 1)) c1,
        Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) ((1 : ℝ) + 1),
        Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)]
        with x h1 h2 h3
      dsimp only [c1] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, h3, Function.const_apply, Function.const_apply]; ring
    exact hc1_ne (hc1_eq.symm.trans (sub_eq_zero.mpr hv))
  · intro h0
    have hv := congrArg W1p.value h0
    rw [W1p.value_const, map_zero] at hv
    exact hc1_ne hv

/-- **Negative witness (initial-value mismatch).** Perturbing the initial datum `u₀` while keeping
the homogeneous stationary trajectory `u ≡ 0` violates `IsLinearNeumannParabolicSolution`. -/
theorem exists_not_isLinearNeumannParabolicSolution_of_initial_mismatch :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u₀ : W1p volume Ω 2,
      u₀ ≠ 0 ∧ ¬ IsLinearNeumannParabolicSolution Ω 1 1 u₀ 0 0 0 := by
  intro Ω
  obtain ⟨_, u₀, _, _, _, _, _, hu₀_ne⟩ := exists_nontrivial_linearNeumannParabolicSolution_ball
  exact ⟨u₀, hu₀_ne, fun hsol ↦ hu₀_ne (isLinearNeumannParabolicSolution_iff.mp hsol).2.1.symm⟩

/-- **Sharpness witness (non-uniqueness without matching initial data).** On the 1D Euclidean unit
ball, there exist two distinct stationary trajectories `u₁ ≠ u₂` solving the homogeneous Neumann
parabolic equation `⟪u'(t), v⟫ + ⟪∇u(t), ∇v⟫ = 0` with `u' = 0`, differing only at `t = 0`. -/
theorem exists_nonunique_without_initial_condition_ball :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u₁ u₂ : ℝ → W1p volume Ω 2,
      u₁ 0 ≠ u₂ 0 ∧
      IsLinearNeumannParabolicSolution Ω 1 1 (u₁ 0) 0 u₁ 0 ∧
      IsLinearNeumannParabolicSolution Ω 1 1 (u₂ 0) 0 u₂ 0 := by
  intro Ω
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isSmoothBoundedDomain_ball 0 zero_lt_one
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_restrict_Ioo_compact 0 1
  let u₀ : W1p volume Ω 2 := W1p.const 1
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hv := congrArg W1p.value h0
    rw [W1p.value_const, map_zero] at hv
    exact const_one_lp_ne_zero_ball hv
  refine ⟨fun _ ↦ u₀, fun _ ↦ 0, hu₀_ne,
    isLinearNeumannParabolicSolution_iff.mpr
      ⟨continuousOn_const, rfl, MemLp.zero, fun _ _ ↦ by simp, .of_forall fun _ _ ↦ by simp [u₀]⟩,
    isLinearNeumannParabolicSolution_iff.mpr
      ⟨continuousOn_const, rfl, MemLp.zero, fun _ _ ↦ by simp, .of_forall fun _ _ ↦ ?_⟩⟩
  have hg0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := map_zero _
  simp [hg0]

end Witnesses

end TauCeti.PDE
