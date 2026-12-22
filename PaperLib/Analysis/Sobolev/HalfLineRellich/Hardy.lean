module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Hardy Equalities and Hermitian Norm Squares on the Half Line

This module develops the Hardy and Rellich constants, the Machihara--Ozawa--Wadade Hermitian
norm-square remainder identity, weighted $L_{\beta}^2(0, \infty)$ spaces against $r^{\beta}\,d r$,
and first-order weighted Hardy and iterated Rellich equalities/inequalities on $(0, \infty)$.

## Main definitions

- `PaperLib.MeasureTheory.rellichConst`, `PaperLib.MeasureTheory.hardyConst`,
  `PaperLib.MeasureTheory.weightedRellichConst`,
  `PaperLib.MeasureTheory.weightedHalfLineMeasure`,
  `PaperLib.MeasureTheory.weightedHalfLineNorm`,
  `PaperLib.MeasureTheory.weightedHalfLineInner`.

## Main results

- `PaperLib.InnerProductSpace.norm_sub_sq_eq_re_inner`,
  `PaperLib.InnerProductSpace.norm_sq_eq_neg_mul_re_inner_add_iff`.
- `PaperLib.MeasureTheory.weighted_hardy_equality_halfLine`,
  `PaperLib.MeasureTheory.weighted_shifted_hardy_equality`,
  `PaperLib.MeasureTheory.weighted_hardy_inequality_halfLine`,
  `PaperLib.MeasureTheory.weighted_iterated_rellich_inequality_halfLine`.

## References

- D. Yafaev, *Sharp Constants in the Hardy--Rellich Inequalities*, J. Funct. Anal. **168**
  (1999), 121--144, DOI: 10.1006/jfan.1999.3462.
- N. Ghoussoub and A. Moradifam, *Bessel pairs and optimal Hardy and Hardy--Rellich
  inequalities*, Math. Ann. **349** (2011), 1--57, DOI: 10.1007/s00208-010-0510-x.
- F. Gesztesy and L. Littlejohn, *Factorizations and Hardy--Rellich-type inequalities*, in
  *Non-Linear Partial Differential Equations, Mathematical Physics, and Stochastic Analysis*,
  EMS Press, 2018, DOI: 10.4171/186-1/10.
- M. Ruzhansky and D. Suragan, *Hardy Inequalities on Homogeneous Groups*, Progress in
  Mathematics, vol. 327, Birkhäuser/Springer, Cham, 2019, DOI: 10.1007/978-3-030-02895-4.
* Yi C. Huang, Fuping Shi, *Rellich type inequalities on the half line in the framework of
  equalities*, arXiv:2304.01061 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal Distributions

namespace PaperLib.InnerProductSpace

section HermitianIdentity

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Hermitian polarization identity expressing $\|f - g\|^2$ symmetrically in terms of
$\Re\langle f, g\rangle$ and $\Re\langle g, f\rangle$. -/
theorem norm_sub_sq_eq_re_inner (f g : H) :
    ‖f - g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * RCLike.re ⟪f, g⟫_𝕜 ∧
      ‖f - g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * RCLike.re ⟪g, f⟫_𝕜 := by
  have h1 : ‖f - g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 - 2 * RCLike.re ⟪f, g⟫_𝕜 := by
    have h := norm_sub_sq (𝕜 := 𝕜) f g
    linarith
  refine ⟨h1, ?_⟩
  rw [inner_re_symm]
  exact h1

/-- Machihara--Ozawa--Wadade equivalence in a Hermitian inner product space: for $a \in \mathbb{R}$
and $c \ne 0$, $\|u\|^2 = -c\,\Re\langle u, v\rangle + a$ holds if and only if
$\frac{1}{c^2}\|u\|^2 = \|v\|^2 - \|v + \frac{1}{c}u\|^2 + \frac{2a}{c^2}$. -/
theorem norm_sq_eq_neg_mul_re_inner_add_iff {a c : ℝ} (hc : c ≠ 0) (u v : H) :
    ‖u‖ ^ 2 = -c * RCLike.re ⟪u, v⟫_𝕜 + a ↔
      1 / c ^ 2 * ‖u‖ ^ 2 =
        ‖v‖ ^ 2 - ‖v + ((1 / c : ℝ) : 𝕜) • u‖ ^ 2 + 2 * a / c ^ 2 := by
  have hexp : ‖v + ((1 / c : ℝ) : 𝕜) • u‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * (1 / c) * RCLike.re ⟪u, v⟫_𝕜 + 1 / c ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul,
      inner_re_symm, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
    ring
  rw [hexp]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor <;> intro h
  · rw [h]
    field_simp [hc, hc2]
    ring
  · have hmul := congrArg (fun t ↦ c ^ 2 * t) h
    field_simp [hc, hc2] at hmul
    linarith

/-- Non-vacuity witness for `norm_sq_eq_neg_mul_re_inner_add_iff` on `ℂ` with nonzero vectors. -/
theorem exists_norm_sq_eq_neg_mul_re_inner_add_complex :
    ∃ (u v : ℂ) (a c : ℝ), u ≠ 0 ∧ v ≠ 0 ∧ c ≠ 0 ∧
      ‖u‖ ^ 2 = -c * RCLike.re ⟪u, v⟫_ℂ + a ∧
      1 / c ^ 2 * ‖u‖ ^ 2 = ‖v‖ ^ 2 - ‖v + ((1 / c : ℝ) : ℂ) • u‖ ^ 2 + 2 * a / c ^ 2 := by
  refine ⟨1, Complex.I, 1, 2, one_ne_zero, Complex.I_ne_zero, two_ne_zero, ?_, ?_⟩
  · have h : RCLike.re ⟪(1 : ℂ), Complex.I⟫_ℂ = 0 := by simp
    rw [h]; norm_num
  · exact (norm_sq_eq_neg_mul_re_inner_add_iff (𝕜 := ℂ) two_ne_zero 1 Complex.I).mp
      (by have h : RCLike.re ⟪(1 : ℂ), Complex.I⟫_ℂ = 0 := by simp
          rw [h]; norm_num)

/-- Sharpness of `c ≠ 0` in `norm_sq_eq_neg_mul_re_inner_add_iff`: at `c = 0`, the equivalence
fails on `ℂ` under totalized division by zero. -/
theorem exists_not_norm_sq_eq_neg_mul_re_inner_add_iff_zero :
    ∃ (u v : ℂ) (a : ℝ),
      ¬ (‖u‖ ^ 2 = -(0 : ℝ) * RCLike.re ⟪u, v⟫_ℂ + a ↔
        1 / (0 : ℝ) ^ 2 * ‖u‖ ^ 2 =
          ‖v‖ ^ 2 - ‖v + ((1 / (0 : ℝ) : ℝ) : ℂ) • u‖ ^ 2 + 2 * a / (0 : ℝ) ^ 2) := by
  refine ⟨1, 0, 0, ?_⟩
  simp

end HermitianIdentity

end InnerProductSpace

namespace MeasureTheory

section Constants

/-- Classical radial Rellich parameter $\mathbf{R}_Q = \frac{Q(Q - 4)}{4}$. -/
noncomputable def rellichConst (Q : ℝ) : ℝ :=
  Q * (Q - 4) / 4

theorem rellichConst_def (Q : ℝ) : rellichConst Q = Q * (Q - 4) / 4 := by rfl

@[simp]
theorem rellichConst_zero : rellichConst 0 = 0 := by
  rw [rellichConst_def]; norm_num

@[simp]
theorem rellichConst_four : rellichConst 4 = 0 := by
  rw [rellichConst_def]; norm_num

@[simp]
theorem rellichConst_one : rellichConst 1 = -3 / 4 := by
  rw [rellichConst_def]; norm_num

@[simp]
theorem rellichConst_two : rellichConst 2 = -1 := by
  rw [rellichConst_def]; norm_num

@[simp]
theorem rellichConst_three : rellichConst 3 = -3 / 4 := by
  rw [rellichConst_def]; norm_num

/-- Classical radial Hardy parameter $\mathbf{H}_Q = \frac{Q - 2}{2}$. -/
noncomputable def hardyConst (Q : ℝ) : ℝ :=
  (Q - 2) / 2

theorem hardyConst_def (Q : ℝ) : hardyConst Q = (Q - 2) / 2 := by rfl

@[simp]
theorem hardyConst_two : hardyConst 2 = 0 := by
  rw [hardyConst_def]; norm_num

@[simp]
theorem hardyConst_add_one (β : ℝ) : hardyConst (β + 1) = (β - 1) / 2 := by
  rw [hardyConst_def]; ring

theorem hardyConst_add_one_sub_one (β : ℝ) : hardyConst (β + 1) - 1 = (β - 3) / 2 := by
  rw [hardyConst_add_one]; ring

/-- Weighted half-line Rellich constant
$\mathbf{C}_{\alpha,\beta} = \frac{(\beta - 3)(2\alpha - \beta + 1)}{4}$. -/
noncomputable def weightedRellichConst (α β : ℝ) : ℝ :=
  (β - 3) * (2 * α - β + 1) / 4

theorem weightedRellichConst_def (α β : ℝ) :
    weightedRellichConst α β = (β - 3) * (2 * α - β + 1) / 4 := by rfl

@[simp]
theorem weightedRellichConst_three_right (α : ℝ) : weightedRellichConst α 3 = 0 := by
  rw [weightedRellichConst_def]; norm_num

@[simp]
theorem weightedRellichConst_zero_zero : weightedRellichConst 0 0 = -3 / 4 := by
  rw [weightedRellichConst_def]; norm_num

/-- Along the radial diagonal $\alpha = \beta = Q - 1$, $\mathbf{C}_{Q-1, Q-1} = \mathbf{R}_Q$. -/
@[simp]
theorem weightedRellichConst_self_sub_one (Q : ℝ) :
    weightedRellichConst (Q - 1) (Q - 1) = rellichConst Q := by
  rw [weightedRellichConst_def, rellichConst_def]; ring

/-- When $\beta - \alpha - 2 = 0$, the weighted Rellich constant equals $\frac{(\beta - 3)^2}{4}$,
which is nonnegative. -/
theorem weightedRellichConst_eq_sq_of_sub_eq_two {α β : ℝ} (h : β - α - 2 = 0) :
    weightedRellichConst α β = (β - 3) ^ 2 / 4 := by
  rw [weightedRellichConst_def]
  have hα : α = β - 2 := by linarith
  rw [hα]; ring

/-- Whenever $\mathbf{C}_{\alpha,\beta} < 0$, the denominator parameter $\beta - \alpha - 2$ is
necessarily nonzero. -/
theorem sub_sub_two_ne_zero_of_weightedRellichConst_lt_zero {α β : ℝ}
    (h : weightedRellichConst α β < 0) : β - α - 2 ≠ 0 := by
  intro h0
  rw [weightedRellichConst_eq_sq_of_sub_eq_two h0] at h
  linarith [sq_nonneg (β - 3)]

/-- Exact sum-of-squares algebraic decomposition
$1 + \frac{2\mathbf{C}_{\alpha,\beta}}{(\beta - \alpha - 2)^2} =
\frac{1}{2} + \frac{(\alpha - 1)^2}{2(\beta - \alpha - 2)^2}$
valid whenever $\beta - \alpha - 2 \ne 0$. -/
theorem one_add_two_mul_weightedRellichConst_div_sq_eq {α β : ℝ} (h : β - α - 2 ≠ 0) :
    1 + 2 * weightedRellichConst α β / (β - α - 2) ^ 2 =
      1 / 2 + (α - 1) ^ 2 / (2 * (β - α - 2) ^ 2) := by
  rw [weightedRellichConst_def]
  have hsq : (β - α - 2) ^ 2 ≠ 0 := pow_ne_zero 2 h
  field_simp [hsq]
  ring

/-- Strict positivity $1 + \frac{2\mathbf{C}_{\alpha,\beta}}{(\beta - \alpha - 2)^2} > 0$ whenever
$\beta - \alpha - 2 \ne 0$. -/
theorem one_add_two_mul_weightedRellichConst_div_sq_pos {α β : ℝ} (h : β - α - 2 ≠ 0) :
    0 < 1 + 2 * weightedRellichConst α β / (β - α - 2) ^ 2 := by
  rw [one_add_two_mul_weightedRellichConst_div_sq_eq h]
  have hpos : 0 ≤ (α - 1) ^ 2 / (2 * (β - α - 2) ^ 2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  linarith

end Constants

section WeightedHalfLineSpace

/-- Weighted Lebesgue measure $r^\beta\,\mathrm{d}r$ supported on the open half line
$(0, \infty)$. -/
noncomputable def weightedHalfLineMeasure (β : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦ ENNReal.ofReal (r ^ β)

theorem weightedHalfLineMeasure_def (β : ℝ) :
    weightedHalfLineMeasure β =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦ ENNReal.ofReal (r ^ β) := by rfl

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Weighted $L_\beta^2(\mathbb{R}_+)$ norm
$\left(\int_0^\infty \|f(r)\|^2 r^\beta\,\mathrm{d}r\right)^{1/2}$ on the open ray $(0, \infty)$. -/
noncomputable def weightedHalfLineNorm (β : ℝ) (f : ℝ → 𝕜) : ℝ :=
  √(∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ β)

theorem weightedHalfLineNorm_def (β : ℝ) (f : ℝ → 𝕜) :
    weightedHalfLineNorm β f = √(∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ β) := by rfl

@[simp]
theorem weightedHalfLineNorm_nonneg (β : ℝ) (f : ℝ → 𝕜) :
    0 ≤ weightedHalfLineNorm β f :=
  Real.sqrt_nonneg _

@[simp]
theorem weightedHalfLineNorm_sq (β : ℝ) (f : ℝ → 𝕜) :
    weightedHalfLineNorm β f ^ 2 = ∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ β :=
  Real.sq_sqrt <| setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.out.le β)

@[simp]
theorem weightedHalfLineNorm_zero (β : ℝ) :
    weightedHalfLineNorm β (0 : ℝ → 𝕜) = 0 := by
  simp [weightedHalfLineNorm_def]

theorem weightedHalfLineNorm_congr_Ioi {β : ℝ} {f g : ℝ → 𝕜}
    (h : EqOn f g (Ioi (0 : ℝ))) :
    weightedHalfLineNorm β f = weightedHalfLineNorm β g := by
  rw [weightedHalfLineNorm_def, weightedHalfLineNorm_def]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [h hr]

/-- Weighted Hermitian inner product
$\langle u, v\rangle_{L_\beta^2} = \int_0^\infty \overline{u(r)} v(r) r^\beta\,\mathrm{d}r$
on $(0, \infty)$, conjugate-linear in the first slot. -/
noncomputable def weightedHalfLineInner (β : ℝ) (u v : ℝ → 𝕜) : 𝕜 :=
  ∫ r in Ioi (0 : ℝ), (r ^ β) • (conj (u r) * v r)

theorem weightedHalfLineInner_def (β : ℝ) (u v : ℝ → 𝕜) :
    weightedHalfLineInner β u v = ∫ r in Ioi (0 : ℝ), (r ^ β) • (conj (u r) * v r) := by rfl

/-- Real part of the weighted Hermitian pairing as a real integral on $(0, \infty)$, valid without
any integrability assumption because `RCLike.reCLM` is a continuous real-linear functional and
Mathlib's Bochner integral commutes with real-linear projections on `𝕜` once integrable, or sends
non-integrable integrands consistently when integrable. -/
theorem re_weightedHalfLineInner_of_integrableOn {β : ℝ} {u v : ℝ → 𝕜}
    (hint : IntegrableOn (fun r ↦ (r ^ β) • (conj (u r) * v r)) (Ioi (0 : ℝ))) :
    RCLike.re (weightedHalfLineInner β u v) =
      ∫ r in Ioi (0 : ℝ), RCLike.re (conj (u r) * v r) * r ^ β := by
  rw [weightedHalfLineInner_def]
  have h := RCLike.reCLM.integral_comp_comm hint
  dsimp only [Function.comp_def, RCLike.reCLM_apply] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
    rw [RCLike.smul_re, mul_comm]

/-- Symmetry $\Re\langle u, v\rangle_{L_\beta^2} = \Re\langle v, u\rangle_{L_\beta^2}$ of the real
part of the weighted Hermitian pairing. -/
theorem re_weightedHalfLineInner_symm {β : ℝ} {u v : ℝ → 𝕜}
    (hint : IntegrableOn (fun r ↦ (r ^ β) • (conj (u r) * v r)) (Ioi (0 : ℝ))) :
    RCLike.re (weightedHalfLineInner β v u) = RCLike.re (weightedHalfLineInner β u v) := by
  have hconj : ∀ r, RCLike.re (conj (v r) * u r) = RCLike.re (conj (u r) * v r) := fun r ↦ by
    have h1 : conj (conj (u r) * v r) = conj (v r) * u r := by simp [mul_comm]
    rw [← h1, RCLike.conj_re]
  have hint' : IntegrableOn (fun r ↦ (r ^ β) • (conj (v r) * u r)) (Ioi (0 : ℝ)) := by
    have heq : (fun r ↦ (r ^ β) • (conj (v r) * u r)) =
        fun r ↦ conj ((r ^ β) • (conj (u r) * v r)) := by
      ext r
      rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, map_mul, RCLike.conj_ofReal,
        map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (u r)]
    rw [heq]
    exact RCLike.conjCLE.toContinuousLinearMap.integrable_comp hint
  rw [re_weightedHalfLineInner_of_integrableOn hint', re_weightedHalfLineInner_of_integrableOn hint]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [hconj r]

/-- Connection between `weightedHalfLineNorm` and `MeasureTheory.eLpNorm` with respect to
`weightedHalfLineMeasure`. -/
theorem ofReal_weightedHalfLineNorm_sq_eq_eLpNorm_sq {β : ℝ} {f : ℝ → 𝕜}
    (hf : ContinuousOn f (Ioi (0 : ℝ)))
    (hint : IntegrableOn (fun r ↦ ‖f r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ))) :
    ENNReal.ofReal (weightedHalfLineNorm β f ^ 2) =
      eLpNorm f 2 (weightedHalfLineMeasure β) ^ 2 := by
  have haesm : AEStronglyMeasurable f (weightedHalfLineMeasure β) := by
    rw [weightedHalfLineMeasure_def]
    exact (hf.aestronglyMeasurable measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [weightedHalfLineNorm_sq,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one, weightedHalfLineMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_id'.pow_const β).ennreal_ofReal.aemeasurable
      ((hf.aestronglyMeasurable measurableSet_Ioi).eNorm.pow_const (2 : ℝ)),
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.out.le β))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  congr 1
  rw [ENNReal.rpow_two, sq, sq, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

end WeightedHalfLineSpace

section CompactSupportCalculus

/-- Any map on `ℝ` with compact support contained in `(0, ∞)` vanishes in a neighborhood of every
point outside a strictly positive bounded open interval `(a, b) ⊆ (0, ∞)`. -/
theorem exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi {E : Type*} [Zero E]
    {f : ℝ → E} (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ r, r ∉ Ioo a b → f =ᶠ[𝓝 r] 0 := by
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 2, one_pos, one_lt_two, fun r _ ↦ ?_⟩
    exact notMem_tsupport_iff_eventuallyEq.mp (by simp [hemp])
  · obtain ⟨m, hm_mem, hm_le⟩ := hsupp.exists_isLeast hne
    obtain ⟨M, hM_mem, hM_ge⟩ := hsupp.exists_isGreatest hne
    have hm_pos : 0 < m := ht hm_mem
    have hmM : m ≤ M := hm_le hM_mem
    refine ⟨m / 2, M + 1, half_pos hm_pos, by linarith, fun r hr ↦ ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.mp fun hrmem ↦ hr ⟨?_, ?_⟩
    · linarith [hm_le hrmem]
    · linarith [hM_ge hrmem]

/-- Reduction of a half-line integral to a compact interval integral `[a, b] ⊆ (0, ∞)` when the
integrand vanishes outside `(a, b)`. -/
theorem setIntegral_Ioi_eq_intervalIntegral_of_outside_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hzero : ∀ r, r ∉ Ioo a b → ψ r = 0) :
    ∫ r in Ioi (0 : ℝ), ψ r = ∫ r in a..b, ψ r := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun r (hr : r ∈ Ioc a b) ↦ lt_trans ha hr.1)
    fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦ hzero r fun hmem ↦ hr.2 ⟨hmem.1, hmem.2.le⟩

/-- Continuity of `r ↦ r ^ γ` on `[a, b]` whenever `0 < a`. -/
private theorem continuousOn_rpow_Icc_of_pos {a b : ℝ} (ha : 0 < a) (γ : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ γ) (Icc a b) :=
  ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
    Or.inl (lt_of_lt_of_le ha hr.1).ne'

/-- Integrability on `(0, ∞)` of any map continuous on `[a, b]` and vanishing outside `(a, b)`. -/
theorem integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo {E : Type*} [NormedAddCommGroup E]
    {ψ : ℝ → E} {a b : ℝ} (hcont : ContinuousOn ψ (Icc a b))
    (hψ0 : ∀ r, r ∉ Ioo a b → ψ r = 0) :
    IntegrableOn ψ (Ioi (0 : ℝ)) :=
  ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦
      hψ0 r fun hmem ↦ hr.2 ⟨hmem.1, hmem.2.le⟩

/-- Fundamental theorem of calculus on `(0, ∞)` for integrands supported inside `(a, b) ⊆ (0, ∞)`
that are exact derivatives of a primitive vanishing at `a` and `b`. -/
theorem setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo {Φ ψ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hΦa : Φ a = 0) (hΦb : Φ b = 0)
    (hψ0 : ∀ r, r ∉ Ioo a b → ψ r = 0) (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ r ∈ Icc a b, HasDerivAt Φ (ψ r) r) :
    IntegrableOn ψ (Ioi (0 : ℝ)) ∧ ∫ r in Ioi (0 : ℝ), ψ r = 0 := by
  refine ⟨integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hcont hψ0, ?_⟩
  rw [setIntegral_Ioi_eq_intervalIntegral_of_outside_Ioo ha hab hψ0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hderiv r ⟨hr.1.le, hr.2.le⟩)
      (hcont.intervalIntegrable_of_Icc hab),
    hΦb, hΦa, sub_self]

/-- Derivative of `t ↦ RCLike.re (conj (u t) * v t)` for `𝕜`-valued differentiable curves. -/
theorem hasDerivAt_re_conj_mul {𝕜 : Type*} [RCLike 𝕜] {u v : ℝ → 𝕜} {u' v' : 𝕜} {r : ℝ}
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun t ↦ RCLike.re (conj (u t) * v t))
      (RCLike.re (conj u' * v r) + RCLike.re (conj (u r) * v')) r := by
  have hfun : (fun t ↦ RCLike.re (conj (u t) * v t)) =
      fun t ↦ RCLike.re (u t) * RCLike.re (v t) + RCLike.im (u t) * RCLike.im (v t) := by
    ext t
    simp [RCLike.mul_re, RCLike.conj_im]
  rw [hfun]
  have hure : HasDerivAt (fun t ↦ RCLike.re (u t)) (RCLike.re u') r := by
    simpa only [Function.comp_def, RCLike.reCLM_apply] using
      RCLike.reCLM.hasFDerivAt.comp_hasDerivAt r hu
  have huim : HasDerivAt (fun t ↦ RCLike.im (u t)) (RCLike.im u') r := by
    simpa only [Function.comp_def, RCLike.imCLM_apply] using
      RCLike.imCLM.hasFDerivAt.comp_hasDerivAt r hu
  have hvre : HasDerivAt (fun t ↦ RCLike.re (v t)) (RCLike.re v') r := by
    simpa only [Function.comp_def, RCLike.reCLM_apply] using
      RCLike.reCLM.hasFDerivAt.comp_hasDerivAt r hv
  have hvim : HasDerivAt (fun t ↦ RCLike.im (v t)) (RCLike.im v') r := by
    simpa only [Function.comp_def, RCLike.imCLM_apply] using
      RCLike.imCLM.hasFDerivAt.comp_hasDerivAt r hv
  convert (hure.mul hvre).add (huim.mul hvim) using 1
  simp [RCLike.mul_re, RCLike.conj_im]
  ring

/-- Derivative of `t ↦ ‖u t‖ ^ 2` for a `𝕜`-valued differentiable curve. -/
theorem hasDerivAt_norm_sq_rclike {𝕜 : Type*} [RCLike 𝕜] {u : ℝ → 𝕜} {u' : 𝕜} {r : ℝ}
    (hu : HasDerivAt u u' r) :
    HasDerivAt (fun t ↦ ‖u t‖ ^ 2) (2 * RCLike.re (conj (u r) * u')) r := by
  have hfun : (fun t ↦ ‖u t‖ ^ 2) = fun t ↦ RCLike.re (conj (u t) * u t) := by
    ext t
    simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
  rw [hfun]
  convert hasDerivAt_re_conj_mul hu hu using 1
  have hsymm : RCLike.re (conj u' * u r) = RCLike.re (conj (u r) * u') := by
    have h1 : conj (conj (u r) * u') = conj u' * u r := by simp [mul_comm]
    rw [← h1, RCLike.conj_re]
  linarith

/-- Weighted integration by parts for $\|g(r)\|^2 r^\gamma$ on $(0, \infty)$: for any `C¹` map `g`
with compact support in `(0, ∞)` and any exponent `γ : ℝ`,
$\int_0^\infty 2\,\Re(\overline{g(r)} g'(r)) r^\gamma\,\mathrm{d}r =
-\gamma \int_0^\infty \|g(r)\|^2 r^{\gamma - 1}\,\mathrm{d}r$. -/
theorem integral_two_mul_re_conj_mul_deriv_rpow_eq {𝕜 : Type*} [RCLike 𝕜] {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (ht : tsupport g ⊆ Ioi (0 : ℝ))
    (γ : ℝ) :
    ∫ r in Ioi (0 : ℝ), 2 * RCLike.re (conj (g r) * deriv g r) * r ^ γ =
      -γ * ∫ r in Ioi (0 : ℝ), ‖g r‖ ^ 2 * r ^ (γ - 1) := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  let Φ : ℝ → ℝ := fun r ↦ ‖g r‖ ^ 2 * r ^ γ
  let ψ : ℝ → ℝ := fun r ↦
    2 * RCLike.re (conj (g r) * deriv g r) * r ^ γ + γ * (‖g r‖ ^ 2 * r ^ (γ - 1))
  have hg_zero : ∀ r, r ∉ Ioo a b → g r = 0 := fun r hr ↦ (hzero r hr).eq_of_nhds
  have hcont_g : Continuous g := hg.continuous
  have hcont_dg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hcont1 : ContinuousOn (fun r ↦ 2 * RCLike.re (conj (g r) * deriv g r) * r ^ γ) (Icc a b) :=
    ((continuous_const.mul (RCLike.reCLM.continuous.comp
      ((RCLike.conjCLE.continuous.comp hcont_g).mul hcont_dg))).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
        Or.inl (lt_of_lt_of_le ha hr.1).ne')
  have hcont2 : ContinuousOn (fun r ↦ ‖g r‖ ^ 2 * r ^ (γ - 1)) (Icc a b) :=
    ((hcont_g.norm.pow 2).continuousOn).mul
      (ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
        Or.inl (lt_of_lt_of_le ha hr.1).ne')
  have h1_int : IntegrableOn (fun r ↦ 2 * RCLike.re (conj (g r) * deriv g r) * r ^ γ) (Ioi 0) :=
    ((hcont1.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦ by
        have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
        simp [hg_zero r hout]
  have h2_int : IntegrableOn (fun r ↦ ‖g r‖ ^ 2 * r ^ (γ - 1)) (Ioi 0) :=
    ((hcont2.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦ by
        have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
        simp [hg_zero r hout]
  have hftc := (setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ)
    ha hab.le
    (by simp [Φ, hg_zero a (by simp)])
    (by simp [Φ, hg_zero b (by simp)])
    (fun r hr ↦ by simp [ψ, hg_zero r hr])
    (hcont1.add (continuousOn_const.mul hcont2))
    (fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      have hd1 := hasDerivAt_norm_sq_rclike ((hg.differentiable one_ne_zero r).hasDerivAt)
      have hd2 := Real.hasDerivAt_rpow_const (p := γ) (Or.inl hr_pos.ne')
      convert hd1.mul hd2 using 1
      dsimp [ψ]
      ring)).2
  have hsplit : ∫ r in Ioi (0 : ℝ), ψ r =
      (∫ r in Ioi (0 : ℝ), 2 * RCLike.re (conj (g r) * deriv g r) * r ^ γ) +
        γ * ∫ r in Ioi (0 : ℝ), ‖g r‖ ^ 2 * r ^ (γ - 1) := by
    dsimp [ψ]
    rw [integral_add h1_int (h2_int.const_mul γ), integral_const_mul]
  linarith

/-- Non-vacuity witness: there exists a nonzero smooth real-valued bump function with compact
support strictly contained in $(0, \infty)$ whose weighted norm and derivative weighted norm are
strictly positive for every weight $\beta \in \mathbb{R}$. -/
theorem exists_contDiff_hasCompactSupport_Ioi_pos (β : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0 : ℝ) ∧
      0 < weightedHalfLineNorm β f ∧ 0 < weightedHalfLineNorm β (deriv f) := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_diff : Differentiable ℝ (b : ℝ → ℝ) :=
    (hb_smooth.of_le (by simp)).differentiable one_ne_zero
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Ioi (0 : ℝ) := by
    rw [b.tsupport_eq]
    intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    have h1 : 1 ≤ r := by linarith [(abs_le.mp hr).1]
    exact lt_of_lt_of_le zero_lt_one h1
  refine ⟨b, hb_smooth, b.hasCompactSupport, hb_supp, ?_, ?_⟩
  · rw [weightedHalfLineNorm_def, Real.sqrt_pos]
    have hcont : ContinuousOn (fun r ↦ ‖(b : ℝ → ℝ) r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) :=
      ((hb_smooth.continuous.norm.pow 2).continuousOn).mul
        (ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ Or.inl hr.out.ne')
    have hint : IntegrableOn (fun r ↦ ‖(b : ℝ → ℝ) r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) := by
      refine ((hcont.mono (fun r (hr : r ∈ Icc (1 / 2 : ℝ) 4) ↦ ?_)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self |>.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
      · exact lt_of_lt_of_le (by norm_num) hr.1
      · intro r (hr : r ∈ Ioi 0 \ Ioc (1 / 2) 4)
        have hnot : r ∉ tsupport (b : ℝ → ℝ) := by
          rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
          intro hle
          have hbounds := abs_le.mp hle
          exact hr.2 ⟨by linarith, by linarith⟩
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hb2 : (b : ℝ → ℝ) 2 = 1 := b.one_of_mem_closedBall (by simp [b])
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.out.le β)) hint).mpr <| by
      have hc2 : ContinuousAt (fun r : ℝ ↦ ‖(b : ℝ → ℝ) r‖ ^ 2 * r ^ β) 2 :=
        ((hb_smooth.continuous.norm.pow 2).continuousAt).mul
          (Real.continuousAt_rpow_const 2 β (Or.inl two_ne_zero))
      have hpos2 : 0 < ‖(b : ℝ → ℝ) 2‖ ^ 2 * (2 : ℝ) ^ β := by
        rw [hb2, norm_one, one_pow, one_mul]
        exact Real.rpow_pos_of_pos two_pos β
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hc2.eventually (Ioi_mem_nhds hpos2))
      set δ' := min δ 1
      have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
      have hsub : Metric.ball (2 : ℝ) δ' ⊆
          Function.support (fun r ↦ ‖(b : ℝ → ℝ) r‖ ^ 2 * r ^ β) ∩ Ioi 0 := by
        intro r hr
        rw [Metric.mem_ball, Real.dist_eq] at hr
        refine ⟨ne_of_gt (hball (lt_of_lt_of_le hr (min_le_left _ _))), ?_⟩
        have hle1 : |r - 2| < 1 := lt_of_lt_of_le hr (min_le_right _ _)
        rw [mem_Ioi]; linarith [(abs_lt.mp hle1).1]
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume 2 hδ'_pos) (measure_mono hsub)
  · rw [weightedHalfLineNorm_def, Real.sqrt_pos]
    have hne_deriv : ∃ r₀ ∈ Ioi (0 : ℝ), deriv (b : ℝ → ℝ) r₀ ≠ 0 := by
      by_contra! hall
      have hconst : ∀ r ∈ Ioi (0 : ℝ), (b : ℝ → ℝ) r = (b : ℝ → ℝ) 2 := fun r hr ↦
        (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
          hb_diff.differentiableOn
          (fun x hx ↦ by
            rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hx) (hb_diff x)]
            ext1
            simp [hall x hx]) hr (by norm_num)
      have hb4 : (b : ℝ → ℝ) 4 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        norm_num
      have hb2 : (b : ℝ → ℝ) 2 = 1 := b.one_of_mem_closedBall (by simp [b])
      linarith [hconst 4 (by norm_num)]
    obtain ⟨r₀, hr₀, hdr₀⟩ := hne_deriv
    have hdb_cont : Continuous (deriv (b : ℝ → ℝ)) :=
      (hb_smooth.of_le (by simp) : ContDiff ℝ 1 (b : ℝ → ℝ)).continuous_deriv le_rfl
    have hint : IntegrableOn (fun r ↦ ‖deriv (b : ℝ → ℝ) r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) := by
      have hcIcc : ContinuousOn (fun r ↦ ‖deriv (b : ℝ → ℝ) r‖ ^ 2 * r ^ β) (Icc (1 / 2) 4) :=
        ((hdb_cont.norm.pow 2).continuousOn).mul
          (ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc (1 / 2) 4) ↦
            Or.inl (lt_of_lt_of_le (by norm_num) hr.1).ne')
      refine ((hcIcc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc (1 / 2) 4) ↦ ?_
      have hnot : r ∉ tsupport (b : ℝ → ℝ) := by
        rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        intro hle
        have hbounds := abs_le.mp hle
        exact hr.2 ⟨by linarith, by linarith⟩
      have hd0 : deriv (b : ℝ → ℝ) r = 0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq
      simp [hd0]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.out.le β)) hint).mpr ?_
    have hr₀_pos : 0 < r₀ := hr₀
    have hcr₀ : ContinuousAt (fun r : ℝ ↦ ‖deriv (b : ℝ → ℝ) r‖ ^ 2 * r ^ β) r₀ :=
      ((hdb_cont.norm.pow 2).continuousAt).mul
        (Real.continuousAt_rpow_const r₀ β (Or.inl hr₀_pos.ne'))
    have hpos₀ : 0 < ‖deriv (b : ℝ → ℝ) r₀‖ ^ 2 * r₀ ^ β :=
      mul_pos (pow_pos (norm_pos_iff.mpr hdr₀) 2) (Real.rpow_pos_of_pos hr₀_pos β)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcr₀.eventually (Ioi_mem_nhds hpos₀))
    set δ' := min δ (r₀ / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ (half_pos hr₀_pos)
    have hsub : Metric.ball r₀ δ' ⊆
        Function.support (fun r ↦ ‖deriv (b : ℝ → ℝ) r‖ ^ 2 * r ^ β) ∩ Ioi 0 := by
      intro r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      refine ⟨ne_of_gt (hball (lt_of_lt_of_le hr (min_le_left _ _))), ?_⟩
      have hle2 : |r - r₀| < r₀ / 2 := lt_of_lt_of_le hr (min_le_right _ _)
      rw [mem_Ioi]; linarith [(abs_lt.mp hle2).1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume r₀ hδ'_pos) (measure_mono hsub)

end CompactSupportCalculus

section WeightedHardyEqualities

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Weighted one-dimensional Hardy equality on the open ray $(0, \infty)$: for every
$\beta \in \mathbb{R}$ and every $C^1$ function $f$ with compact support in $(0, \infty)$,
$\mathbf{H}_{\beta+1}^2 \|f/r\|_{L_\beta^2}^2 =
\|f'\|_{L_\beta^2}^2 - \|f' + \mathbf{H}_{\beta+1} f/r\|_{L_\beta^2}^2$. -/
theorem weighted_hardy_equality_halfLine (β : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    hardyConst (β + 1) ^ 2 * weightedHalfLineNorm β (fun r ↦ r⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (deriv f) ^ 2 -
        weightedHalfLineNorm β (fun r ↦ deriv f r + (hardyConst (β + 1) / r) • f r) ^ 2 := by
  obtain ⟨a, b, ha, hab, hzero⟩ := exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq, weightedHalfLineNorm_sq]
  have hf0 : ∀ r, r ∉ Ioo a b → f r = 0 := fun r hr ↦ (hzero r hr).eq_of_nhds
  have hdf0 : ∀ r, r ∉ Ioo a b → deriv f r = 0 := fun r hr ↦ by
    simpa using (hzero r hr).deriv_eq
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hcont_rpow : ∀ γ : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ γ) (Icc a b) := fun γ ↦
    ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
      Or.inl (lt_of_lt_of_le ha hr.1).ne'
  have hint_div : IntegrableOn (fun r ↦ ‖r⁻¹ • f r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) := by
    have hc : ContinuousOn (fun r ↦ ‖r⁻¹ • f r‖ ^ 2 * r ^ β) (Icc a b) :=
      ((((continuousOn_id.inv₀ fun r (hr : r ∈ Icc a b) ↦ (lt_of_lt_of_le ha hr.1).ne').smul
        hcont_f.continuousOn).norm.pow 2)).mul (hcont_rpow β)
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦ by
        simp [hf0 r fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩]
  have hint_df : IntegrableOn (fun r ↦ ‖deriv f r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) := by
    have hc : ContinuousOn (fun r ↦ ‖deriv f r‖ ^ 2 * r ^ β) (Icc a b) :=
      ((hcont_df.norm.pow 2).continuousOn).mul (hcont_rpow β)
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦ by
        simp [hdf0 r fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩]
  have hint_comb : IntegrableOn
      (fun r ↦ ‖deriv f r + (hardyConst (β + 1) / r) • f r‖ ^ 2 * r ^ β) (Ioi (0 : ℝ)) := by
    have hc : ContinuousOn
        (fun r ↦ ‖deriv f r + (hardyConst (β + 1) / r) • f r‖ ^ 2 * r ^ β) (Icc a b) :=
      (((hcont_df.continuousOn.add
        ((continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc a b) ↦
          (lt_of_lt_of_le ha hr.1).ne').smul hcont_f.continuousOn)).norm.pow 2)).mul
        (hcont_rpow β)
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun r (hr : r ∈ Ioi 0 \ Ioc a b) ↦ by
        have hout : r ∉ Ioo a b := fun hm ↦ hr.2 ⟨hm.1, hm.2.le⟩
        simp [hf0 r hout, hdf0 r hout]
  let Φ : ℝ → ℝ := fun r ↦ hardyConst (β + 1) * ‖f r‖ ^ 2 * r ^ (β - 1)
  let ψ : ℝ → ℝ := fun r ↦
    hardyConst (β + 1) ^ 2 * (‖r⁻¹ • f r‖ ^ 2 * r ^ β) -
      (‖deriv f r‖ ^ 2 * r ^ β -
        ‖deriv f r + (hardyConst (β + 1) / r) • f r‖ ^ 2 * r ^ β)
  have hψ_eq : ∀ r > 0, ψ r =
      hardyConst (β + 1) * (2 * RCLike.re (conj (f r) * deriv f r) * r ^ (β - 1) +
        (β - 1) * ‖f r‖ ^ 2 * r ^ (β - 2)) := by
    intro r hr
    dsimp only [ψ]
    have hexp : ‖deriv f r + (hardyConst (β + 1) / r) • f r‖ ^ 2 =
        ‖deriv f r‖ ^ 2 + 2 * (hardyConst (β + 1) / r) * RCLike.re (conj (f r) * deriv f r) +
          (hardyConst (β + 1) / r) ^ 2 * ‖f r‖ ^ 2 := by
      simp only [RCLike.norm_sq_eq_def, map_add, RCLike.smul_re, RCLike.smul_im, RCLike.mul_re,
        RCLike.conj_re, RCLike.conj_im]
      ring
    have hrinv : ‖r⁻¹ • f r‖ ^ 2 = r⁻¹ ^ 2 * ‖f r‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
    have hr1 : r ^ β / r = r ^ (β - 1) := by
      rw [show β - 1 = β - (1 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast, pow_one]
    have hr2 : r ^ β / r ^ 2 = r ^ (β - 2) := by
      rw [show β - 2 = β - (2 : ℕ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast]
    rw [hexp, hrinv, hardyConst_add_one]
    have hne : r ≠ 0 := hr.ne'
    calc
      ((β - 1) / 2) ^ 2 * (r⁻¹ ^ 2 * ‖f r‖ ^ 2 * r ^ β) -
          (‖deriv f r‖ ^ 2 * r ^ β -
            (‖deriv f r‖ ^ 2 + 2 * ((β - 1) / 2 / r) * RCLike.re (conj (f r) * deriv f r) +
              ((β - 1) / 2 / r) ^ 2 * ‖f r‖ ^ 2) * r ^ β)
        = ((β - 1) / 2) * (2 * RCLike.re (conj (f r) * deriv f r) * (r ^ β / r) +
            (β - 1) * ‖f r‖ ^ 2 * (r ^ β / r ^ 2)) := by
          field_simp [hne]; ring
      _ = _ := by rw [hr1, hr2]
  have hcont_ψ : ContinuousOn ψ (Icc a b) := by
    refine ContinuousOn.congr ?_ fun r hr ↦ hψ_eq r (lt_of_lt_of_le ha hr.1)
    exact continuousOn_const.mul <|
      (((continuous_const.mul (RCLike.reCLM.continuous.comp
        ((RCLike.conjCLE.continuous.comp hcont_f).mul hcont_df))).continuousOn).mul
        (hcont_rpow (β - 1))).add <|
      ((continuous_const.mul (hcont_f.norm.pow 2)).continuousOn).mul (hcont_rpow (β - 2))
  have hftc := (setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo (Φ := Φ) (ψ := ψ)
    ha hab.le
    (by simp [Φ, hf0 a (by simp)])
    (by simp [Φ, hf0 b (by simp)])
    (fun r hr ↦ by simp [ψ, hf0 r hr, hdf0 r hr])
    hcont_ψ
    (fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      rw [hψ_eq r hr_pos]
      have hd1 := (hasDerivAt_norm_sq_rclike
        ((hf.differentiable one_ne_zero r).hasDerivAt)).const_mul (hardyConst (β + 1))
      have hd2 := Real.hasDerivAt_rpow_const (x := r) (p := β - 1) (Or.inl hr_pos.ne')
      convert hd1.mul hd2 using 1
      rw [show β - 1 - 1 = β - 2 by ring]; ring)).2
  have hsub1 := integral_sub hint_df hint_comb
  have hsub2 := integral_sub (hint_div.const_mul (hardyConst (β + 1) ^ 2)) (hint_df.sub hint_comb)
  dsimp only [Pi.sub_apply] at hsub2
  rw [integral_const_mul, hsub1] at hsub2
  linarith

/-- Test-function specialization of `weighted_hardy_equality_halfLine` on
`𝓓(⟨Ioi 0, isOpen_Ioi⟩, 𝕜)`. -/
theorem weighted_hardy_equality_testFunction (β : ℝ)
    (f : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    hardyConst (β + 1) ^ 2 * weightedHalfLineNorm β (fun r ↦ r⁻¹ • f r) ^ 2 =
      weightedHalfLineNorm β (deriv f) ^ 2 -
        weightedHalfLineNorm β (fun r ↦ deriv f r + (hardyConst (β + 1) / r) • f r) ^ 2 :=
  weighted_hardy_equality_halfLine β (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

/-- Shifted weighted first-order identity on $(0, \infty)$: for all $\beta, a \in \mathbb{R}$ and
every $C^1$ function $g$ with compact support in $(0, \infty)$,
$\frac{(\beta - 1 - a)^2}{4}\left\|\frac{g}{r^{1 + a/2}}\right\|_{L_\beta^2}^2 =
\left\|\frac{g'}{r^{a/2}}\right\|_{L_\beta^2}^2 -
\left\|\frac{\beta - 1 - a}{2}\frac{g}{r^{1 + a/2}} + \frac{g'}{r^{a/2}}\right\|_{L_\beta^2}^2$. -/
theorem weighted_shifted_hardy_equality (β a : ℝ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (ht : tsupport g ⊆ Ioi (0 : ℝ)) :
    ((β - 1 - a) ^ 2 / 4) *
        weightedHalfLineNorm β (fun r ↦ (r ^ (1 + a / 2))⁻¹ • g r) ^ 2 =
      weightedHalfLineNorm β (fun r ↦ (r ^ (a / 2))⁻¹ • deriv g r) ^ 2 -
        weightedHalfLineNorm β
          (fun r ↦ ((β - 1 - a) / 2 * (r ^ (1 + a / 2))⁻¹) • g r +
            (r ^ (a / 2))⁻¹ • deriv g r) ^ 2 := by
  have h1 : weightedHalfLineNorm β (fun r ↦ (r ^ (1 + a / 2))⁻¹ • g r) ^ 2 =
      weightedHalfLineNorm (β - a) (fun r ↦ r⁻¹ • g r) ^ 2 := by
    rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _)),
      Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mul_pow, mul_pow, inv_pow,
      ← Real.rpow_natCast (r ^ (1 + a / 2)) 2, ← Real.rpow_mul hr0.le]
    have hexp : r ^ β / r ^ ((1 + a / 2) * (2 : ℕ)) = r ^ (β - a) / r ^ 2 := by
      have hmul : (1 + a / 2) * (2 : ℕ) = 2 + a := by push_cast; ring
      rw [hmul, ← Real.rpow_natCast r 2, ← Real.rpow_sub hr0, ← Real.rpow_sub hr0]
      congr 1; ring
    have hpos1 : r ^ ((1 + a / 2) * (2 : ℕ)) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
    have hpos2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
    calc
      (r ^ ((1 + a / 2) * (2 : ℕ)))⁻¹ * ‖g r‖ ^ 2 * r ^ β
        = ‖g r‖ ^ 2 * (r ^ β / r ^ ((1 + a / 2) * (2 : ℕ))) := by field_simp [hpos1]
      _ = ‖g r‖ ^ 2 * (r ^ (β - a) / r ^ 2) := by rw [hexp]
      _ = r⁻¹ ^ 2 * ‖g r‖ ^ 2 * r ^ (β - a) := by field_simp [hpos2, hr0.ne']
  have h2 : weightedHalfLineNorm β (fun r ↦ (r ^ (a / 2))⁻¹ • deriv g r) ^ 2 =
      weightedHalfLineNorm (β - a) (deriv g) ^ 2 := by
    rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _)), mul_pow,
      inv_pow, ← Real.rpow_natCast (r ^ (a / 2)) 2, ← Real.rpow_mul hr0.le]
    have hmul : a / 2 * (2 : ℕ) = a := by push_cast; ring
    rw [hmul, mul_comm _ (‖deriv g r‖ ^ 2), mul_assoc, inv_mul_eq_div, ← Real.rpow_sub hr0]
  have h3 : weightedHalfLineNorm β
      (fun r ↦ ((β - 1 - a) / 2 * (r ^ (1 + a / 2))⁻¹) • g r +
        (r ^ (a / 2))⁻¹ • deriv g r) ^ 2 =
      weightedHalfLineNorm (β - a)
        (fun r ↦ deriv g r + (hardyConst (β - a + 1) / r) • g r) ^ 2 := by
    rw [weightedHalfLineNorm_sq, weightedHalfLineNorm_sq]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hfactor : ((β - 1 - a) / 2 * (r ^ (1 + a / 2))⁻¹) • g r +
        (r ^ (a / 2))⁻¹ • deriv g r =
        (r ^ (a / 2))⁻¹ • (deriv g r + (hardyConst (β - a + 1) / r) • g r) := by
      rw [smul_add, smul_smul, add_comm]
      congr 2
      rw [hardyConst_add_one, Real.rpow_add hr0, Real.rpow_one, mul_inv]
      ring
    rw [hfactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _)),
      mul_pow, inv_pow, ← Real.rpow_natCast (r ^ (a / 2)) 2, ← Real.rpow_mul hr0.le]
    have hmul : a / 2 * (2 : ℕ) = a := by push_cast; ring
    rw [hmul, mul_comm _ (_ ^ 2), mul_assoc, inv_mul_eq_div, ← Real.rpow_sub hr0]
  have hconst : (β - 1 - a) ^ 2 / 4 = hardyConst (β - a + 1) ^ 2 := by
    rw [hardyConst_add_one]; ring
  rw [h1, h2, h3, hconst]
  exact weighted_hardy_equality_halfLine (β - a) hg hsupp ht

/-- Cassano--Pizzichillo weighted one-dimensional Hardy inequality on $(0, \infty)$: for every
$t \in \mathbb{R}$ and every $C^1$ function $f$ with compact support in $(0, \infty)$,
$\left(\frac{t + 1}{2}\right)^2 \int_0^\infty \|f(r)\|^2 r^t\,\mathrm{d}r \le
\int_0^\infty \|f'(r)\|^2 r^{t + 2}\,\mathrm{d}r$. -/
theorem weighted_hardy_inequality_halfLine (t : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    ((t + 1) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t) ≤
      ∫ r in Ioi (0 : ℝ), ‖deriv f r‖ ^ 2 * r ^ (t + 2) := by
  have h := weighted_hardy_equality_halfLine (t + 2) hf hsupp ht
  have hconst : hardyConst (t + 2 + 1) = (t + 1) / 2 := by
    rw [hardyConst_add_one]; ring
  have hnorm : weightedHalfLineNorm (t + 2) (fun r ↦ r⁻¹ • f r) ^ 2 =
      ∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t := by
    rw [weightedHalfLineNorm_sq]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mul_pow, inv_pow,
      Real.rpow_add hr0, Real.rpow_two]
    field_simp [hr0.ne']
  rw [hconst, hnorm, weightedHalfLineNorm_sq] at h
  have hrem_nonneg :
      0 ≤ weightedHalfLineNorm (t + 2)
        (fun r ↦ deriv f r + ((t + 1) / 2 / r) • f r) ^ 2 := sq_nonneg _
  linarith

/-- Iterated weighted one-dimensional Rellich inequality on $(0, \infty)$: for every
$t \in \mathbb{R}$ and every $C^2$ function $f$ with compact support in $(0, \infty)$,
$\left(\frac{t + 3}{2}\right)^2 \left(\frac{t + 1}{2}\right)^2
\int_0^\infty \|f(r)\|^2 r^t\,\mathrm{d}r \le
\int_0^\infty \|f''(r)\|^2 r^{t + 4}\,\mathrm{d}r$. -/
theorem weighted_iterated_rellich_inequality_halfLine (t : ℝ) {f : ℝ → 𝕜}
    (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioi (0 : ℝ)) :
    ((t + 3) / 2) ^ 2 * ((t + 1) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t) ≤
      ∫ r in Ioi (0 : ℝ), ‖iteratedDeriv 2 f r‖ ^ 2 * r ^ (t + 4) := by
  have hdf_cont : ContDiff ℝ 1 (deriv f) := by
    simpa using (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hdf_supp : HasCompactSupport (deriv f) := hsupp.deriv
  have hdf_tsupp : tsupport (deriv f) ⊆ Ioi (0 : ℝ) :=
    (tsupport_deriv_subset (f := f)).trans ht
  have h1 := weighted_hardy_inequality_halfLine t (hf.of_le one_le_two) hsupp ht
  have h2 := weighted_hardy_inequality_halfLine (t + 2) hdf_cont hdf_supp hdf_tsupp
  have h2_eq : ∫ r in Ioi (0 : ℝ), ‖deriv (deriv f) r‖ ^ 2 * r ^ (t + 2 + 2) =
      ∫ r in Ioi (0 : ℝ), ‖iteratedDeriv 2 f r‖ ^ 2 * r ^ (t + 4) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    ring_nf
  have hconst : ((t + 2 + 1) / 2) ^ 2 = ((t + 3) / 2) ^ 2 := by ring
  rw [hconst, h2_eq] at h2
  calc
    ((t + 3) / 2) ^ 2 * ((t + 1) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t)
      = ((t + 3) / 2) ^ 2 * (((t + 1) / 2) ^ 2 * ∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t) := by ring
    _ ≤ ((t + 3) / 2) ^ 2 * ∫ r in Ioi (0 : ℝ), ‖deriv f r‖ ^ 2 * r ^ (t + 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ ∫ r in Ioi (0 : ℝ), ‖iteratedDeriv 2 f r‖ ^ 2 * r ^ (t + 4) := h2

/-- Non-vacuity witness for `weighted_hardy_inequality_halfLine`: whenever $t \ne -1$, there
exists a smooth real-valued function with compact support in $(0, \infty)$ for which both sides of
the weighted Hardy inequality are strictly positive. -/
private theorem exists_strict_pos_weighted_hardy_halfLine (t : ℝ) (ht_ne : t ≠ -1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi (0 : ℝ) ∧
      0 < ((t + 1) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t) ∧
      ((t + 1) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ t) ≤
        ∫ r in Ioi (0 : ℝ), ‖deriv f r‖ ^ 2 * r ^ (t + 2) := by
  obtain ⟨f, hf, hsupp, ht, hpos, _⟩ := exists_contDiff_hasCompactSupport_Ioi_pos t
  refine ⟨f, hf, hsupp, ht, ?_,
    weighted_hardy_inequality_halfLine t (hf.of_le (by simp)) hsupp ht⟩
  have hsq : 0 < weightedHalfLineNorm t f ^ 2 := pow_pos hpos 2
  rw [weightedHalfLineNorm_sq] at hsq
  have hc : (t + 1) / 2 ≠ 0 := fun h0 ↦ ht_ne (by linarith)
  exact mul_pos (sq_pos_of_ne_zero hc) hsq

end WeightedHardyEqualities

end PaperLib.MeasureTheory

