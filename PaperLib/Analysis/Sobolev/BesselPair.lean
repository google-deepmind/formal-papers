module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bessel Pairs and One-Dimensional Hyperbolic Hardy--Rellich Identities

This module develops the one-dimensional calculus of **Bessel pairs** introduced by Ghoussoub and
Moradifam to unify and sharpen weighted Hardy, Rellich, and Poincaré inequalities on Euclidean
balls and hyperbolic space.

Given an extended nonnegative radius $R \in [0, \infty]$ represented by
`MeasureTheory.openPosInterval R = {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}` (avoiding
`ENNReal.toReal ⊤ = 0` junk values), a pair $(V, W)$ of $C^1$ functions on $(0, R)$ admits a
positive Bessel solution $f$ (`MeasureTheory.HasBesselSolutionOn V W R f`) when $f \in C^1(0, R)$
is strictly positive on $(0, R)$, $r \mapsto V(r) f'(r)$ is differentiable on $(0, R)$, and
$(V f')' + W f = 0$ holds pointwise on $(0, R)$. Integrating $-V f' (g^2 / f)$ over compact
subintervals produces the exact quadratic factorization
$$\int_{(0, R)} V(r) g'(r)^2\,dr
  = \int_{(0, R)} W(r) g(r)^2\,dr
    + \int_{(0, R)} V(r) f(r)^2 \bigl((g / f)'(r)\bigr)^2\,dr$$
for compactly supported $g \in C^1(0, R)$ with $\mathrm{tsupport}(g) \subseteq (0, R)$.

Rescaling a Euclidean radial Bessel pair $(r^m V, r^m W)$ ($m \in \mathbb{N}$) by the smooth
positive ratio $(\sinh r / r)^m$ transfers $f$ to a hyperbolic Bessel solution with weight
$W_{\mathrm{hyp}}(r) = W(r) - m V(r) (f'(r) / f(r)) (\cosh r / \sinh r - 1 / r)$ without requiring
$f$ to be twice differentiable separately from $r^m V f'$. Combining this weight transfer with
radial integration by parts yields exact one-dimensional hyperbolic Bessel--Hardy, radial Laplacian
squaring, radial Rellich, and non-radial angular mode remainder identities uniformly for all
$m \in \mathbb{N}$.

## Main declarations

* `MeasureTheory.openPosInterval`: the open positive interval $(0, R) \subseteq \mathbb{R}$ for
  $R : \mathbb{R}_{\ge 0\infty}$.
* `MeasureTheory.HasBesselSolutionOn`: predicate asserting that $f > 0$ solves $(V f')' + W f = 0$
  on $(0, R)$ with $V, W, f \in C^1(0, R)$.
* `MeasureTheory.IsBesselPairOn`: existential predicate asserting that $(V, W)$ admits a positive
  Bessel solution on $(0, R)$.
* `MeasureTheory.hasBesselSolutionOn_sq_quarter_top`,
  `MeasureTheory.not_isBesselPairOn_one_one_top`,
  `MeasureTheory.exists_isBesselPairOn_and_not_isBesselPairOn_top`: classical Hardy positive witness
  $(r^2, 1/4)$ with $f(r) = r^{-1/2}$ and Sturm oscillation negative witness
  $\neg\mathrm{IsBesselPairOn}\,(1, 1)\,\top$.
* `MeasureTheory.intervalIntegral_besselPair_sub_eq`,
  `MeasureTheory.integral_besselPair_eq`: compact-subinterval and global compact-support quadratic
  factorization identities, accompanied by `IntegrableOn` lemmas
  `MeasureTheory.integrableOn_mul_sq_openPosInterval`,
  `MeasureTheory.integrableOn_mul_deriv_sq_openPosInterval`, and
  `MeasureTheory.integrableOn_mul_besselRemainder_openPosInterval`.
* `MeasureTheory.hasBesselSolutionOn_sinh_pow`,
  `MeasureTheory.integral_sinh_pow_besselPair_deriv_sq`: hyperbolic radial weight transfer from
  $(r^m V, r^m W)$ to $\sinh^m r$ weights and the resulting one-dimensional hyperbolic Bessel--Hardy
  identity.
* `MeasureTheory.integral_sinh_pow_radialLaplacian_sq`,
  `MeasureTheory.integral_sinh_pow_besselPair_radialRellich_eq`: one-dimensional hyperbolic radial
  Laplacian squaring identity and radial Bessel--Rellich identity on $(0, R)$.
* `MeasureTheory.integral_Ioi_angularModeRemainder_eq`,
  `MeasureTheory.integral_Ioi_angularModeRemainder_nonneg`: exact remainder representation and
  nonnegativity criterion for one-dimensional non-radial angular modes on $(0, \infty)$.

## References

* Elvise Berchio, Debdip Ganguly, Prasun Roychowdhury, *Hardy-Rellich and second order
  Poincar\'e identities on the hyperbolic space via Bessel pairs*, arXiv:2106.03166 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### Open positive intervals `(0, R)` -/

section OpenPosInterval

/-- The open positive interval `(0, R) ⊆ ℝ` for an extended nonnegative radius `R : ℝ≥0∞`,
defined directly via `ENNReal.ofReal` to avoid `ENNReal.toReal ⊤ = 0` junk values. -/
def openPosInterval (R : ℝ≥0∞) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}

/-- Unfolding identity for `MeasureTheory.openPosInterval`. -/
theorem openPosInterval_def (R : ℝ≥0∞) :
    openPosInterval R = {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R} := by
  rfl

@[simp, grind =]
theorem mem_openPosInterval_iff {R : ℝ≥0∞} {r : ℝ} :
    r ∈ openPosInterval R ↔ 0 < r ∧ ENNReal.ofReal r < R := by
  rfl

@[simp]
theorem openPosInterval_zero : openPosInterval 0 = ∅ := by
  ext r
  simp

@[simp]
theorem openPosInterval_top : openPosInterval ⊤ = Ioi 0 := by
  ext r
  simp [ENNReal.ofReal_lt_top]

@[simp]
theorem openPosInterval_ofReal {R : ℝ} (hR : 0 ≤ R) :
    openPosInterval (ENNReal.ofReal R) = Ioo 0 R := by
  ext r
  simp only [mem_openPosInterval_iff, mem_Ioo, and_congr_right_iff]
  intro hr
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp [hr.not_gt]
  · exact ENNReal.ofReal_lt_ofReal_iff hR_pos

/-- Every element of `openPosInterval R` is strictly positive. -/
theorem subset_Ioi_openPosInterval (R : ℝ≥0∞) : openPosInterval R ⊆ Ioi 0 :=
  fun _ hr ↦ hr.1

/-- Monotonicity of `openPosInterval` in the radius `R`. -/
theorem openPosInterval_mono {R₁ R₂ : ℝ≥0∞} (hR : R₁ ≤ R₂) :
    openPosInterval R₁ ⊆ openPosInterval R₂ :=
  fun _ hr ↦ ⟨hr.1, hr.2.trans_le hR⟩

/-- The interval `openPosInterval R` is an open subset of `ℝ`. -/
theorem isOpen_openPosInterval (R : ℝ≥0∞) : IsOpen (openPosInterval R) := by
  rcases eq_or_ne R ⊤ with rfl | hR
  · rw [openPosInterval_top]
    exact isOpen_Ioi
  · lift R to NNReal using hR
    have hR_eq : (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hR_eq, openPosInterval_ofReal R.coe_nonneg]
    exact isOpen_Ioo

/-- Measurability of `openPosInterval R`. -/
theorem measurableSet_openPosInterval (R : ℝ≥0∞) : MeasurableSet (openPosInterval R) :=
  (isOpen_openPosInterval R).measurableSet

/-- `openPosInterval R` is nonempty if and only if `0 < R`. -/
@[simp]
theorem openPosInterval_nonempty_iff {R : ℝ≥0∞} :
    (openPosInterval R).Nonempty ↔ 0 < R := by
  constructor
  · rintro ⟨r, -, hrR⟩
    exact zero_le.trans_lt hrR
  · intro hR
    rcases eq_or_ne R ⊤ with rfl | hR_top
    · exact ⟨1, by simp⟩
    · lift R to NNReal using hR_top
      have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
      refine ⟨(R : ℝ) / 2, by positivity, ?_⟩
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR_pos]
      linarith

end OpenPosInterval

/-! ### Bessel solutions and Bessel pairs -/

section BesselDefs

/-- A function `f : ℝ → ℝ` is a positive Bessel solution for the coefficient pair `(V, W)` on
`(0, R)` if `V`, `W`, and `f` are `C¹` on `(0, R)`, `f` is strictly positive on `(0, R)`,
`t ↦ V t * deriv f t` is differentiable on `(0, R)`, and `(V f')' + W f = 0` holds pointwise on
`(0, R)`. -/
def HasBesselSolutionOn (V W : ℝ → ℝ) (R : ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 V (openPosInterval R) ∧
    ContDiffOn ℝ 1 W (openPosInterval R) ∧
    ContDiffOn ℝ 1 f (openPosInterval R) ∧
    (∀ r ∈ openPosInterval R, 0 < f r) ∧
    DifferentiableOn ℝ (fun t ↦ V t * deriv f t) (openPosInterval R) ∧
    ∀ r ∈ openPosInterval R, deriv (fun t ↦ V t * deriv f t) r + W r * f r = 0

/-- Unfolding identity for `MeasureTheory.HasBesselSolutionOn`. -/
theorem hasBesselSolutionOn_def (V W : ℝ → ℝ) (R : ℝ≥0∞) (f : ℝ → ℝ) :
    HasBesselSolutionOn V W R f =
      (ContDiffOn ℝ 1 V (openPosInterval R) ∧
        ContDiffOn ℝ 1 W (openPosInterval R) ∧
        ContDiffOn ℝ 1 f (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 < f r) ∧
        DifferentiableOn ℝ (fun t ↦ V t * deriv f t) (openPosInterval R) ∧
        ∀ r ∈ openPosInterval R, deriv (fun t ↦ V t * deriv f t) r + W r * f r = 0) := by
  rfl

@[simp, grind =]
theorem hasBesselSolutionOn_iff {V W : ℝ → ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ} :
    HasBesselSolutionOn V W R f ↔
      ContDiffOn ℝ 1 V (openPosInterval R) ∧
        ContDiffOn ℝ 1 W (openPosInterval R) ∧
        ContDiffOn ℝ 1 f (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 < f r) ∧
        DifferentiableOn ℝ (fun t ↦ V t * deriv f t) (openPosInterval R) ∧
        ∀ r ∈ openPosInterval R, deriv (fun t ↦ V t * deriv f t) r + W r * f r = 0 := by
  rfl

/-- A pair `(V, W)` of real-valued functions is a *Bessel pair* on `(0, R)` if the Sturm--Liouville
equation `(V y')' + W y = 0` admits a strictly positive solution `f` on `(0, R)`. -/
def IsBesselPairOn (V W : ℝ → ℝ) (R : ℝ≥0∞) : Prop :=
  ∃ f, HasBesselSolutionOn V W R f

/-- Unfolding identity for `MeasureTheory.IsBesselPairOn`. -/
theorem isBesselPairOn_def (V W : ℝ → ℝ) (R : ℝ≥0∞) :
    IsBesselPairOn V W R = ∃ f, HasBesselSolutionOn V W R f := by
  rfl

@[simp, grind =]
theorem isBesselPairOn_iff {V W : ℝ → ℝ} {R : ℝ≥0∞} :
    IsBesselPairOn V W R ↔ ∃ f, HasBesselSolutionOn V W R f := by
  rfl

/-- Convenience constructor for `HasBesselSolutionOn` when `f` is `C²` on `(0, R)`, expanding
`(V f')'` as `V' f' + V f''`. -/
theorem HasBesselSolutionOn.of_contDiffOn_two {V W : ℝ → ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V (openPosInterval R))
    (hW : ContDiffOn ℝ 1 W (openPosInterval R))
    (hf : ContDiffOn ℝ 2 f (openPosInterval R))
    (hf_pos : ∀ r ∈ openPosInterval R, 0 < f r)
    (heq : ∀ r ∈ openPosInterval R,
      deriv V r * deriv f r + V r * deriv (deriv f) r + W r * f r = 0) :
    HasBesselSolutionOn V W R f := by
  have hopen : IsOpen (openPosInterval R) := isOpen_openPosInterval R
  have hf1 : ContDiffOn ℝ 1 f (openPosInterval R) := hf.of_le one_le_two
  have hdf : ContDiffOn ℝ 1 (deriv f) (openPosInterval R) :=
    hf.deriv_of_isOpen hopen (by norm_num)
  have hVf_diff : DifferentiableOn ℝ (fun t ↦ V t * deriv f t) (openPosInterval R) :=
    (hV.differentiableOn one_ne_zero).mul (hdf.differentiableOn one_ne_zero)
  refine ⟨hV, hW, hf1, hf_pos, hVf_diff, fun r hr ↦ ?_⟩
  have hV_at : DifferentiableAt ℝ V r :=
    (hV.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr)
  have hdf_at : DifferentiableAt ℝ (deriv f) r :=
    (hdf.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr)
  rw [deriv_fun_mul hV_at hdf_at]
  exact heq r hr

/-- Restricting a Bessel solution to a smaller radius `R₁ ≤ R₂`. -/
theorem HasBesselSolutionOn.mono {V W : ℝ → ℝ} {R₁ R₂ : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : HasBesselSolutionOn V W R₂ f) (hR : R₁ ≤ R₂) :
    HasBesselSolutionOn V W R₁ f := by
  rcases hf with ⟨hV, hW, hf1, hf_pos, hVf, heq⟩
  have hsub := openPosInterval_mono hR
  exact ⟨hV.mono hsub, hW.mono hsub, hf1.mono hsub, fun r hr ↦ hf_pos r (hsub hr),
    hVf.mono hsub, fun r hr ↦ heq r (hsub hr)⟩

/-- Restricting a Bessel pair to a smaller radius `R₁ ≤ R₂`. -/
theorem IsBesselPairOn.mono {V W : ℝ → ℝ} {R₁ R₂ : ℝ≥0∞}
    (h : IsBesselPairOn V W R₂) (hR : R₁ ≤ R₂) :
    IsBesselPairOn V W R₁ :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.mono hR⟩

/-- Scaling the coefficient pair `(V, W)` by any real constant `c` preserves any Bessel solution
`f`. -/
theorem HasBesselSolutionOn.const_mul {V W : ℝ → ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : HasBesselSolutionOn V W R f) (c : ℝ) :
    HasBesselSolutionOn (fun r ↦ c * V r) (fun r ↦ c * W r) R f := by
  rcases hf with ⟨hV, hW, hf1, hf_pos, hVf, heq⟩
  have hopen := isOpen_openPosInterval R
  have hmul_eq : (fun t ↦ c * V t * deriv f t) = fun t ↦ c * (V t * deriv f t) := by
    ext t; ring
  refine ⟨contDiffOn_const.mul hV, contDiffOn_const.mul hW, hf1, hf_pos, ?_, fun r hr ↦ ?_⟩
  · rw [hmul_eq]
    exact hVf.const_mul c
  · rw [hmul_eq, deriv_const_mul c (hVf.differentiableAt (hopen.mem_nhds hr))]
    calc
      c * deriv (fun t ↦ V t * deriv f t) r + c * W r * f r
          = c * (deriv (fun t ↦ V t * deriv f t) r + W r * f r) := by ring
      _ = 0 := by rw [heq r hr, mul_zero]

/-- Scaling `(V, W)` by any real constant `c` preserves `IsBesselPairOn`. -/
theorem IsBesselPairOn.const_mul {V W : ℝ → ℝ} {R : ℝ≥0∞}
    (h : IsBesselPairOn V W R) (c : ℝ) :
    IsBesselPairOn (fun r ↦ c * V r) (fun r ↦ c * W r) R :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.const_mul c⟩

/-- Scaling a positive Bessel solution `f` by a strictly positive constant `c > 0` yields another
positive Bessel solution for the same pair `(V, W)`. -/
theorem HasBesselSolutionOn.smul_sol {V W : ℝ → ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : HasBesselSolutionOn V W R f) {c : ℝ} (hc : 0 < c) :
    HasBesselSolutionOn V W R (fun r ↦ c * f r) := by
  rcases hf with ⟨hV, hW, hf1, hf_pos, hVf, heq⟩
  have hopen := isOpen_openPosInterval R
  have hmul_eq : (fun t ↦ V t * deriv (fun s ↦ c * f s) t) = fun t ↦ c * (V t * deriv f t) := by
    ext t
    rw [deriv_const_mul_field c]
    ring
  refine ⟨hV, hW, contDiffOn_const.mul hf1, fun r hr ↦ mul_pos hc (hf_pos r hr), ?_, fun r hr ↦ ?_⟩
  · rw [hmul_eq]
    exact hVf.const_mul c
  · rw [hmul_eq, deriv_const_mul c (hVf.differentiableAt (hopen.mem_nhds hr))]
    calc
      c * deriv (fun t ↦ V t * deriv f t) r + W r * (c * f r)
          = c * (deriv (fun t ↦ V t * deriv f t) r + W r * f r) := by ring
      _ = 0 := by rw [heq r hr, mul_zero]

end BesselDefs

/-! ### Positive and negative witnesses -/

section Witnesses

/-- The constant pair `(1, 0)` admits `f(r) = 1` as a positive Bessel solution on `(0, R)`. -/
theorem hasBesselSolutionOn_one_zero (R : ℝ≥0∞) :
    HasBesselSolutionOn (fun _ ↦ 1) (fun _ ↦ 0) R (fun _ ↦ 1) := by
  refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ ↦ zero_lt_one, ?_,
    fun r _ ↦ ?_⟩
  · simp only [deriv_const', mul_zero]
    exact differentiableOn_const 0
  · simp

/-- The constant pair `(1, 0)` is a Bessel pair on `(0, R)` for every `R : ℝ≥0∞`. -/
theorem isBesselPairOn_one_zero (R : ℝ≥0∞) :
    IsBesselPairOn (fun _ ↦ 1) (fun _ ↦ 0) R :=
  ⟨fun _ ↦ 1, hasBesselSolutionOn_one_zero R⟩

/-- **Classical Hardy Bessel solution**: the pair `(r², 1 / 4)` admits `f(r) = r ^ (-1 / 2)` as a
positive Bessel solution on `(0, ∞)`. -/
theorem hasBesselSolutionOn_sq_quarter_top :
    HasBesselSolutionOn (fun r ↦ r ^ 2) (fun _ ↦ (1 / 4 : ℝ)) ⊤
      (fun r ↦ r ^ (-(1 / 2 : ℝ))) := by
  have hV : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ 2) (openPosInterval ⊤) :=
    (contDiff_id.pow 2).contDiffOn
  have hW : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 / 4 : ℝ)) (openPosInterval ⊤) :=
    contDiffOn_const
  have hf : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (openPosInterval ⊤) := by
    rw [openPosInterval_top]
    exact fun r hr ↦ (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hr)).contDiffWithinAt
  have hf_pos : ∀ r ∈ openPosInterval ⊤, 0 < r ^ (-(1 / 2 : ℝ)) := by
    rw [openPosInterval_top]
    exact fun r hr ↦ Real.rpow_pos_of_pos hr _
  have hprod_eq : EqOn (fun t : ℝ ↦ t ^ 2 * deriv (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) t)
      (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) (Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    dsimp only
    rw [(Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).deriv]
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    have hpow : t ^ 2 * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) =
        -(1 / 2 : ℝ) * (t ^ (2 : ℝ) * t ^ (-(3 / 2 : ℝ))) := by
      rw [Real.rpow_two]
      ring
    rw [hpow, ← Real.rpow_add ht_pos]
    norm_num
  have hprod_diff : DifferentiableOn ℝ
      (fun t : ℝ ↦ t ^ 2 * deriv (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) t) (openPosInterval ⊤) := by
    rw [openPosInterval_top]
    have hd : DifferentiableOn ℝ (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) (Ioi 0) :=
      fun t ht ↦ ((Real.differentiableAt_rpow_const_of_ne _ (ne_of_gt ht)).const_mul
        _).differentiableWithinAt
    exact hd.congr hprod_eq
  refine ⟨hV, hW, hf, hf_pos, hprod_diff, fun r hr ↦ ?_⟩
  rw [openPosInterval_top] at hr
  have hr_pos : 0 < r := hr
  have h_ev : (fun t : ℝ ↦ t ^ 2 * deriv (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) t) =ᶠ[𝓝 r]
      (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hprod_eq
  rw [h_ev.deriv_eq]
  have hd_at : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
      (-(1 / 2 : ℝ) * ((1 / 2 : ℝ) * r ^ ((1 / 2 : ℝ) - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')).const_mul (-(1 / 2 : ℝ))
  rw [hd_at.deriv]
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- The classical Hardy coefficient pair `(r², 1 / 4)` is a Bessel pair on `(0, ∞)`. -/
theorem isBesselPairOn_sq_quarter_top :
    IsBesselPairOn (fun r ↦ r ^ 2) (fun _ ↦ (1 / 4 : ℝ)) ⊤ :=
  ⟨fun r ↦ r ^ (-(1 / 2 : ℝ)), hasBesselSolutionOn_sq_quarter_top⟩

/-- **Sturm oscillation negative witness**: the pair `(1, 1)` is not a Bessel pair on `(0, ∞)`
(in fact on `(0, R)` whenever `2 * π < R`), because `y'' + y = 0` admits no strictly positive
solution across `[π, 2π] ⊆ (0, ∞)`. -/
theorem not_isBesselPairOn_one_one_top :
    ¬ IsBesselPairOn (fun _ ↦ 1) (fun _ ↦ 1) ⊤ := by
  rintro ⟨f, -, -, hf1, hf_pos, hVf_diff, heq⟩
  rw [openPosInterval_top] at hf1 hf_pos hVf_diff heq
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi_le : Real.pi ≤ 2 * Real.pi := by linarith
  have hsub : Icc Real.pi (2 * Real.pi) ⊆ Ioi 0 := fun r hr ↦ lt_of_lt_of_le hpi hr.1
  have hVf_eq : (fun t ↦ (1 : ℝ) * deriv f t) = deriv f := by ext t; simp
  rw [hVf_eq] at hVf_diff heq
  let G : ℝ → ℝ := fun r ↦ deriv f r * Real.sin r - f r * Real.cos r
  have hG_deriv : ∀ r ∈ Icc Real.pi (2 * Real.pi), HasDerivAt G 0 r := by
    intro r hr
    have hr0 : r ∈ Ioi (0 : ℝ) := hsub hr
    have hf_at : HasDerivAt f (deriv f r) r :=
      ((hf1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr0)).hasDerivAt
    have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      (hVf_diff.differentiableAt (isOpen_Ioi.mem_nhds hr0)).hasDerivAt
    have h1 : HasDerivAt (fun t ↦ deriv f t * Real.sin t)
        (deriv (deriv f) r * Real.sin r + deriv f r * Real.cos r) r :=
      hdf_at.mul (Real.hasDerivAt_sin r)
    have h2 : HasDerivAt (fun t ↦ f t * Real.cos t)
        (deriv f r * Real.cos r + f r * (-Real.sin r)) r :=
      hf_at.mul (Real.hasDerivAt_cos r)
    convert h1.sub h2 using 1
    have hode := heq r hr0
    linear_combination -(Real.sin r) * hode
  have hG_const : G (2 * Real.pi) = G Real.pi := by
    have h_int : ∫ r in Real.pi..(2 * Real.pi), (0 : ℝ) = G (2 * Real.pi) - G Real.pi :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hG_deriv r (by rwa [uIcc_of_le hpi_le] at hr))
        intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h_int
    linarith
  have hG_pi : G Real.pi = f Real.pi := by
    simp [G, Real.sin_pi, Real.cos_pi]
  have hG_2pi : G (2 * Real.pi) = -f (2 * Real.pi) := by
    simp [G, Real.sin_two_pi, Real.cos_two_pi]
  have hf_pi_pos : 0 < f Real.pi := hf_pos Real.pi hpi
  have hf_2pi_pos : 0 < f (2 * Real.pi) := hf_pos (2 * Real.pi) h2pi
  linarith

/-- Non-vacuity and non-tautology witness: on `(0, ∞)`, `IsBesselPairOn` is neither empty nor
universal. -/
theorem exists_isBesselPairOn_and_not_isBesselPairOn_top :
    (∃ V W : ℝ → ℝ, IsBesselPairOn V W ⊤) ∧ (∃ V W : ℝ → ℝ, ¬ IsBesselPairOn V W ⊤) :=
  ⟨⟨_, _, isBesselPairOn_sq_quarter_top⟩, ⟨_, _, not_isBesselPairOn_one_one_top⟩⟩

end Witnesses

/-! ### Core one-dimensional Bessel-pair factorization identity -/

section BesselFactorization

/-- If a compactly supported function `g : ℝ → ℝ` has `tsupport g ⊆ openPosInterval R`, then
either `g = 0` everywhere, or there exist `a, b` with `0 < a`, `a < b`,
`Icc a b ⊆ openPosInterval R`, and `tsupport g ⊆ Ioo a b`. -/
private lemma exists_Icc_subset_openPosInterval_of_tsupport {R : ℝ≥0∞} {g : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hsub : tsupport g ⊆ openPosInterval R) :
    g = 0 ∨ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Icc a b ⊆ openPosInterval R ∧ tsupport g ⊆ Ioo a b := by
  rcases (tsupport g).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl (funext fun x ↦ by
      by_contra hx; exact hemp.subset (subset_tsupport g hx))
  · right
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := hg_supp.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨r₁, hr₁_mem, hr₁_max⟩ := hg_supp.exists_isMaxOn hne continuous_id.continuousOn
    have hr₀_int := hsub hr₀_mem
    have hr₁_int := hsub hr₁_mem
    have hr₀_pos : 0 < r₀ := hr₀_int.1
    have ha_pos : 0 < r₀ / 2 := by positivity
    have hle : r₀ ≤ r₁ := hr₀_min hr₁_mem
    rcases eq_or_ne R ⊤ with rfl | hR_top
    · refine ⟨r₀ / 2, r₁ + 1, ha_pos, by linarith, ?_, fun r hr ↦
        ⟨by linarith [show r₀ ≤ r from hr₀_min hr], by linarith [show r ≤ r₁ from hr₁_max hr]⟩⟩
      rw [openPosInterval_top]; exact fun r hr ↦ lt_of_lt_of_le ha_pos hr.1
    · lift R to NNReal using hR_top
      have hR_eq : (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      rw [hR_eq, openPosInterval_ofReal R.coe_nonneg] at hr₀_int hr₁_int ⊢
      have hr₁_lt : r₁ < (R : ℝ) := hr₁_int.2
      exact ⟨r₀ / 2, (r₁ + (R : ℝ)) / 2, ha_pos, by linarith,
        fun r hr ↦ ⟨lt_of_lt_of_le ha_pos hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩,
        fun r hr ↦ ⟨by linarith [show r₀ ≤ r from hr₀_min hr],
          by linarith [show r ≤ r₁ from hr₁_max hr]⟩⟩

/-- If `F` vanishes on `openPosInterval R \ Ioo a b` with `a ≤ b` and `Icc a b ⊆ openPosInterval R`,
then `∫ r in openPosInterval R, F r = ∫ r in a..b, F r`. -/
private lemma setIntegral_openPosInterval_eq_intervalIntegral {R : ℝ≥0∞} {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hIcc : Icc a b ⊆ openPosInterval R)
    (hF_zero : ∀ r ∈ openPosInterval R, r ∉ Ioo a b → F r = 0) :
    ∫ r in openPosInterval R, F r = ∫ r in a..b, F r := by
  have hIoc_sub : Ioc a b ⊆ openPosInterval R := Ioc_subset_Icc_self.trans hIcc
  have h_ae : (fun r ↦ F r) =ᵐ[volume.restrict (openPosInterval R)] (Ioc a b).indicator F := by
    have h_not_b : ∀ᵐ r ∂(volume.restrict (openPosInterval R)), r ≠ b :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))
    filter_upwards [ae_restrict_mem (measurableSet_openPosInterval R), h_not_b] with r hr_mem hr_ne
    by_cases h : r ∈ Ioc a b
    · simp [h]
    · simp only [h, not_false_eq_true, indicator_of_notMem]
      exact hF_zero r hr_mem fun hioo ↦ h ⟨hioo.1, hioo.2.le⟩
  rw [intervalIntegral.integral_of_le hab, integral_congr_ae h_ae,
    setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hIoc_sub]

/-- Continuity of `deriv f` on an open set `s` when `f` is `C¹` on `s`. -/
private lemma continuousOn_deriv_of_contDiffOn_one {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) : ContinuousOn (deriv f) s := by
  have h0 : ContDiffOn ℝ 0 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  exact h0.continuousOn

/-- Outside `tsupport g`, both `g` and `deriv g` vanish. -/
private lemma eq_zero_and_deriv_eq_zero_of_notMem_tsupport {g : ℝ → ℝ} {r : ℝ}
    (hr : r ∉ tsupport g) : g r = 0 ∧ deriv g r = 0 := by
  have h_ev : g =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hr] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  refine ⟨image_eq_zero_of_notMem_tsupport hr, ?_⟩
  rw [h_ev.deriv_eq, deriv_const]

/-- Outside `tsupport a`, `a`, `deriv a`, and `deriv (deriv a)` all vanish. -/
private lemma eq_zero_deriv_two_of_notMem_tsupport {a : ℝ → ℝ} {r : ℝ} (hr : r ∉ tsupport a) :
    a r = 0 ∧ deriv a r = 0 ∧ deriv (deriv a) r = 0 := by
  obtain ⟨ha0, hda0⟩ := eq_zero_and_deriv_eq_zero_of_notMem_tsupport hr
  have h_ev : deriv a =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hr] with t ht
    exact (eq_zero_and_deriv_eq_zero_of_notMem_tsupport ht).2
  refine ⟨ha0, hda0, ?_⟩
  rw [h_ev.deriv_eq, deriv_const]

/-- Outside `tsupport g`, `deriv (fun t ↦ g t / f t) r = 0`. -/
private lemma deriv_div_eq_zero_of_notMem_tsupport {g f : ℝ → ℝ} {r : ℝ}
    (hr : r ∉ tsupport g) : deriv (fun t ↦ g t / f t) r = 0 := by
  have h_ev : (fun t ↦ g t / f t) =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hr] with t ht
    simp [image_eq_zero_of_notMem_tsupport ht]
  rw [h_ev.deriv_eq, deriv_const]

/-- **Compact-interval Bessel-pair factorization identity**.
If `HasBesselSolutionOn V W R f`, `[a, b] ⊆ openPosInterval R` with `a ≤ b`, and `g` is `C¹` on
`openPosInterval R`, then
$$\int_a^b \Bigl(V(r) g'(r)^2 - W(r) g(r)^2
  - V(r) f(r)^2 \bigl((g / f)'(r)\bigr)^2\Bigr)\,dr
  = V(b) f'(b) \frac{g(b)^2}{f(b)} - V(a) f'(a) \frac{g(a)^2}{f(a)}.$$
In particular, when `g(a) = 0` and `g(b) = 0`, the integral vanishes. -/
theorem intervalIntegral_besselPair_sub_eq {V W : ℝ → ℝ} {R : ℝ≥0∞} {f g : ℝ → ℝ}
    (hf : HasBesselSolutionOn V W R f) {a b : ℝ} (hab : a ≤ b)
    (hIcc : Icc a b ⊆ openPosInterval R)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R)) :
    ∫ r in a..b,
        (V r * deriv g r ^ 2 - W r * g r ^ 2 -
          V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2) =
      V b * deriv f b * (g b ^ 2 / f b) - V a * deriv f a * (g a ^ 2 / f a) := by
  rcases hf with ⟨hV, hW, hf1, hf_pos, hVf_diff, heq⟩
  have hopen := isOpen_openPosInterval R
  let H : ℝ → ℝ := fun r ↦ -(V r * deriv f r) * (g r ^ 2 / f r)
  let Φ : ℝ → ℝ := fun r ↦
    V r * deriv g r ^ 2 - W r * g r ^ 2 - V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2
  have h_quot_deriv : ∀ r ∈ openPosInterval R,
      deriv (fun t ↦ g t / f t) r = (deriv g r * f r - g r * deriv f r) / f r ^ 2 := fun r hr ↦
    deriv_div ((hg.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr))
      ((hf1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr)) (hf_pos r hr).ne'
  have hH_deriv : ∀ r ∈ uIcc a b, HasDerivAt H (-(Φ r)) r := by
    intro r hr
    have hr0 : r ∈ openPosInterval R := hIcc (by rwa [uIcc_of_le hab] at hr)
    have hf_ne : f r ≠ 0 := (hf_pos r hr0).ne'
    have hnhd := hopen.mem_nhds hr0
    have hVf_at := (hVf_diff.differentiableAt hnhd).hasDerivAt.fun_neg
    have hg_at := ((hg.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hf_at := ((hf1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hg2_at : HasDerivAt (fun t ↦ g t ^ 2) (2 * g r * deriv g r) r := by
      convert hg_at.fun_pow 2 using 1; ring
    convert hVf_at.fun_mul (hg2_at.fun_div hf_at hf_ne) using 1
    dsimp only [Φ]
    have hode : deriv (fun t ↦ V t * deriv f t) r = -(W r * f r) := by linarith [heq r hr0]
    rw [h_quot_deriv r hr0, hode]
    field_simp [hf_ne]; ring
  have hΦ_cont : ContinuousOn (fun r ↦ -(Φ r)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    have hdg_cont := continuousOn_deriv_of_contDiffOn_one hopen hg
    have hdf_cont := continuousOn_deriv_of_contDiffOn_one hopen hf1
    have hquot_cont : ContinuousOn (deriv (fun t ↦ g t / f t)) (openPosInterval R) :=
      (((hdg_cont.mul hf1.continuousOn).sub (hg.continuousOn.mul hdf_cont)).div
        (hf1.continuousOn.pow 2) fun r hr ↦ pow_ne_zero 2 (hf_pos r hr).ne').congr h_quot_deriv
    exact (((hV.continuousOn.mul (hdg_cont.pow 2)).sub (hW.continuousOn.mul
      (hg.continuousOn.pow 2))).sub ((hV.continuousOn.mul (hf1.continuousOn.pow 2)).mul
        (hquot_cont.pow 2))).neg.mono hIcc
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hΦ_cont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hint
  simpa [H, Φ, neg_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    congrArg Neg.neg hint

/-- If `F` is continuous on `openPosInterval R` and vanishes outside a compact set
`K ⊆ openPosInterval R`, then `F` is integrable on `openPosInterval R`. -/
private lemma integrableOn_openPosInterval_of_compact_zero {R : ℝ≥0∞} {F : ℝ → ℝ} {K : Set ℝ}
    (hF : ContinuousOn F (openPosInterval R)) (hK : IsCompact K) (hK_sub : K ⊆ openPosInterval R)
    (hzero : ∀ r, r ∉ K → F r = 0) :
    IntegrableOn F (openPosInterval R) volume := by
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ openPosInterval R
    · exact hF.continuousAt ((isOpen_openPosInterval R).mem_nhds hx)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hK_sub h)] with r hr
      exact (hzero r hr).symm
  have hcpt : HasCompactSupport F :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport F)
      (closure_minimal (fun r hr ↦ by by_contra hrK; exact hr (hzero r hrK)) hK.isClosed)
  exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn

/-- Integrability of `r ↦ K r * g r ^ 2` on `openPosInterval R` when `K` and `g` are continuous on
`openPosInterval R` and `g` has compact support inside `openPosInterval R`. -/
theorem integrableOn_mul_sq_openPosInterval {R : ℝ≥0∞} {K g : ℝ → ℝ}
    (hK : ContinuousOn K (openPosInterval R))
    (hg : ContinuousOn g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    IntegrableOn (fun r ↦ K r * g r ^ 2) (openPosInterval R) volume :=
  integrableOn_openPosInterval_of_compact_zero (hK.mul (hg.pow 2)) hg_cpt hg_sub fun r hr ↦ by
    simp [image_eq_zero_of_notMem_tsupport hr]

/-- Integrability of `r ↦ K r * deriv g r ^ 2` on `openPosInterval R` when `K` is continuous on
`openPosInterval R` and `g` is `C¹` on `openPosInterval R` with compact support inside
`openPosInterval R`. -/
theorem integrableOn_mul_deriv_sq_openPosInterval {R : ℝ≥0∞} {K g : ℝ → ℝ}
    (hK : ContinuousOn K (openPosInterval R))
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    IntegrableOn (fun r ↦ K r * deriv g r ^ 2) (openPosInterval R) volume :=
  integrableOn_openPosInterval_of_compact_zero
    (hK.mul ((continuousOn_deriv_of_contDiffOn_one (isOpen_openPosInterval R) hg).pow 2))
    hg_cpt hg_sub fun r hr ↦ by simp [(eq_zero_and_deriv_eq_zero_of_notMem_tsupport hr).2]

/-- Integrability of the Bessel-pair remainder integrand
`r ↦ K r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2` on `openPosInterval R`. -/
theorem integrableOn_mul_besselRemainder_openPosInterval {R : ℝ≥0∞} {K f g : ℝ → ℝ}
    (hK : ContinuousOn K (openPosInterval R))
    (hf : ContDiffOn ℝ 1 f (openPosInterval R))
    (hf_pos : ∀ r ∈ openPosInterval R, 0 < f r)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    IntegrableOn (fun r ↦ K r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2)
      (openPosInterval R) volume := by
  have hopen := isOpen_openPosInterval R
  have hdg := continuousOn_deriv_of_contDiffOn_one hopen hg
  have hdf := continuousOn_deriv_of_contDiffOn_one hopen hf
  have hquot : ContinuousOn (deriv (fun t ↦ g t / f t)) (openPosInterval R) :=
    (((hdg.mul hf.continuousOn).sub (hg.continuousOn.mul hdf)).div (hf.continuousOn.pow 2)
      fun r hr ↦ pow_ne_zero 2 (hf_pos r hr).ne').congr fun r hr ↦ deriv_div
        ((hg.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr))
        ((hf.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr)) (hf_pos r hr).ne'
  exact integrableOn_openPosInterval_of_compact_zero
    ((hK.mul (hf.continuousOn.pow 2)).mul (hquot.pow 2)) hg_cpt hg_sub
    fun r hr ↦ by simp [deriv_div_eq_zero_of_notMem_tsupport hr]

/-- **Core one-dimensional Bessel-pair factorization identity on `(0, R)`**.
For any Bessel solution `HasBesselSolutionOn V W R f` and any `g : ℝ → ℝ` that is `C¹` on
`(0, R)` with compact support contained in `(0, R)`,
$$\int_{(0, R)} V(r) g'(r)^2\,dr =
  \int_{(0, R)} W(r) g(r)^2\,dr
  + \int_{(0, R)} V(r) f(r)^2 \bigl((g / f)'(r)\bigr)^2\,dr.$$ -/
theorem integral_besselPair_eq {V W : ℝ → ℝ} {R : ℝ≥0∞} {f g : ℝ → ℝ}
    (hf : HasBesselSolutionOn V W R f)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, V r * deriv g r ^ 2 =
      (∫ r in openPosInterval R, W r * g r ^ 2) +
        ∫ r in openPosInterval R, V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2 := by
  rcases exists_Icc_subset_openPosInterval_of_tsupport hg_cpt hg_sub with rfl |
    ⟨a, b, -, hab, hIcc, hsub_Ioo⟩
  · simp
  · have hint1 := integrableOn_mul_deriv_sq_openPosInterval hf.1.continuousOn hg hg_cpt hg_sub
    have hint2 := integrableOn_mul_sq_openPosInterval hf.2.1.continuousOn hg.continuousOn hg_cpt
      hg_sub
    have hint3 := integrableOn_mul_besselRemainder_openPosInterval hf.1.continuousOn hf.2.2.1
      hf.2.2.2.1 hg hg_cpt hg_sub
    have hint12 : IntegrableOn (fun r ↦ V r * deriv g r ^ 2 - W r * g r ^ 2)
        (openPosInterval R) volume := hint1.sub hint2
    have hga : g a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ (hsub_Ioo ha).1.ne rfl
    have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ (hsub_Ioo hb).2.ne rfl
    have h_diff_zero :
        ∫ r in openPosInterval R,
          (V r * deriv g r ^ 2 - W r * g r ^ 2 -
            V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2) = 0 := by
      rw [setIntegral_openPosInterval_eq_intervalIntegral hab.le hIcc]
      · rw [intervalIntegral_besselPair_sub_eq hf hab.le hIcc hg, hga, hgb]; ring
      · intro r _ hr_not
        have hr_tsupp : r ∉ tsupport g := fun h ↦ hr_not (hsub_Ioo h)
        obtain ⟨hg0, hdg0⟩ := eq_zero_and_deriv_eq_zero_of_notMem_tsupport hr_tsupp
        simp [hg0, hdg0, deriv_div_eq_zero_of_notMem_tsupport (f := f) hr_tsupp]
    rw [integral_sub hint12 hint3, integral_sub hint1 hint2] at h_diff_zero
    linarith

end BesselFactorization

/-! ### Hyperbolic radial weight transfer and one-dimensional hyperbolic Bessel--Hardy identity -/

section HyperbolicBesselHardy

/-- For `r ∈ openPosInterval R`, `Real.sinh r > 0`. -/
private lemma sinh_pos_of_mem_openPosInterval {R : ℝ≥0∞} {r : ℝ} (hr : r ∈ openPosInterval R) :
    0 < Real.sinh r :=
  Real.sinh_pos_iff.mpr hr.1

/-- Recovering `ContDiffOn ℝ 1 V (openPosInterval R)` from `ContDiffOn ℝ 1 (r^m * V)` on
`openPosInterval R`. -/
private lemma contDiffOn_of_pow_mul {V : ℝ → ℝ} {R : ℝ≥0∞} {m : ℕ}
    (hrV : ContDiffOn ℝ 1 (fun r ↦ r ^ m * V r) (openPosInterval R)) :
    ContDiffOn ℝ 1 V (openPosInterval R) := by
  have hpow : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ m) (openPosInterval R) := contDiffOn_id.pow m
  exact (hrV.div hpow fun r hr ↦ pow_ne_zero m hr.1.ne').congr
    fun r (hr : r ∈ openPosInterval R) ↦ by
      simp only [Pi.div_apply]; field_simp [pow_ne_zero m hr.1.ne']

/-- **Hyperbolic radial weight transfer for Bessel solutions**.
If `f` is a positive Bessel solution for `(r^m V, r^m W)` on `(0, R)` (`m : ℕ`), then `f` is also
a positive Bessel solution for
`(\sinh^m r · V(r), \sinh^m r · (W(r) - m V(r) (f'(r) / f(r)) (\cosh r / \sinh r - 1 / r)))`
on `(0, R)`, without assuming second differentiability of `f` separately from `(r^m V f')'`. -/
theorem hasBesselSolutionOn_sinh_pow {V W : ℝ → ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) R f) :
    HasBesselSolutionOn (fun r ↦ Real.sinh r ^ m * V r)
      (fun r ↦ Real.sinh r ^ m *
        (W r - (m : ℝ) * V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r)))
      R f := by
  rcases hf with ⟨hrV, hrW, hf1, hf_pos, hrVf_diff, heq⟩
  have hopen := isOpen_openPosInterval R
  have hr_ne : ∀ r ∈ openPosInterval R, r ^ m ≠ 0 := fun r hr ↦ pow_ne_zero m hr.1.ne'
  have hsinh_ne : ∀ r ∈ openPosInterval R, Real.sinh r ≠ 0 :=
    fun r hr ↦ (sinh_pos_of_mem_openPosInterval hr).ne'
  have hV := contDiffOn_of_pow_mul hrV
  have hW := contDiffOn_of_pow_mul hrW
  have hsinhV : ContDiffOn ℝ 1 (fun r ↦ Real.sinh r ^ m * V r) (openPosInterval R) :=
    (Real.contDiff_sinh.pow m).contDiffOn.mul hV
  have hrVf_deriv_eq : EqOn (deriv (fun t ↦ t ^ m * V t * deriv f t))
      (fun r ↦ -(r ^ m * W r * f r)) (openPosInterval R) :=
    fun r hr ↦ by dsimp only; linarith [heq r hr]
  have hrVf_c1 : ContDiffOn ℝ 1 (fun t ↦ t ^ m * (V t * deriv f t)) (openPosInterval R) := by
    have hrVf_c1' : ContDiffOn ℝ 1 (fun t ↦ t ^ m * V t * deriv f t) (openPosInterval R) := by
      change ContDiffOn ℝ ((0 : ℕ) + 1) (fun t ↦ t ^ m * V t * deriv f t) (openPosInterval R)
      rw [contDiffOn_succ_iff_deriv_of_isOpen hopen]
      exact ⟨hrVf_diff, by simp, (((hrW.mul hf1).neg).of_le zero_le_one).congr hrVf_deriv_eq⟩
    exact hrVf_c1'.congr fun t _ ↦ (mul_assoc _ _ _).symm
  have hVf_c1 := contDiffOn_of_pow_mul hrVf_c1
  have hWhyp : ContDiffOn ℝ 1
      (fun r ↦ Real.sinh r ^ m *
        (W r - (m : ℝ) * V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r)))
      (openPosInterval R) := by
    have h1 : ContDiffOn ℝ 1 (fun r ↦ (V r * deriv f r) / f r) (openPosInterval R) :=
      hVf_c1.div hf1 fun r hr ↦ (hf_pos r hr).ne'
    have h2 : ContDiffOn ℝ 1 (fun r ↦ Real.cosh r / Real.sinh r - 1 / r) (openPosInterval R) :=
      (Real.contDiff_cosh.contDiffOn.div Real.contDiff_sinh.contDiffOn hsinh_ne).sub
        (contDiffOn_const.div contDiffOn_id fun r hr ↦ hr.1.ne')
    refine ((Real.contDiff_sinh.pow m).contDiffOn.mul
      (hW.sub (((contDiffOn_const (c := (m : ℝ))).mul h1).mul h2))).congr fun r _ ↦ ?_
    change Real.sinh r ^ m *
        (W r - (m : ℝ) * V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r)) =
      Real.sinh r ^ m *
        (W r - (m : ℝ) * (V r * deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r))
    ring
  let Q : ℝ → ℝ := fun t ↦ (Real.sinh t / t) ^ m
  have hdiv_c1 : ContDiffOn ℝ 1 (fun t ↦ Real.sinh t / t) (openPosInterval R) :=
    Real.contDiff_sinh.contDiffOn.div contDiffOn_id fun r hr ↦ hr.1.ne'
  have hQ_c1 : ContDiffOn ℝ 1 Q (openPosInterval R) := hdiv_c1.pow m
  have hprod_eq : EqOn (fun t ↦ Real.sinh t ^ m * V t * deriv f t)
      (fun t ↦ Q t * (t ^ m * V t * deriv f t)) (openPosInterval R) := fun t ht ↦ by
    dsimp only [Q]; rw [div_pow]; field_simp [hr_ne t ht]
  refine ⟨hsinhV, hWhyp, hf1, hf_pos,
    ((hQ_c1.differentiableOn one_ne_zero).mul hrVf_diff).congr hprod_eq, fun r hr ↦ ?_⟩
  have hr0 : r ≠ 0 := hr.1.ne'
  have hs0 : Real.sinh r ≠ 0 := hsinh_ne r hr
  have hf0 : f r ≠ 0 := (hf_pos r hr).ne'
  rw [(Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) hprod_eq).deriv_eq]
  have hquot_at : HasDerivAt (fun t ↦ Real.sinh t / t)
      ((Real.cosh r * r - Real.sinh r * 1) / r ^ 2) r :=
    (Real.hasDerivAt_sinh r).fun_div (hasDerivAt_id' r) hr0
  have hQ_at : HasDerivAt Q
      ((m : ℝ) * (Real.sinh r / r) ^ (m - 1) *
        ((Real.cosh r * r - Real.sinh r * 1) / r ^ 2)) r := by
    convert hquot_at.fun_pow m using 1
  have hrVf_at : HasDerivAt (fun t ↦ t ^ m * V t * deriv f t) (-(r ^ m * W r * f r)) r := by
    have hd := (hrVf_diff.differentiableAt (hopen.mem_nhds hr)).hasDerivAt
    rwa [hrVf_deriv_eq hr] at hd
  rw [(hQ_at.fun_mul hrVf_at).deriv]
  dsimp only [Q]
  rcases m with _ | k
  · simp
  · push_cast
    rw [div_pow, div_pow, pow_succ r k, pow_succ _ k]
    field_simp [hr0, pow_ne_zero k hr0, hs0, hf0]; ring

/-- **One-dimensional hyperbolic Bessel--Hardy identity on `(0, R)`**.
If `(r^m V, r^m W)` admits a positive Bessel solution `f` on `(0, R)` (`m : ℕ`) and `g : ℝ → ℝ` is
`C¹` on `(0, R)` with compact support contained in `(0, R)`, then
$$\int_{(0, R)} V(r) g'(r)^2 \sinh^m r\,dr =
  \int_{(0, R)} W(r) g(r)^2 \sinh^m r\,dr
  + \int_{(0, R)} V(r) f(r)^2 \bigl((g / f)'(r)\bigr)^2 \sinh^m r\,dr
  - m \int_{(0, R)} V(r) \frac{f'(r)}{f(r)}
      \Bigl(\frac{\cosh r}{\sinh r} - \frac{1}{r}\Bigr) g(r)^2 \sinh^m r\,dr.$$ -/
theorem integral_sinh_pow_besselPair_deriv_sq {V W : ℝ → ℝ} {R : ℝ≥0∞} {f g : ℝ → ℝ} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) R f)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, V r * deriv g r ^ 2 * Real.sinh r ^ m =
      (∫ r in openPosInterval R, W r * g r ^ 2 * Real.sinh r ^ m) +
        (∫ r in openPosInterval R,
          V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2 * Real.sinh r ^ m) -
        (m : ℝ) * ∫ r in openPosInterval R,
          V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
            g r ^ 2 * Real.sinh r ^ m := by
  have h_id := integral_besselPair_eq (hasBesselSolutionOn_sinh_pow hf) hg hg_cpt hg_sub
  have hV_cont := (contDiffOn_of_pow_mul hf.1).continuousOn
  have hW_cont := (contDiffOn_of_pow_mul hf.2.1).continuousOn
  have hdf_cont := continuousOn_deriv_of_contDiffOn_one (isOpen_openPosInterval R) hf.2.2.1
  have hsinh_cont : ContinuousOn (fun r ↦ Real.sinh r ^ m) (openPosInterval R) :=
    (Real.continuous_sinh.pow m).continuousOn
  have hcoth_cont : ContinuousOn (fun r ↦ Real.cosh r / Real.sinh r - 1 / r)
      (openPosInterval R) :=
    (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
      fun r hr ↦ (sinh_pos_of_mem_openPosInterval hr).ne').sub
      (continuousOn_const.div continuousOn_id fun r hr ↦ hr.1.ne')
  have hint_W : IntegrableOn (fun r ↦ W r * g r ^ 2 * Real.sinh r ^ m)
      (openPosInterval R) volume :=
    (integrableOn_mul_sq_openPosInterval (hW_cont.mul hsinh_cont) hg.continuousOn hg_cpt
      hg_sub).congr_fun (fun r _ ↦ by simp only [Pi.mul_apply]; ring)
      (measurableSet_openPosInterval R)
  have hK_corr : ContinuousOn
      (fun r ↦ V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) * Real.sinh r ^ m)
      (openPosInterval R) :=
    ((hV_cont.mul (hdf_cont.div hf.2.2.1.continuousOn fun r hr ↦ (hf.2.2.2.1 r hr).ne')).mul
      hcoth_cont).mul hsinh_cont
  have hint_corr : IntegrableOn
      (fun r ↦ V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
        g r ^ 2 * Real.sinh r ^ m) (openPosInterval R) volume :=
    (integrableOn_mul_sq_openPosInterval hK_corr hg.continuousOn hg_cpt hg_sub).congr_fun
      (fun r _ ↦ by dsimp only; ring) (measurableSet_openPosInterval R)
  have hint_corr_m : IntegrableOn
      (fun r ↦ (m : ℝ) * (V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
        g r ^ 2 * Real.sinh r ^ m)) (openPosInterval R) volume :=
    hint_corr.const_mul (m : ℝ)
  have hL : (∫ r in openPosInterval R, Real.sinh r ^ m * V r * deriv g r ^ 2) =
      ∫ r in openPosInterval R, V r * deriv g r ^ 2 * Real.sinh r ^ m :=
    setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ by ring
  have hR2 : (∫ r in openPosInterval R,
        Real.sinh r ^ m * V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2) =
      ∫ r in openPosInterval R,
        V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2 * Real.sinh r ^ m :=
    setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ by ring
  have hR1 : (∫ r in openPosInterval R,
        Real.sinh r ^ m *
          (W r - (m : ℝ) * V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r)) *
          g r ^ 2) =
      (∫ r in openPosInterval R, W r * g r ^ 2 * Real.sinh r ^ m) -
        (m : ℝ) * ∫ r in openPosInterval R,
          V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
            g r ^ 2 * Real.sinh r ^ m := by
    symm
    rw [← integral_const_mul, ← integral_sub hint_W hint_corr_m]
    exact setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ by ring
  rw [hL, hR1, hR2] at h_id
  linarith

/-- General integration-by-parts vanishing helper: if `H : ℝ → ℝ` has derivative `F` on
`openPosInterval R`, `F` is continuous on `openPosInterval R`, and both `H` and `F` vanish outside
`tsupport g` for a compactly supported `g` with `tsupport g ⊆ openPosInterval R`, then
`∫ r in openPosInterval R, F r = 0`. -/
private lemma setIntegral_openPosInterval_eq_zero_of_hasDerivAt {R : ℝ≥0∞} {H F : ℝ → ℝ}
    {g : ℝ → ℝ} (hg_cpt : HasCompactSupport g) (hg_sub : tsupport g ⊆ openPosInterval R)
    (hH_deriv : ∀ r ∈ openPosInterval R, HasDerivAt H (F r) r)
    (hF_cont : ContinuousOn F (openPosInterval R))
    (hH_zero : ∀ r, r ∉ tsupport g → H r = 0)
    (hF_zero : ∀ r, r ∉ tsupport g → F r = 0) :
    ∫ r in openPosInterval R, F r = 0 := by
  rcases exists_Icc_subset_openPosInterval_of_tsupport hg_cpt hg_sub with rfl |
    ⟨a, b, -, hab, hIcc, hsub_Ioo⟩
  · rw [setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ hF_zero r (by simp)]
    simp
  · rw [setIntegral_openPosInterval_eq_intervalIntegral hab.le hIcc
      (fun r _ hr_not ↦ hF_zero r fun h ↦ hr_not (hsub_Ioo h)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hH_deriv r (hIcc (by rwa [uIcc_of_le hab.le] at hr)))
        (hF_cont.mono (by rw [uIcc_of_le hab.le]; exact hIcc)).intervalIntegrable,
      hH_zero b (fun hb ↦ (hsub_Ioo hb).2.ne rfl),
      hH_zero a (fun ha ↦ (hsub_Ioo ha).1.ne rfl), sub_self]

/-- **One-dimensional hyperbolic radial Laplacian squaring identity on `(0, R)`**.
For `V ∈ C¹(0, R)`, `m : ℕ`, and `a ∈ C²(0, R)` with compact support contained in `(0, R)`,
$$\int_{(0, R)} V(r) \Bigl(a''(r) + m \frac{\cosh r}{\sinh r} a'(r)\Bigr)^2 \sinh^m r\,dr
  = \int_{(0, R)} V(r) a''(r)^2 \sinh^m r\,dr
    + m \int_{(0, R)} \Bigl(\frac{V(r)}{\sinh^2 r} - V'(r) \frac{\cosh r}{\sinh r}\Bigr)
        a'(r)^2 \sinh^m r\,dr.$$ -/
theorem integral_sinh_pow_radialLaplacian_sq {V a : ℝ → ℝ} {R : ℝ≥0∞} (m : ℕ)
    (hV : ContDiffOn ℝ 1 V (openPosInterval R))
    (ha : ContDiffOn ℝ 2 a (openPosInterval R))
    (ha_cpt : HasCompactSupport a)
    (ha_sub : tsupport a ⊆ openPosInterval R) :
    ∫ r in openPosInterval R,
        V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) ^ 2 *
          Real.sinh r ^ m =
      (∫ r in openPosInterval R, V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m) +
        (m : ℝ) * ∫ r in openPosInterval R,
          (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            deriv a r ^ 2 * Real.sinh r ^ m := by
  have hopen := isOpen_openPosInterval R
  have hsinh_ne : ∀ r ∈ openPosInterval R, Real.sinh r ≠ 0 :=
    fun r hr ↦ (sinh_pos_of_mem_openPosInterval hr).ne'
  have hda_c1 : ContDiffOn ℝ 1 (deriv a) (openPosInterval R) :=
    ha.deriv_of_isOpen hopen (by norm_num)
  have hdda_cont := continuousOn_deriv_of_contDiffOn_one hopen hda_c1
  have hdV_cont := continuousOn_deriv_of_contDiffOn_one hopen hV
  let H : ℝ → ℝ := fun r ↦ V r * deriv a r ^ 2 * (Real.cosh r / Real.sinh r) * Real.sinh r ^ m
  let F : ℝ → ℝ := fun r ↦
    deriv V r * (Real.cosh r / Real.sinh r) * deriv a r ^ 2 * Real.sinh r ^ m +
      2 * V r * deriv (deriv a) r * deriv a r * (Real.cosh r / Real.sinh r) * Real.sinh r ^ m +
      ((m : ℝ) * (Real.cosh r / Real.sinh r) ^ 2 - 1 / Real.sinh r ^ 2) *
        V r * deriv a r ^ 2 * Real.sinh r ^ m
  have hH_deriv : ∀ r ∈ openPosInterval R, HasDerivAt H (F r) r := by
    intro r hr
    have hs0 : Real.sinh r ≠ 0 := hsinh_ne r hr
    have hnhd := hopen.mem_nhds hr
    have hV_at := ((hV.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hda_at := ((hda_c1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hda2_at : HasDerivAt (fun t ↦ deriv a t ^ 2) (2 * deriv a r * deriv (deriv a) r) r := by
      convert hda_at.fun_pow 2 using 1; ring
    have hcoth_at := (Real.hasDerivAt_cosh r).fun_div (Real.hasDerivAt_sinh r) hs0
    have hsinh_at : HasDerivAt (fun t ↦ Real.sinh t ^ m)
        ((m : ℝ) * Real.sinh r ^ (m - 1) * Real.cosh r) r := by
      convert (Real.hasDerivAt_sinh r).fun_pow m using 1
    convert ((hV_at.fun_mul hda2_at).fun_mul hcoth_at).fun_mul hsinh_at using 1
    dsimp only [F]
    have h_hyp := Real.cosh_sq_sub_sinh_sq r
    rcases m with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_sub, pow_zero, mul_one]
      field_simp [hs0]
      linear_combination (V r * deriv a r ^ 2) * h_hyp
    · push_cast
      rw [pow_succ _ k]
      field_simp [hs0]
      linear_combination (V r * deriv a r ^ 2) * h_hyp
  have hsinh_cont : ContinuousOn (fun r ↦ Real.sinh r ^ m) (openPosInterval R) :=
    (Real.continuous_sinh.pow m).continuousOn
  have hcoth_cont : ContinuousOn (fun r ↦ Real.cosh r / Real.sinh r) (openPosInterval R) :=
    Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn hsinh_ne
  have hcsch_cont : ContinuousOn (fun r ↦ 1 / Real.sinh r ^ 2) (openPosInterval R) :=
    continuousOn_const.div (Real.continuous_sinh.pow 2).continuousOn fun r hr ↦
      pow_ne_zero 2 (hsinh_ne r hr)
  have hF_cont : ContinuousOn F (openPosInterval R) :=
    (((hdV_cont.mul hcoth_cont).mul (hda_c1.continuousOn.pow 2)).mul hsinh_cont).add
      (((((continuousOn_const (c := (2 : ℝ))).mul hV.continuousOn).mul hdda_cont).mul
        hda_c1.continuousOn).mul hcoth_cont |>.mul hsinh_cont) |>.add
      ((((((continuousOn_const (c := (m : ℝ))).mul (hcoth_cont.pow 2)).sub hcsch_cont).mul
        hV.continuousOn).mul (hda_c1.continuousOn.pow 2)).mul hsinh_cont)
  have hF_int_zero : ∫ r in openPosInterval R, F r = 0 :=
    setIntegral_openPosInterval_eq_zero_of_hasDerivAt ha_cpt ha_sub hH_deriv hF_cont
      (fun r hr ↦ by simp [H, (eq_zero_deriv_two_of_notMem_tsupport hr).2.1])
      (fun r hr ↦ by
        obtain ⟨-, h1, h2⟩ := eq_zero_deriv_two_of_notMem_tsupport hr
        simp [F, h1, h2])
  have hint_lhs : IntegrableOn
      (fun r ↦ V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) ^ 2 *
        Real.sinh r ^ m) (openPosInterval R) volume :=
    integrableOn_openPosInterval_of_compact_zero
      ((hV.continuousOn.mul ((hdda_cont.add (((continuousOn_const (c := (m : ℝ))).mul
        hcoth_cont).mul hda_c1.continuousOn)).pow 2)).mul hsinh_cont) ha_cpt ha_sub fun r hr ↦ by
          obtain ⟨-, h1, h2⟩ := eq_zero_deriv_two_of_notMem_tsupport hr; simp [h1, h2]
  have hint_r1 : IntegrableOn (fun r ↦ V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m)
      (openPosInterval R) volume :=
    integrableOn_openPosInterval_of_compact_zero
      ((hV.continuousOn.mul (hdda_cont.pow 2)).mul hsinh_cont) ha_cpt ha_sub
      fun r hr ↦ by simp [(eq_zero_deriv_two_of_notMem_tsupport hr).2.2]
  have hint_r2 : IntegrableOn
      (fun r ↦ (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
        deriv a r ^ 2 * Real.sinh r ^ m) (openPosInterval R) volume :=
    integrableOn_openPosInterval_of_compact_zero
      ((((hV.continuousOn.div (Real.continuous_sinh.pow 2).continuousOn
        fun r hr ↦ pow_ne_zero 2 (hsinh_ne r hr)).sub (hdV_cont.mul hcoth_cont)).mul
        (hda_c1.continuousOn.pow 2)).mul hsinh_cont) ha_cpt ha_sub
      fun r hr ↦ by simp [(eq_zero_deriv_two_of_notMem_tsupport hr).2.1]
  have hint_r2m : IntegrableOn
      (fun r ↦ (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
        deriv a r ^ 2 * Real.sinh r ^ m)) (openPosInterval R) volume :=
    hint_r2.const_mul (m : ℝ)
  have hint_rhs : IntegrableOn
      (fun r ↦ V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m +
        (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
          deriv a r ^ 2 * Real.sinh r ^ m)) (openPosInterval R) volume :=
    hint_r1.add hint_r2m
  have h_lhs_eq :
      (∫ r in openPosInterval R, V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m) +
        (m : ℝ) * (∫ r in openPosInterval R,
          (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            deriv a r ^ 2 * Real.sinh r ^ m) =
      ∫ r in openPosInterval R,
        (V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m +
          (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            deriv a r ^ 2 * Real.sinh r ^ m)) := by
    rw [← integral_const_mul, ← integral_add hint_r1 hint_r2m]
  have h_diff_eq :
      (∫ r in openPosInterval R,
          V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) ^ 2 *
            Real.sinh r ^ m) -
        (∫ r in openPosInterval R,
          (V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m +
            (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
              deriv a r ^ 2 * Real.sinh r ^ m))) =
        (m : ℝ) * ∫ r in openPosInterval R, F r := by
    rw [← integral_sub hint_lhs hint_rhs,
      setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ (by dsimp [F]; ring :
        V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) ^ 2 *
            Real.sinh r ^ m -
          (V r * deriv (deriv a) r ^ 2 * Real.sinh r ^ m +
            (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
              deriv a r ^ 2 * Real.sinh r ^ m)) = (m : ℝ) * F r),
      integral_const_mul]
  rw [hF_int_zero, mul_zero, ← h_lhs_eq] at h_diff_eq
  linarith

/-- **One-dimensional hyperbolic radial Rellich identity on `(0, R)`**.
Combining `integral_sinh_pow_radialLaplacian_sq` with `integral_sinh_pow_besselPair_deriv_sq`
applied to `g = deriv a`, for any Bessel solution `f` of `(r^m V, r^m W)` on `(0, R)` and any
`a ∈ C²(0, R)` with compact support contained in `(0, R)`,
$$\begin{aligned}
  &\int_{(0, R)} V \Bigl(a'' + m \frac{\cosh r}{\sinh r} a'\Bigr)^2 \sinh^m r\,dr \\
  &\quad = \int_{(0, R)} W (a')^2 \sinh^m r\,dr
    + m \int_{(0, R)} \Bigl(\frac{V}{\sinh^2 r} - V' \frac{\cosh r}{\sinh r}\Bigr)
        (a')^2 \sinh^m r\,dr \\
  &\qquad - m \int_{(0, R)} V \frac{f'}{f}
        \Bigl(\frac{\cosh r}{\sinh r} - \frac{1}{r}\Bigr) (a')^2 \sinh^m r\,dr
    + \int_{(0, R)} V f^2 \bigl((a' / f)'\bigr)^2 \sinh^m r\,dr.
\end{aligned}$$ -/
theorem integral_sinh_pow_besselPair_radialRellich_eq {V W f a : ℝ → ℝ} {R : ℝ≥0∞} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) R f)
    (ha : ContDiffOn ℝ 2 a (openPosInterval R))
    (ha_cpt : HasCompactSupport a)
    (ha_sub : tsupport a ⊆ openPosInterval R) :
    ∫ r in openPosInterval R,
        V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) ^ 2 *
          Real.sinh r ^ m =
      (∫ r in openPosInterval R, W r * deriv a r ^ 2 * Real.sinh r ^ m) +
        (m : ℝ) * (∫ r in openPosInterval R,
          (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            deriv a r ^ 2 * Real.sinh r ^ m) -
        (m : ℝ) * (∫ r in openPosInterval R,
          V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
            deriv a r ^ 2 * Real.sinh r ^ m) +
        ∫ r in openPosInterval R,
          V r * f r ^ 2 * deriv (fun t ↦ deriv a t / f t) r ^ 2 * Real.sinh r ^ m := by
  have hV := contDiffOn_of_pow_mul hf.1
  have hda : ContDiffOn ℝ 1 (deriv a) (openPosInterval R) :=
    ha.deriv_of_isOpen (isOpen_openPosInterval R) (by norm_num)
  have hda_sub_tsupp : tsupport (deriv a) ⊆ tsupport a :=
    closure_minimal (fun r hr ↦ by
      by_contra hra; exact hr (eq_zero_and_deriv_eq_zero_of_notMem_tsupport hra).2)
      (isClosed_tsupport a)
  have hda_cpt : HasCompactSupport (deriv a) :=
    IsCompact.of_isClosed_subset ha_cpt (isClosed_tsupport _) hda_sub_tsupp
  rw [integral_sinh_pow_radialLaplacian_sq m hV ha ha_cpt ha_sub,
    integral_sinh_pow_besselPair_deriv_sq hf hda hda_cpt (hda_sub_tsupp.trans ha_sub)]
  ring

end HyperbolicBesselHardy

/-! ### One-dimensional non-radial angular mode remainder identity on `(0, ∞)` -/

section AngularModeRemainder

private lemma integrableOn_Ioi_of_tsupport {F a : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0))
    (ha_cpt : HasCompactSupport a) (ha_sub : tsupport a ⊆ Ioi 0)
    (hz : ∀ r, r ∉ tsupport a → F r = 0) :
    IntegrableOn F (Ioi 0) volume := by
  rw [← openPosInterval_top]
  exact integrableOn_openPosInterval_of_compact_zero (by rwa [openPosInterval_top])
    ha_cpt (by rwa [openPosInterval_top]) hz

private lemma integrableOn_Ioi_weight_mul_sq_div_sinh_pow {K a : ℝ → ℝ} (k m : ℕ)
    (hK : ContinuousOn K (Ioi 0)) (ha : ContDiffOn ℝ 1 a (Ioi 0))
    (ha_cpt : HasCompactSupport a) (ha_sub : tsupport a ⊆ Ioi 0) :
    IntegrableOn (fun r ↦ K r * (a r ^ 2 / Real.sinh r ^ k) * Real.sinh r ^ m) (Ioi 0) volume :=
  integrableOn_Ioi_of_tsupport
    ((hK.mul ((ha.continuousOn.pow 2).div (Real.continuous_sinh.continuousOn.pow k)
      fun r hr ↦ pow_ne_zero k (Real.sinh_pos_iff.mpr hr).ne')).mul
      (Real.continuous_sinh.continuousOn.pow m))
    ha_cpt ha_sub fun r hr ↦ by simp [image_eq_zero_of_notMem_tsupport hr]

private lemma continuousOn_angularPotential {V : ℝ → ℝ} (m : ℕ) (hV : ContDiffOn ℝ 2 V (Ioi 0)) :
    ContinuousOn (fun r ↦ 3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
      ((m : ℝ) - 3) * V r) (Ioi 0) := by
  have hdV_c1 : ContDiffOn ℝ 1 (deriv V) (Ioi 0) := hV.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddV_cont := continuousOn_deriv_of_contDiffOn_one isOpen_Ioi hdV_c1
  have hcoth : ContinuousOn (fun r ↦ Real.cosh r / Real.sinh r) (Ioi 0) :=
    Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
      fun r hr ↦ (Real.sinh_pos_iff.mpr hr).ne'
  exact ((((continuousOn_const (c := (3 : ℝ))).mul hdV_c1.continuousOn).mul hcoth).sub
    hddV_cont).add ((continuousOn_const (c := (m : ℝ) - 3)).mul (hV.of_le one_le_two).continuousOn)

/-- Combined radial integration-by-parts identity for non-radial spherical harmonic modes on
`(0, ∞)`, eliminating `a''` and `a'` cross terms in favor of `(a / \sinh)'` and `a²` weights
valid for every `m : ℕ` without natural-number subtraction. -/
private lemma integral_Ioi_angular_ibp_combined {V a : ℝ → ℝ} (m : ℕ)
    (hV : ContDiffOn ℝ 2 V (Ioi 0))
    (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (ha_cpt : HasCompactSupport a)
    (ha_sub : tsupport a ⊆ Ioi 0) :
    ∫ r in Ioi (0 : ℝ),
        ((-2 * V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
            (a r / Real.sinh r ^ 2) -
          (m : ℝ) * (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            (a r ^ 2 / Real.sinh r ^ 2) -
          V r * (deriv a r ^ 2 / Real.sinh r ^ 2)) * Real.sinh r ^ m) =
      ∫ r in Ioi (0 : ℝ),
        ((V r * deriv (fun t ↦ a t / Real.sinh t) r ^ 2 -
          4 * V r * (a r ^ 2 / Real.sinh r ^ 4) +
          (3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2)) * Real.sinh r ^ m) := by
  have ha_sub' : tsupport a ⊆ openPosInterval ⊤ := by rwa [openPosInterval_top]
  have hs_ne : ∀ r ∈ Ioi (0 : ℝ), Real.sinh r ≠ 0 := fun r hr ↦ (Real.sinh_pos_iff.mpr hr).ne'
  have hV1 : ContDiffOn ℝ 1 V (Ioi 0) := hV.of_le one_le_two
  have hdV_c1 : ContDiffOn ℝ 1 (deriv V) (Ioi 0) := hV.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have ha1 : ContDiffOn ℝ 1 a (Ioi 0) := ha.of_le one_le_two
  have hda_c1 : ContDiffOn ℝ 1 (deriv a) (Ioi 0) := ha.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdda_cont := continuousOn_deriv_of_contDiffOn_one isOpen_Ioi hda_c1
  have hquot_deriv : ∀ r ∈ Ioi (0 : ℝ),
      deriv (fun t ↦ a t / Real.sinh t) r =
        (deriv a r * Real.sinh r - a r * Real.cosh r) / Real.sinh r ^ 2 := fun r hr ↦
    (((ha1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt.div (Real.hasDerivAt_sinh r) (hs_ne r hr)).deriv
  let H : ℝ → ℝ := fun r ↦
    (-2 * V r * a r * deriv a r / Real.sinh r ^ 2 +
      deriv V r * a r ^ 2 / Real.sinh r ^ 2 -
      V r * a r ^ 2 * Real.cosh r / Real.sinh r ^ 3) * Real.sinh r ^ m
  let L : ℝ → ℝ := fun r ↦
    (-2 * V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
        (a r / Real.sinh r ^ 2) -
      (m : ℝ) * (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
        (a r ^ 2 / Real.sinh r ^ 2) -
      V r * (deriv a r ^ 2 / Real.sinh r ^ 2)) * Real.sinh r ^ m
  let R_fn : ℝ → ℝ := fun r ↦
    (V r * deriv (fun t ↦ a t / Real.sinh t) r ^ 2 -
      4 * V r * (a r ^ 2 / Real.sinh r ^ 4) +
      (3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
        ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2)) * Real.sinh r ^ m
  have hH_deriv : ∀ r ∈ openPosInterval ⊤, HasDerivAt H (L r - R_fn r) r := by
    intro r hr
    rw [openPosInterval_top] at hr
    have hs0 : Real.sinh r ≠ 0 := hs_ne r hr
    have hnhd := isOpen_Ioi.mem_nhds hr
    have hV_at := ((hV1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hdV_at := ((hdV_c1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have ha_at := ((ha1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hda_at := ((hda_c1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have ha2_at : HasDerivAt (fun t ↦ a t ^ 2) (2 * a r * deriv a r) r := by
      convert ha_at.fun_pow 2 using 1; ring
    have hs2_at : HasDerivAt (fun t ↦ Real.sinh t ^ 2) (2 * Real.sinh r * Real.cosh r) r := by
      convert (Real.hasDerivAt_sinh r).fun_pow 2 using 1; ring
    have hs3_at : HasDerivAt (fun t ↦ Real.sinh t ^ 3) (3 * Real.sinh r ^ 2 * Real.cosh r) r := by
      convert (Real.hasDerivAt_sinh r).fun_pow 3 using 1
    have hsm_at : HasDerivAt (fun t ↦ Real.sinh t ^ m)
        ((m : ℝ) * Real.sinh r ^ (m - 1) * Real.cosh r) r := by
      convert (Real.hasDerivAt_sinh r).fun_pow m using 1
    have ht1 := (((hV_at.const_mul (-2)).fun_mul ha_at).fun_mul hda_at).fun_div
      hs2_at (pow_ne_zero 2 hs0)
    have ht2 := (hdV_at.fun_mul ha2_at).fun_div hs2_at (pow_ne_zero 2 hs0)
    have ht3 := ((hV_at.fun_mul ha2_at).fun_mul (Real.hasDerivAt_cosh r)).fun_div
      hs3_at (pow_ne_zero 3 hs0)
    convert ((ht1.fun_add ht2).fun_sub ht3).fun_mul hsm_at using 1
    dsimp only [L, R_fn]
    rw [hquot_deriv r hr]
    have h_hyp := Real.cosh_sq_sub_sinh_sq r
    rcases m with _ | k
    · simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_sub]
      field_simp [hs0]
      linear_combination -(4 * V r * a r ^ 2) * h_hyp
    · push_cast
      rw [pow_succ _ k]
      field_simp [hs0]
      linear_combination V r * a r ^ 2 * ((k : ℝ) - 3) * h_hyp
  have hs_cont : ContinuousOn Real.sinh (Ioi 0) := Real.continuous_sinh.continuousOn
  have hc_cont : ContinuousOn Real.cosh (Ioi 0) := Real.continuous_cosh.continuousOn
  have hsm_cont : ContinuousOn (fun r ↦ Real.sinh r ^ m) (Ioi 0) := hs_cont.pow m
  have hcoth_cont : ContinuousOn (fun r ↦ Real.cosh r / Real.sinh r) (Ioi 0) :=
    hc_cont.div hs_cont hs_ne
  have hs2_ne : ∀ r ∈ Ioi (0 : ℝ), Real.sinh r ^ 2 ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hs_ne r hr)
  have hs4_ne : ∀ r ∈ Ioi (0 : ℝ), Real.sinh r ^ 4 ≠ 0 := fun r hr ↦ pow_ne_zero 4 (hs_ne r hr)
  have hL_cont : ContinuousOn L (Ioi 0) :=
    ((((((continuousOn_const (c := (-2 : ℝ))).mul hV1.continuousOn).mul
      (hdda_cont.add (((continuousOn_const (c := (m : ℝ))).mul hcoth_cont).mul
        hda_c1.continuousOn))).mul
      (ha1.continuousOn.div (hs_cont.pow 2) hs2_ne)).sub
      (((continuousOn_const (c := (m : ℝ))).mul ((hV1.continuousOn.div (hs_cont.pow 2) hs2_ne).sub
        (hdV_c1.continuousOn.mul hcoth_cont))).mul
        ((ha1.continuousOn.pow 2).div (hs_cont.pow 2) hs2_ne))).sub
      (hV1.continuousOn.mul ((hda_c1.continuousOn.pow 2).div (hs_cont.pow 2) hs2_ne))).mul hsm_cont
  have hquot_cont : ContinuousOn (deriv (fun t ↦ a t / Real.sinh t)) (Ioi 0) :=
    (((hda_c1.continuousOn.mul hs_cont).sub (ha1.continuousOn.mul hc_cont)).div
      (hs_cont.pow 2) hs2_ne).congr hquot_deriv
  have hR_cont : ContinuousOn R_fn (Ioi 0) :=
    (((hV1.continuousOn.mul (hquot_cont.pow 2)).sub
      (((continuousOn_const (c := (4 : ℝ))).mul hV1.continuousOn).mul
        ((ha1.continuousOn.pow 2).div (hs_cont.pow 4) hs4_ne))).add
      ((continuousOn_angularPotential m hV).mul
        ((ha1.continuousOn.pow 2).div (hs_cont.pow 2) hs2_ne))).mul hsm_cont
  have hL_zero : ∀ r, r ∉ tsupport a → L r = 0 := fun r hr ↦ by
    obtain ⟨h0, h1, h2⟩ := eq_zero_deriv_two_of_notMem_tsupport hr
    simp [L, h0, h1, h2]
  have hR_zero : ∀ r, r ∉ tsupport a → R_fn r = 0 := fun r hr ↦ by
    simp [R_fn, image_eq_zero_of_notMem_tsupport hr,
      deriv_div_eq_zero_of_notMem_tsupport (f := Real.sinh) hr]
  have h_int_zero : ∫ r in openPosInterval ⊤, (L r - R_fn r) = 0 :=
    setIntegral_openPosInterval_eq_zero_of_hasDerivAt ha_cpt ha_sub' hH_deriv
      (by rw [openPosInterval_top]; exact hL_cont.sub hR_cont)
      (fun r hr ↦ by
        obtain ⟨h0, h1, -⟩ := eq_zero_deriv_two_of_notMem_tsupport hr
        simp [H, h0, h1])
      (fun r hr ↦ by simp [hL_zero r hr, hR_zero r hr])
  have hint_L := integrableOn_openPosInterval_of_compact_zero
    (by rwa [openPosInterval_top]) ha_cpt ha_sub' hL_zero
  have hint_R := integrableOn_openPosInterval_of_compact_zero
    (by rwa [openPosInterval_top]) ha_cpt ha_sub' hR_zero
  rw [integral_sub hint_L hint_R, openPosInterval_top] at h_int_zero
  linarith

/-- **One-dimensional non-radial angular mode remainder identity on `(0, ∞)`**.
Let `(r^m V, r^m W)` admit a positive Bessel solution `f` on `(0, ∞)` (`m : ℕ`), let
`V ∈ C²(0, ∞)`, let `a ∈ C²(0, ∞)` have compact support contained in `(0, ∞)`, and let `lam : ℝ`
be any real parameter. Then the angular mode discrepancy satisfies the exact identity
$$\begin{aligned}
  &\lambda^2 \int_{(0, \infty)} V(r) \frac{a(r)^2}{\sinh^4 r} \sinh^m r\,dr
    - 2\lambda \int_{(0, \infty)} V(r)
        \Bigl(a''(r) + m \frac{\cosh r}{\sinh r} a'(r)\Bigr)
        \frac{a(r)}{\sinh^2 r} \sinh^m r\,dr \\
  &\quad - \lambda \int_{(0, \infty)} W(r) \frac{a(r)^2}{\sinh^2 r} \sinh^m r\,dr
    - m \lambda \int_{(0, \infty)}
        \Bigl(\frac{V(r)}{\sinh^2 r} - V'(r) \frac{\cosh r}{\sinh r}\Bigr)
        \frac{a(r)^2}{\sinh^2 r} \sinh^m r\,dr \\
  &\quad - \lambda \int_{(0, \infty)} V(r) \frac{a'(r)^2}{\sinh^2 r} \sinh^m r\,dr
    + m \lambda \int_{(0, \infty)} V(r) \frac{f'(r)}{f(r)}
        \Bigl(\frac{\cosh r}{\sinh r} - \frac{1}{r}\Bigr)
        \frac{a(r)^2}{\sinh^2 r} \sinh^m r\,dr \\
  &= \lambda \Biggl[
      (\lambda - 4) \int_{(0, \infty)} V(r) \frac{a(r)^2}{\sinh^4 r} \sinh^m r\,dr \\
  &\qquad + \int_{(0, \infty)}
        \Bigl(3 V'(r) \frac{\cosh r}{\sinh r} - V''(r) + (m - 3) V(r)\Bigr)
        \frac{a(r)^2}{\sinh^2 r} \sinh^m r\,dr \\
  &\qquad + \int_{(0, \infty)} V(r) f(r)^2
        \Bigl(\Bigl(\frac{a}{f \cdot \sinh}\Bigr)'(r)\Bigr)^2 \sinh^m r\,dr
    \Biggr].
\end{aligned}$$ -/
theorem integral_Ioi_angularModeRemainder_eq {V W f a : ℝ → ℝ} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) ⊤ f)
    (hV : ContDiffOn ℝ 2 V (Ioi 0)) (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (ha_cpt : HasCompactSupport a) (ha_sub : tsupport a ⊆ Ioi 0) (lam : ℝ) :
    lam ^ 2 * (∫ r in Ioi (0 : ℝ), V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m) -
        2 * lam * (∫ r in Ioi (0 : ℝ),
          V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
            (a r / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        lam * (∫ r in Ioi (0 : ℝ), W r * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        (m : ℝ) * lam * (∫ r in Ioi (0 : ℝ),
          (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        lam * (∫ r in Ioi (0 : ℝ), V r * (deriv a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) +
        (m : ℝ) * lam * (∫ r in Ioi (0 : ℝ),
          V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
            (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) =
      lam * ((lam - 4) *
          (∫ r in Ioi (0 : ℝ), V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m) +
        (∫ r in Ioi (0 : ℝ),
          (3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) +
        ∫ r in Ioi (0 : ℝ),
          V r * f r ^ 2 * deriv (fun t ↦ a t / (f t * Real.sinh t)) r ^ 2 *
            Real.sinh r ^ m) := by
  have ha_sub' : tsupport a ⊆ openPosInterval ⊤ := by rwa [openPosInterval_top]
  have hs_ne : ∀ r ∈ Ioi (0 : ℝ), Real.sinh r ≠ 0 := fun r hr ↦ (Real.sinh_pos_iff.mpr hr).ne'
  let b : ℝ → ℝ := fun r ↦ a r / Real.sinh r
  have ha1 : ContDiffOn ℝ 1 a (Ioi 0) := ha.of_le one_le_two
  have hb_c1 : ContDiffOn ℝ 1 b (openPosInterval ⊤) := by
    rw [openPosInterval_top]; exact ha1.div Real.contDiff_sinh.contDiffOn hs_ne
  have hb_sub_tsupp : tsupport b ⊆ tsupport a :=
    closure_minimal (fun r hr ↦ subset_tsupport a fun ha0 ↦ hr (by simp [b, ha0]))
      (isClosed_tsupport a)
  have hb_cpt : HasCompactSupport b :=
    IsCompact.of_isClosed_subset ha_cpt (isClosed_tsupport _) hb_sub_tsupp
  have hb_hardy := integral_sinh_pow_besselPair_deriv_sq hf hb_c1 hb_cpt
    (hb_sub_tsupp.trans ha_sub')
  rw [openPosInterval_top] at hb_hardy
  have hb_sq_eq : ∀ r : ℝ, b r ^ 2 = a r ^ 2 / Real.sinh r ^ 2 := fun r ↦ div_pow (a r) _ 2
  have hb_quot_eq : (fun t ↦ b t / f t) = fun t ↦ a t / (f t * Real.sinh t) := by
    ext t; dsimp only [b]; rw [div_div, mul_comm]
  simp_rw [hb_sq_eq, hb_quot_eq] at hb_hardy
  have h_ibp := integral_Ioi_angular_ibp_combined m hV ha ha_cpt ha_sub
  have hs_cont : ContinuousOn Real.sinh (Ioi 0) := Real.continuous_sinh.continuousOn
  have hcoth_cont : ContinuousOn (fun r ↦ Real.cosh r / Real.sinh r) (Ioi 0) :=
    Real.continuous_cosh.continuousOn.div hs_cont hs_ne
  have hs2_ne : ∀ r ∈ Ioi (0 : ℝ), Real.sinh r ^ 2 ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hs_ne r hr)
  have hV1 : ContDiffOn ℝ 1 V (Ioi 0) := hV.of_le one_le_two
  have hdV_c1 : ContDiffOn ℝ 1 (deriv V) (Ioi 0) := hV.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hda_c1 : ContDiffOn ℝ 1 (deriv a) (Ioi 0) := ha.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdda_cont := continuousOn_deriv_of_contDiffOn_one isOpen_Ioi hda_c1
  have hi_cross : IntegrableOn
      (fun r ↦ V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
        (a r / Real.sinh r ^ 2) * Real.sinh r ^ m) (Ioi 0) volume :=
    integrableOn_Ioi_of_tsupport
      (((hV1.continuousOn.mul
        (hdda_cont.add (((continuousOn_const (c := (m : ℝ))).mul hcoth_cont).mul
          hda_c1.continuousOn))).mul
        (ha1.continuousOn.div (hs_cont.pow 2) hs2_ne)).mul (hs_cont.pow m)) ha_cpt ha_sub
      fun r hr ↦ by simp [(eq_zero_deriv_two_of_notMem_tsupport hr).1]
  have hi_mV : IntegrableOn
      (fun r ↦ (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
        (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) (Ioi 0) volume :=
    integrableOn_Ioi_weight_mul_sq_div_sinh_pow 2 m
      ((hV1.continuousOn.div (hs_cont.pow 2) hs2_ne).sub (hdV_c1.continuousOn.mul hcoth_cont))
      ha1 ha_cpt ha_sub
  have hi_da2 : IntegrableOn (fun r ↦ V r * (deriv a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m)
      (Ioi 0) volume :=
    integrableOn_Ioi_of_tsupport
      ((hV1.continuousOn.mul ((hda_c1.continuousOn.pow 2).div (hs_cont.pow 2) hs2_ne)).mul
        (hs_cont.pow m)) ha_cpt ha_sub
      fun r hr ↦ by simp [(eq_zero_deriv_two_of_notMem_tsupport hr).2.1]
  have hdb_cont : ContinuousOn (deriv b) (Ioi 0) := by
    simpa [openPosInterval_top] using
      continuousOn_deriv_of_contDiffOn_one (isOpen_openPosInterval ⊤) hb_c1
  have hi_db2 : IntegrableOn (fun r ↦ V r * deriv b r ^ 2 * Real.sinh r ^ m) (Ioi 0) volume :=
    integrableOn_Ioi_of_tsupport
      ((hV1.continuousOn.mul (hdb_cont.pow 2)).mul (hs_cont.pow m)) ha_cpt ha_sub fun r hr ↦ by
        simp [b, deriv_div_eq_zero_of_notMem_tsupport (f := Real.sinh) hr]
  have hi_s4 := integrableOn_Ioi_weight_mul_sq_div_sinh_pow 4 m hV1.continuousOn ha1 ha_cpt ha_sub
  have hi_pot := integrableOn_Ioi_weight_mul_sq_div_sinh_pow 2 m
    (continuousOn_angularPotential m hV) ha1 ha_cpt ha_sub
  have hi1 : IntegrableOn
      (fun r ↦ -2 * (V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
        (a r / Real.sinh r ^ 2) * Real.sinh r ^ m)) (Ioi 0) volume := hi_cross.const_mul (-2)
  have hi2 : IntegrableOn
      (fun r ↦ (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
        (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m)) (Ioi 0) volume := hi_mV.const_mul (m : ℝ)
  have hi12 : IntegrableOn
      (fun r ↦ -2 * (V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
          (a r / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        (m : ℝ) * ((V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
          (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m)) (Ioi 0) volume := hi1.sub hi2
  have hL_split :
      (∫ r in Ioi (0 : ℝ),
        ((-2 * V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
            (a r / Real.sinh r ^ 2) -
          (m : ℝ) * (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            (a r ^ 2 / Real.sinh r ^ 2) -
          V r * (deriv a r ^ 2 / Real.sinh r ^ 2)) * Real.sinh r ^ m)) =
      -2 * (∫ r in Ioi (0 : ℝ),
          V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
            (a r / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        (m : ℝ) * (∫ r in Ioi (0 : ℝ),
          (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        ∫ r in Ioi (0 : ℝ), V r * (deriv a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m := by
    symm
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2,
      ← integral_sub hi12 hi_da2]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  have hi_s4_4 : IntegrableOn
      (fun r ↦ 4 * (V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m)) (Ioi 0) volume :=
    hi_s4.const_mul 4
  have hi_db_sub : IntegrableOn
      (fun r ↦ V r * deriv b r ^ 2 * Real.sinh r ^ m -
        4 * (V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m)) (Ioi 0) volume :=
    hi_db2.sub hi_s4_4
  have hR_split :
      (∫ r in Ioi (0 : ℝ),
        ((V r * deriv (fun t ↦ a t / Real.sinh t) r ^ 2 -
          4 * V r * (a r ^ 2 / Real.sinh r ^ 4) +
          (3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2)) * Real.sinh r ^ m)) =
      (∫ r in Ioi (0 : ℝ), V r * deriv b r ^ 2 * Real.sinh r ^ m) -
        4 * (∫ r in Ioi (0 : ℝ), V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m) +
        ∫ r in Ioi (0 : ℝ),
          (3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m := by
    symm
    rw [← integral_const_mul, ← integral_sub hi_db2 hi_s4_4, ← integral_add hi_db_sub hi_pot]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp only [b]; ring
  rw [hL_split, hR_split, hb_hardy] at h_ibp
  linear_combination lam * h_ibp

/-- **Nonnegativity of the non-radial angular mode remainder**.
Under the hypotheses of `integral_Ioi_angularModeRemainder_eq`, if additionally `0 ≤ V r` and
`0 ≤ ((m : ℝ) - 4) * (V r / \sinh^2 r) + 3 V'(r) (\cosh r / \sinh r) - V''(r) + ((m : ℝ) - 3) * V r`
for all `r > 0`, and either `lam = 0` or `(m : ℝ) ≤ lam`, then the angular mode discrepancy is
nonnegative. -/
theorem integral_Ioi_angularModeRemainder_nonneg {V W f a : ℝ → ℝ} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) ⊤ f)
    (hV : ContDiffOn ℝ 2 V (Ioi 0))
    (hV_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ V r)
    (hV_cond : ∀ r ∈ Ioi (0 : ℝ),
      0 ≤ ((m : ℝ) - 4) * (V r / Real.sinh r ^ 2) +
        3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
        ((m : ℝ) - 3) * V r)
    (ha : ContDiffOn ℝ 2 a (Ioi 0)) (ha_cpt : HasCompactSupport a)
    (ha_sub : tsupport a ⊆ Ioi 0) {lam : ℝ} (hlam : lam = 0 ∨ (m : ℝ) ≤ lam) :
    0 ≤ lam ^ 2 * (∫ r in Ioi (0 : ℝ), V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m) -
        2 * lam * (∫ r in Ioi (0 : ℝ),
          V r * (deriv (deriv a) r + (m : ℝ) * (Real.cosh r / Real.sinh r) * deriv a r) *
            (a r / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        lam * (∫ r in Ioi (0 : ℝ), W r * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        (m : ℝ) * lam * (∫ r in Ioi (0 : ℝ),
          (V r / Real.sinh r ^ 2 - deriv V r * (Real.cosh r / Real.sinh r)) *
            (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) -
        lam * (∫ r in Ioi (0 : ℝ), V r * (deriv a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) +
        (m : ℝ) * lam * (∫ r in Ioi (0 : ℝ),
          V r * (deriv f r / f r) * (Real.cosh r / Real.sinh r - 1 / r) *
            (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) := by
  rw [integral_Ioi_angularModeRemainder_eq hf hV ha ha_cpt ha_sub lam]
  rcases hlam with rfl | hlam_ge
  · simp
  · apply mul_nonneg ((Nat.cast_nonneg m).trans hlam_ge)
    have ha1 : ContDiffOn ℝ 1 a (Ioi 0) := ha.of_le one_le_two
    have hi_s4 := integrableOn_Ioi_weight_mul_sq_div_sinh_pow 4 m
      (hV.of_le one_le_two).continuousOn ha1 ha_cpt ha_sub
    have hi_pot := integrableOn_Ioi_weight_mul_sq_div_sinh_pow 2 m
      (continuousOn_angularPotential m hV) ha1 ha_cpt ha_sub
    have hs4_nonneg : 0 ≤ ∫ r in Ioi (0 : ℝ), V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (mul_nonneg (hV_nonneg r hr) (div_nonneg (sq_nonneg _) (pow_nonneg
          (Real.sinh_pos_iff.mpr hr).le 4))) (pow_nonneg (Real.sinh_pos_iff.mpr hr).le m)
    have hrem_nonneg :
        0 ≤ ∫ r in Ioi (0 : ℝ),
          V r * f r ^ 2 * deriv (fun t ↦ a t / (f t * Real.sinh t)) r ^ 2 * Real.sinh r ^ m :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hV_nonneg r hr) (sq_nonneg _)) (sq_nonneg _))
          (pow_nonneg (Real.sinh_pos_iff.mpr hr).le m)
    have h_lam_mono := mul_le_mul_of_nonneg_right (show (m : ℝ) - 4 ≤ lam - 4 by linarith)
      hs4_nonneg
    have h_comb :
        ((m : ℝ) - 4) *
          (∫ r in Ioi (0 : ℝ), V r * (a r ^ 2 / Real.sinh r ^ 4) * Real.sinh r ^ m) +
        (∫ r in Ioi (0 : ℝ),
          (3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m) =
        ∫ r in Ioi (0 : ℝ),
          (((m : ℝ) - 4) * (V r / Real.sinh r ^ 2) +
            3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m := by
      rw [← integral_const_mul, ← integral_add (hi_s4.const_mul ((m : ℝ) - 4)) hi_pot]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        field_simp [(Real.sinh_pos_iff.mpr hr).ne']; ring
    have h_comb_nonneg :
        0 ≤ ∫ r in Ioi (0 : ℝ),
          (((m : ℝ) - 4) * (V r / Real.sinh r ^ 2) +
            3 * deriv V r * (Real.cosh r / Real.sinh r) - deriv (deriv V) r +
            ((m : ℝ) - 3) * V r) * (a r ^ 2 / Real.sinh r ^ 2) * Real.sinh r ^ m :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (mul_nonneg (hV_cond r hr)
          (div_nonneg (sq_nonneg _) (pow_nonneg (Real.sinh_pos_iff.mpr hr).le 2)))
          (pow_nonneg (Real.sinh_pos_iff.mpr hr).le m)
    linarith

end AngularModeRemainder

end MeasureTheory

end
