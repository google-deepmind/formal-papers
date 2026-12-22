module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.GradientFlow.Slope
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.MetricSpace.Ekeland
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Metric Local Slopes, Regular Test Classes, and Metric Viscosity Solutions

Metric-slope calculus, regular test function classes, Hamiltonian relaxation envelopes, metric
viscosity solutions of `∂_t u ± H(|\nabla u|) = 0`, Lipschitz test-perturbation consistency, and
the product-compact spatial Ekeland variational principle on metric and geodesic spaces.

## Main declarations

- **Metric local slopes**: `PaperLib.MetricViscosity.ennrealMetricLocalSlope`,
  `PaperLib.MetricViscosity.ennrealUpperLocalSlope`,
  `PaperLib.MetricViscosity.ennrealLowerLocalSlope`, `PaperLib.MetricViscosity.HasFiniteLocalSlope`,
  `PaperLib.MetricViscosity.HasFiniteUpperLocalSlope`,
  `PaperLib.MetricViscosity.HasFiniteLowerLocalSlope`, `PaperLib.MetricViscosity.metricLocalSlope`,
  `PaperLib.MetricViscosity.upperLocalSlope`, `PaperLib.MetricViscosity.lowerLocalSlope`.
- **Chain rule and geodesic radial slopes**:
  `PaperLib.MetricViscosity.HasDerivAt.ennrealMetricLocalSlope_comp_le`,
  `PaperLib.MetricViscosity.HasDerivAt.ennrealMetricLocalSlope_comp_eq`,
  `PaperLib.MetricViscosity.HasDerivAt.ennrealLowerLocalSlope_comp_eq_of_pos`,
  `PaperLib.MetricViscosity.HasDerivAt.ennrealUpperLocalSlope_comp_eq_of_pos`,
  `PaperLib.MetricViscosity.HasDerivAt.metricLocalSlope_eq_abs`,
  `PaperLib.MetricViscosity.IsGeodesicSpace.lowerLocalSlope_dist`,
  `PaperLib.MetricViscosity.IsGeodesicSpace.metricLocalSlope_dist`,
  `PaperLib.MetricViscosity.IsGeodesicSpace.lowerLocalSlope_mul_dist_sq`,
  `PaperLib.MetricViscosity.IsGeodesicSpace.metricLocalSlope_mul_dist_sq`,
  `PaperLib.MetricViscosity.IsGeodesicSpace.lowerLocalSlope_mul_sqrt_dist_sq_add_sq`,
  `PaperLib.MetricViscosity.IsGeodesicSpace.metricLocalSlope_mul_sqrt_dist_sq_add_sq`.
- **Slope envelope and regular test classes**:
  `PaperLib.MetricViscosity.ennrealUpperSemicontinuousSlopeEnvelope`,
  `PaperLib.MetricViscosity.upperSemicontinuousSlopeEnvelope`,
  `PaperLib.MetricViscosity.IsMetricTestFunction`,
  `PaperLib.MetricViscosity.IsLowerRegularTestFunction`,
  `PaperLib.MetricViscosity.IsUpperRegularTestFunction`.
- **Hamiltonian envelopes and metric viscosity solutions**:
  `PaperLib.MetricViscosity.hamiltonianSubEnvelope`,
  `PaperLib.MetricViscosity.hamiltonianSupEnvelope`,
  `PaperLib.MetricViscosity.IsMetricViscositySubsolution`,
  `PaperLib.MetricViscosity.IsMetricViscositySupersolution`,
  `PaperLib.MetricViscosity.IsMetricViscositySolution`,
  `PaperLib.MetricViscosity.IsNegativeMetricViscositySubsolution`,
  `PaperLib.MetricViscosity.IsNegativeMetricViscositySupersolution`,
  `PaperLib.MetricViscosity.IsNegativeMetricViscositySolution`.
- **Product-compact spatial Ekeland principle**:
  `PaperLib.MetricViscosity.exists_max_sub_mul_dist_on_prod_compact_of_upperSemicontinuousOn`.

## References

- W. Gangbo and A. Święch, *Metric viscosity solutions of Hamilton–Jacobi equations depending on
  local slopes*, Calc. Var. PDE **54** (2015), 1183–1218, DOI 10.1007/s00526-015-0822-5.
- L. Ambrosio and J. Feng, *On a class of first order Hamilton–Jacobi equations in metric spaces*,
  J. Differential Equations **256** (2014), 2194–2245, DOI 10.1016/j.jde.2013.12.018.
- M. G. Crandall, L. C. Evans, and P. L. Lions, *Some properties of viscosity solutions of
  Hamilton-Jacobi equations*, Trans. Amer. Math. Soc. **282** (1984), 487–502,
  DOI 10.1090/s0002-9947-1984-0732102-x.
- M. G. Crandall, H. Ishii, and P.-L. Lions, *Uniqueness of viscosity solutions of Hamilton-Jacobi
  equations revisited*, J. Math. Soc. Japan **39** (1987), 581–596, DOI 10.2969/jmsj/03940581.
- C. Villani, *Topics in Optimal Transportation*, AMS, 2003, DOI 10.1090/gsm/058.
- C. Villani, *Optimal Transport*, Springer, 2008, DOI 10.1007/978-3-540-71050-9.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI 10.1007/978-0-387-70914-7.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.MetricViscosity
open TauCeti

/-! ### 1. Extended and real metric local slopes -/

section PseudoMetricSlopes

variable {X : Type*} [PseudoMetricSpace X]

/-- Extended metric local slope `|\nabla f|(x) ∈ [0, ∞]`, equal to `localLipschitzConstant f x`. -/
def ennrealMetricLocalSlope (f : X → ℝ) (x : X) : ℝ≥0∞ := localLipschitzConstant f x
/-- Extended upper local slope `limsup_{y → x, y ≠ x} [f(y) - f(x)]_+ / d(x, y)`. -/
def ennrealUpperLocalSlope (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun y ↦ ENNReal.ofReal (f y - f x) / edist x y) (𝓝[≠] x)
/-- Extended lower local slope `limsup_{y → x, y ≠ x} [f(y) - f(x)]_- / d(x, y)`. -/
def ennrealLowerLocalSlope (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun y ↦ ENNReal.ofReal (f x - f y) / edist x y) (𝓝[≠] x)
/-- Finiteness of the metric local slope of `f` at `x`. -/
def HasFiniteLocalSlope (f : X → ℝ) (x : X) : Prop := ennrealMetricLocalSlope f x ≠ ⊤
/-- Finiteness of the upper local slope of `f` at `x`. -/
def HasFiniteUpperLocalSlope (f : X → ℝ) (x : X) : Prop := ennrealUpperLocalSlope f x ≠ ⊤
/-- Finiteness of the lower local slope of `f` at `x`. -/
def HasFiniteLowerLocalSlope (f : X → ℝ) (x : X) : Prop := ennrealLowerLocalSlope f x ≠ ⊤
/-- Real-valued metric local slope `|\nabla f|(x) = (ennrealMetricLocalSlope f x).toReal`. -/
def metricLocalSlope (f : X → ℝ) (x : X) : ℝ := (ennrealMetricLocalSlope f x).toReal
/-- Real-valued upper local slope `|\nabla^+ f|(x) = (ennrealUpperLocalSlope f x).toReal`. -/
def upperLocalSlope (f : X → ℝ) (x : X) : ℝ := (ennrealUpperLocalSlope f x).toReal
/-- Real-valued lower local slope `|\nabla^- f|(x) = (ennrealLowerLocalSlope f x).toReal`. -/
def lowerLocalSlope (f : X → ℝ) (x : X) : ℝ := (ennrealLowerLocalSlope f x).toReal

theorem ennrealMetricLocalSlope_def (f : X → ℝ) (x : X) :
    ennrealMetricLocalSlope f x = limsup (fun y ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x) :=
  localLipschitzConstant_def f x
@[simp, grind =] theorem ennrealMetricLocalSlope_eq_localLipschitzConstant (f : X → ℝ) (x : X) :
    ennrealMetricLocalSlope f x = localLipschitzConstant f x := by rfl
theorem ennrealUpperLocalSlope_def (f : X → ℝ) (x : X) : ennrealUpperLocalSlope f x =
    limsup (fun y ↦ ENNReal.ofReal (f y - f x) / edist x y) (𝓝[≠] x) := by rfl
theorem ennrealLowerLocalSlope_def (f : X → ℝ) (x : X) : ennrealLowerLocalSlope f x =
    limsup (fun y ↦ ENNReal.ofReal (f x - f y) / edist x y) (𝓝[≠] x) := by rfl
theorem hasFiniteLocalSlope_def (f : X → ℝ) (x : X) :
    HasFiniteLocalSlope f x ↔ ennrealMetricLocalSlope f x ≠ ⊤ := by rfl
theorem hasFiniteUpperLocalSlope_def (f : X → ℝ) (x : X) :
    HasFiniteUpperLocalSlope f x ↔ ennrealUpperLocalSlope f x ≠ ⊤ := by rfl
theorem hasFiniteLowerLocalSlope_def (f : X → ℝ) (x : X) :
    HasFiniteLowerLocalSlope f x ↔ ennrealLowerLocalSlope f x ≠ ⊤ := by rfl
theorem metricLocalSlope_def (f : X → ℝ) (x : X) :
    metricLocalSlope f x = (ennrealMetricLocalSlope f x).toReal := by rfl
theorem upperLocalSlope_def (f : X → ℝ) (x : X) :
    upperLocalSlope f x = (ennrealUpperLocalSlope f x).toReal := by rfl
theorem lowerLocalSlope_def (f : X → ℝ) (x : X) :
    lowerLocalSlope f x = (ennrealLowerLocalSlope f x).toReal := by rfl

/-- The extended metric local slope is the maximum of the extended upper and lower local slopes. -/
theorem ennrealMetricLocalSlope_eq_max (f : X → ℝ) (x : X) : ennrealMetricLocalSlope f x =
    max (ennrealUpperLocalSlope f x) (ennrealLowerLocalSlope f x) := by
  rw [ennrealMetricLocalSlope_def, ennrealUpperLocalSlope_def, ennrealLowerLocalSlope_def,
    ← limsup_max]
  congr 1 with y; rw [edist_comm y x, edist_dist, Real.dist_eq]
  rcases le_total (f y - f x) 0 with h | h
  · rw [abs_of_nonpos h, neg_sub, ENNReal.ofReal_eq_zero.2 h, ENNReal.zero_div, zero_max]
  · rw [abs_of_nonneg h, ENNReal.ofReal_eq_zero.2 (by linarith : f x - f y ≤ 0),
      ENNReal.zero_div, max_zero]

theorem ennrealUpperLocalSlope_le_metric (f : X → ℝ) (x : X) :
    ennrealUpperLocalSlope f x ≤ ennrealMetricLocalSlope f x :=
  ennrealMetricLocalSlope_eq_max f x ▸ le_max_left _ _
theorem ennrealLowerLocalSlope_le_metric (f : X → ℝ) (x : X) :
    ennrealLowerLocalSlope f x ≤ ennrealMetricLocalSlope f x :=
  ennrealMetricLocalSlope_eq_max f x ▸ le_max_right _ _

@[simp, grind =] theorem ennrealUpperLocalSlope_neg (f : X → ℝ) (x : X) :
    ennrealUpperLocalSlope (-f) x = ennrealLowerLocalSlope f x := by
  simp only [ennrealUpperLocalSlope_def, ennrealLowerLocalSlope_def, Pi.neg_apply, neg_sub_neg]
@[simp, grind =] theorem ennrealLowerLocalSlope_neg (f : X → ℝ) (x : X) :
    ennrealLowerLocalSlope (-f) x = ennrealUpperLocalSlope f x := by
  simp only [ennrealLowerLocalSlope_def, ennrealUpperLocalSlope_def, Pi.neg_apply, neg_sub_neg]
@[grind =] theorem ennrealMetricLocalSlope_neg (f : X → ℝ) (x : X) :
    ennrealMetricLocalSlope (-f) x = ennrealMetricLocalSlope f x := by
  rw [ennrealMetricLocalSlope_eq_max, ennrealMetricLocalSlope_eq_max, ennrealUpperLocalSlope_neg,
    ennrealLowerLocalSlope_neg, max_comm]

@[simp] theorem ennrealUpperLocalSlope_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    ennrealUpperLocalSlope (fun y ↦ f y + c) x = ennrealUpperLocalSlope f x := by
  simp only [ennrealUpperLocalSlope_def, add_sub_add_right_eq_sub]
@[simp] theorem ennrealLowerLocalSlope_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    ennrealLowerLocalSlope (fun y ↦ f y + c) x = ennrealLowerLocalSlope f x := by
  simp only [ennrealLowerLocalSlope_def, add_sub_add_right_eq_sub]
theorem ennrealMetricLocalSlope_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    ennrealMetricLocalSlope (fun y ↦ f y + c) x = ennrealMetricLocalSlope f x := by
  simp only [ennrealMetricLocalSlope_eq_max, ennrealUpperLocalSlope_add_const,
    ennrealLowerLocalSlope_add_const]

/-- A function with finite metric local slope at `x` is continuous at `x`. -/
theorem HasFiniteLocalSlope.continuousAt {f : X → ℝ} {x : X} (h : HasFiniteLocalSlope f x) :
    ContinuousAt f x := by
  obtain ⟨K, hK₁, hK₂⟩ := exists_between (lt_top_iff_ne_top.2 h)
  rw [ennrealMetricLocalSlope_def] at hK₁
  obtain ⟨δ, hδ, hball⟩ := ((Metric.nhds_basis_ball (x := x)).inf_principal ({x}ᶜ)).eventually_iff.1
    (eventually_lt_of_limsup_lt hK₁)
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min δ (ε / (K.toReal + 1)), lt_min hδ (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  by_cases hy0 : edist y x = 0
  · by_cases hyx : y = x
    · subst hyx; simpa
    · by_contra hpos
      have hfpos : edist (f y) (f x) ≠ 0 := by
        rw [edist_dist]; exact (ENNReal.ofReal_pos.2 (lt_of_lt_of_le hε (not_lt.1 hpos))).ne'
      have hdiv := hball ⟨lt_of_lt_of_le hy (min_le_left _ _), hyx⟩
      rw [hy0, ENNReal.div_zero hfpos] at hdiv; exact not_top_lt hdiv
  · have hed : edist (f y) (f x) ≤ K * edist y x := by
      rw [mul_comm, ← ENNReal.div_le_iff' hy0 (edist_ne_top y x)]
      exact (hball ⟨lt_of_lt_of_le hy (min_le_left _ _), fun heq ↦ hy0 (heq ▸ edist_self x)⟩).le
    have hdist := ENNReal.toReal_mono (ENNReal.mul_ne_top hK₂.ne (edist_ne_top y x)) hed
    rw [ENNReal.toReal_mul, ← dist_edist, ← dist_edist] at hdist
    have hy2 : dist y x < ε / (K.toReal + 1) := lt_of_lt_of_le hy (min_le_right _ _)
    have h1 : dist (f y) (f x) ≤ (K.toReal + 1) * dist y x := by
      nlinarith [dist_nonneg (x := y) (y := x)]
    exact h1.trans_lt <| (mul_lt_mul_of_pos_left hy2 (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))

theorem LipschitzOnWith.hasFiniteLocalSlope {f : X → ℝ} {K : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) {x : X} (hs : s ∈ 𝓝 x) : HasFiniteLocalSlope f x :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (hf.localLipschitzConstant_le hs)
theorem LipschitzWith.hasFiniteLocalSlope {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : X) : HasFiniteLocalSlope f x :=
  LipschitzOnWith.hasFiniteLocalSlope hf.lipschitzOnWith univ_mem

theorem IsLocalMax.ennrealUpperLocalSlope_eq_zero {f : X → ℝ} {x : X} (h : IsLocalMax f x) :
    ennrealUpperLocalSlope f x = 0 := by
  refine nonpos_iff_eq_zero.1 (limsup_le_of_le (h := ?_))
  filter_upwards [nhdsWithin_le_nhds h] with y hy
  rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hy), ENNReal.zero_div]
theorem IsLocalMin.ennrealLowerLocalSlope_eq_zero {f : X → ℝ} {x : X} (h : IsLocalMin f x) :
    ennrealLowerLocalSlope f x = 0 := by
  rw [← ennrealUpperLocalSlope_neg]; exact IsLocalMax.ennrealUpperLocalSlope_eq_zero h.neg

/-- Subadditivity and positive homogeneity of local slopes. -/
theorem ennrealMetricLocalSlope_add_le (f g : X → ℝ) (x : X) :
    ennrealMetricLocalSlope (f + g) x ≤ ennrealMetricLocalSlope f x + ennrealMetricLocalSlope g x :=
  localLipschitzConstant_add_le f g x
theorem ennrealUpperLocalSlope_add_le (f g : X → ℝ) (x : X) :
    ennrealUpperLocalSlope (f + g) x ≤ ennrealUpperLocalSlope f x + ennrealUpperLocalSlope g x := by
  refine (limsup_le_limsup (Eventually.of_forall fun y ↦ ?_)).trans (ENNReal.limsup_add_le _ _)
  simp only [Pi.add_apply, ← ENNReal.add_div]; refine ENNReal.div_le_div_right ?_ _
  rw [show f y + g y - (f x + g x) = (f y - f x) + (g y - g x) by ring]; exact ENNReal.ofReal_add_le
theorem ennrealLowerLocalSlope_add_le (f g : X → ℝ) (x : X) :
    ennrealLowerLocalSlope (f + g) x ≤ ennrealLowerLocalSlope f x + ennrealLowerLocalSlope g x := by
  simpa only [← neg_add, ennrealUpperLocalSlope_neg] using ennrealUpperLocalSlope_add_le (-f) (-g) x
theorem ennrealUpperLocalSlope_add_le_upper_add_metric (f g : X → ℝ) (x : X) :
    ennrealUpperLocalSlope (f + g) x ≤ ennrealUpperLocalSlope f x + ennrealMetricLocalSlope g x :=
  (ennrealUpperLocalSlope_add_le f g x).trans <|
    add_le_add le_rfl (ennrealUpperLocalSlope_le_metric g x)
theorem ennrealLowerLocalSlope_add_le_lower_add_metric (f g : X → ℝ) (x : X) :
    ennrealLowerLocalSlope (f + g) x ≤ ennrealLowerLocalSlope f x + ennrealMetricLocalSlope g x :=
  (ennrealLowerLocalSlope_add_le f g x).trans <|
    add_le_add le_rfl (ennrealLowerLocalSlope_le_metric g x)

theorem ennrealMetricLocalSlope_const_mul (c : ℝ) (f : X → ℝ) (x : X) :
    ennrealMetricLocalSlope (fun y ↦ c * f y) x =
      ENNReal.ofReal |c| * ennrealMetricLocalSlope f x := by
  have h := localLipschitzConstant_const_smul c f x
  rwa [show (c • f) = fun y ↦ c * f y from rfl, Real.eNorm_eq_ofReal_abs] at h
theorem ennrealUpperLocalSlope_const_mul {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) (x : X) :
    ennrealUpperLocalSlope (fun y ↦ c * f y) x = ENNReal.ofReal c * ennrealUpperLocalSlope f x := by
  rw [ennrealUpperLocalSlope_def, ennrealUpperLocalSlope_def,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  congr 1 with y; rw [← mul_sub, ENNReal.ofReal_mul hc, mul_div_assoc]
theorem ennrealLowerLocalSlope_const_mul {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) (x : X) :
    ennrealLowerLocalSlope (fun y ↦ c * f y) x = ENNReal.ofReal c * ennrealLowerLocalSlope f x := by
  rw [← ennrealUpperLocalSlope_neg, ← ennrealUpperLocalSlope_neg]
  convert ennrealUpperLocalSlope_const_mul hc (-f) x using 2; ext y; simp

theorem metricLocalSlope_nonneg (f : X → ℝ) (x : X) : 0 ≤ metricLocalSlope f x :=
  ENNReal.toReal_nonneg
@[simp] theorem metricLocalSlope_const (c : ℝ) (x : X) :
    metricLocalSlope (fun _ : X ↦ c) x = 0 := by simp [metricLocalSlope]
@[simp] theorem upperLocalSlope_const (c : ℝ) (x : X) : upperLocalSlope (fun _ : X ↦ c) x = 0 := by
  rw [upperLocalSlope_def, nonpos_iff_eq_zero.1 ((ennrealUpperLocalSlope_le_metric _ x).trans
    (by simp)), ENNReal.toReal_zero]
@[simp] theorem lowerLocalSlope_const (c : ℝ) (x : X) : lowerLocalSlope (fun _ : X ↦ c) x = 0 := by
  rw [lowerLocalSlope_def, nonpos_iff_eq_zero.1 ((ennrealLowerLocalSlope_le_metric _ x).trans
    (by simp)), ENNReal.toReal_zero]
@[simp, grind =] theorem metricLocalSlope_neg (f : X → ℝ) (x : X) :
    metricLocalSlope (-f) x = metricLocalSlope f x := by
  simp only [metricLocalSlope, ennrealMetricLocalSlope_neg]
@[simp, grind =] theorem upperLocalSlope_neg (f : X → ℝ) (x : X) :
    upperLocalSlope (-f) x = lowerLocalSlope f x := by
  simp only [upperLocalSlope, lowerLocalSlope, ennrealUpperLocalSlope_neg]
@[simp, grind =] theorem lowerLocalSlope_neg (f : X → ℝ) (x : X) :
    lowerLocalSlope (-f) x = upperLocalSlope f x := by
  simp only [upperLocalSlope, lowerLocalSlope, ennrealLowerLocalSlope_neg]
@[simp] theorem metricLocalSlope_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    metricLocalSlope (fun y ↦ f y + c) x = metricLocalSlope f x := by
  simp only [metricLocalSlope, ennrealMetricLocalSlope_add_const]
@[simp] theorem upperLocalSlope_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    upperLocalSlope (fun y ↦ f y + c) x = upperLocalSlope f x := by
  simp only [upperLocalSlope, ennrealUpperLocalSlope_add_const]
@[simp] theorem lowerLocalSlope_add_const (f : X → ℝ) (c : ℝ) (x : X) :
    lowerLocalSlope (fun y ↦ f y + c) x = lowerLocalSlope f x := by
  simp only [lowerLocalSlope, ennrealLowerLocalSlope_add_const]

theorem metricLocalSlope_eq_max {f : X → ℝ} {x : X} (hf : HasFiniteLocalSlope f x) :
    metricLocalSlope f x = max (upperLocalSlope f x) (lowerLocalSlope f x) := by
  rw [metricLocalSlope, upperLocalSlope, lowerLocalSlope, ennrealMetricLocalSlope_eq_max,
    ENNReal.toReal_max (ne_top_of_le_ne_top hf (ennrealUpperLocalSlope_le_metric f x))
      (ne_top_of_le_ne_top hf (ennrealLowerLocalSlope_le_metric f x))]
theorem LipschitzOnWith.metricLocalSlope_le {f : X → ℝ} {K : ℝ≥0} {s : Set X}
    (hf : LipschitzOnWith K f s) {x : X} (hs : s ∈ 𝓝 x) : metricLocalSlope f x ≤ K :=
  (ENNReal.toReal_mono ENNReal.coe_ne_top (hf.localLipschitzConstant_le hs)).trans_eq
    (ENNReal.coe_toReal K)
theorem LipschitzWith.metricLocalSlope_le {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : X) : metricLocalSlope f x ≤ K :=
  LipschitzOnWith.metricLocalSlope_le hf.lipschitzOnWith univ_mem
theorem IsLocalMax.upperLocalSlope_eq_zero {f : X → ℝ} {x : X} (h : IsLocalMax f x) :
    upperLocalSlope f x = 0 := by
  rw [upperLocalSlope_def, IsLocalMax.ennrealUpperLocalSlope_eq_zero h]; rfl
theorem IsLocalMin.lowerLocalSlope_eq_zero {f : X → ℝ} {x : X} (h : IsLocalMin f x) :
    lowerLocalSlope f x = 0 := by
  rw [lowerLocalSlope_def, IsLocalMin.ennrealLowerLocalSlope_eq_zero h]; rfl
theorem metricLocalSlope_add_le {f g : X → ℝ} {x : X} (hf : HasFiniteLocalSlope f x)
    (hg : HasFiniteLocalSlope g x) :
    metricLocalSlope (f + g) x ≤ metricLocalSlope f x + metricLocalSlope g x :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (ennrealMetricLocalSlope_add_le f g x)).trans
    (by rw [ENNReal.toReal_add hf hg]; rfl)
theorem metricLocalSlope_const_mul (c : ℝ) (f : X → ℝ) (x : X) :
    metricLocalSlope (fun y ↦ c * f y) x = |c| * metricLocalSlope f x := by
  simp only [metricLocalSlope, ennrealMetricLocalSlope_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

end PseudoMetricSlopes

section MetricSlopes

variable {X : Type*} [MetricSpace X]

/-- Metric-space bridge to `TauCeti.descendingSlope` and shrinking-ball forms `(4.1)`. -/
@[simp] theorem ennrealLowerLocalSlope_eq_descendingSlope (f : X → ℝ) (x : X) :
    ennrealLowerLocalSlope f x = descendingSlope (fun y ↦ (f y : EReal)) x := by
  rw [ennrealLowerLocalSlope_def, descendingSlope_coe]
@[simp] theorem ennrealUpperLocalSlope_eq_descendingSlope_neg (f : X → ℝ) (x : X) :
    ennrealUpperLocalSlope f x = descendingSlope (fun y ↦ ((-f y : ℝ) : EReal)) x := by
  rw [ennrealUpperLocalSlope_def, descendingSlope_coe]; simp only [sub_neg_eq_add, neg_add_eq_sub]

private theorem nhdsWithin_ne_hasBasis_ball_sdiff (x : X) :
    (𝓝[≠] x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Metric.ball x r \ {x}) := by
  simpa only [Set.sdiff_eq, nhdsWithin] using (Metric.nhds_basis_ball (x := x)).inf_principal ({x}ᶜ)
private theorem ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total r 0 with h | h <;> simp [h]

theorem ennrealMetricLocalSlope_eq_iInf_iSup (f : X → ℝ) (x : X) :
    ennrealMetricLocalSlope f x = ⨅ (r : ℝ) (_ : 0 < r), ⨆ (y : X) (_ : y ∈ Metric.ball x r \ {x}),
      ENNReal.ofReal (|f y - f x| / dist x y) := by
  rw [ennrealMetricLocalSlope_def, (nhdsWithin_ne_hasBasis_ball_sdiff x).limsup_eq_iInf_iSup]
  refine iInf_congr fun _ ↦ iInf_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun hy ↦ ?_
  rw [edist_dist, Real.dist_eq, edist_dist, dist_comm _ x,
    ENNReal.ofReal_div_of_pos (dist_pos.2 (Ne.symm hy.2))]
theorem ennrealUpperLocalSlope_eq_iInf_iSup (f : X → ℝ) (x : X) :
    ennrealUpperLocalSlope f x = ⨅ (r : ℝ) (_ : 0 < r), ⨆ (y : X) (_ : y ∈ Metric.ball x r \ {x}),
      ENNReal.ofReal (max (f y - f x) 0 / dist x y) := by
  rw [ennrealUpperLocalSlope_def, (nhdsWithin_ne_hasBasis_ball_sdiff x).limsup_eq_iInf_iSup]
  refine iInf_congr fun _ ↦ iInf_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun hy ↦ ?_
  rw [edist_dist, ENNReal.ofReal_div_of_pos (dist_pos.2 (Ne.symm hy.2)), ofReal_max_zero]
theorem ennrealLowerLocalSlope_eq_iInf_iSup (f : X → ℝ) (x : X) :
    ennrealLowerLocalSlope f x = ⨅ (r : ℝ) (_ : 0 < r), ⨆ (y : X) (_ : y ∈ Metric.ball x r \ {x}),
      ENNReal.ofReal (-min (f y - f x) 0 / dist x y) := by
  rw [← ennrealUpperLocalSlope_neg, ennrealUpperLocalSlope_eq_iInf_iSup]
  refine iInf_congr fun _ ↦ iInf_congr fun _ ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  have h : max (-f y - -f x) 0 = -min (f y - f x) 0 := by
    rcases le_total (f y - f x) 0 with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith), neg_zero]
  simp only [Pi.neg_apply, h]

/-- Open-ball difference bound from finiteness of the metric local slope. -/
theorem exists_ball_abs_sub_le_metricLocalSlope_add {f : X → ℝ} {x : X}
    (hf : HasFiniteLocalSlope f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y : X, dist x y < r → |f y - f x| ≤ (metricLocalSlope f x + ε) * dist x y := by
  have hpos : 0 < metricLocalSlope f x + ε := by linarith [metricLocalSlope_nonneg f x]
  have hlt : ennrealMetricLocalSlope f x < ENNReal.ofReal (metricLocalSlope f x + ε) := by
    rw [← ENNReal.ofReal_toReal hf, ← metricLocalSlope_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
  rw [ennrealMetricLocalSlope_eq_iInf_iSup] at hlt
  obtain ⟨r, hr, hsup⟩ := by simpa only [iInf_lt_iff] using hlt
  refine ⟨r, hr, fun y hy ↦ ?_⟩; by_cases hyx : y = x
  · subst hyx; simp
  · have h1 := (le_iSup₂ (f := fun z (_ : z ∈ Metric.ball x r \ {x}) ↦
      ENNReal.ofReal (|f z - f x| / dist x z)) y
      ⟨by simpa [Metric.mem_ball, dist_comm] using hy, hyx⟩).trans_lt hsup
    exact (div_le_iff₀ (dist_pos.2 (Ne.symm hyx))).1
      ((ENNReal.ofReal_le_ofReal_iff hpos.le).1 h1.le)

end MetricSlopes

/-! ### 2. Chain rule, distance slopes, and radial slopes in geodesic spaces -/

section ChainRuleAndRadial

variable {X : Type*} [PseudoMetricSpace X]

private theorem tendsto_ofReal_linear_mul {c s : ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c + s * ε) * M) (𝓝[>] 0) (𝓝 (ENNReal.ofReal c * M)) := by
  have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (c + s * ε) :=
    ENNReal.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))
  exact ENNReal.Tendsto.mul_const (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Or.inr hM)

private theorem hasDerivAt_comp_eventually_abs {φ : ℝ → ℝ} {g : X → ℝ} {d : ℝ} {x : X}
    (hφ : HasDerivAt φ d (g x)) (hg : ContinuousAt g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |φ (g y) - φ (g x) - d * (g y - g x)| ≤ ε * |g y - g x| := by
  simpa [Real.norm_eq_abs, mul_comm d] using hg.tendsto.eventually (hφ.isLittleO.bound hε)

/-- One-variable chain rule (upper bound and equality) for metric, lower, and upper slopes. -/
theorem HasDerivAt.ennrealMetricLocalSlope_comp_le {φ : ℝ → ℝ} {g : X → ℝ} {d : ℝ} {x : X}
    (hφ : HasDerivAt φ d (g x)) (hg : HasFiniteLocalSlope g x) :
    ennrealMetricLocalSlope (φ ∘ g) x ≤ ENNReal.ofReal |d| * ennrealMetricLocalSlope g x := by
  refine ge_of_tendsto (tendsto_ofReal_linear_mul (s := 1) hg)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  rw [one_mul, ennrealMetricLocalSlope_def, ennrealMetricLocalSlope_def,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine limsup_le_limsup ?_
  filter_upwards [nhdsWithin_le_nhds (hasDerivAt_comp_eventually_abs hφ hg.continuousAt hε)]
    with y hy
  have habs : |φ (g y) - φ (g x)| ≤ (|d| + ε) * |g y - g x| := by
    have htri := abs_sub_abs_le_abs_sub (φ (g y) - φ (g x)) (d * (g y - g x))
    rw [abs_mul] at htri; nlinarith
  simp only [Function.comp_apply, ← mul_div_assoc, edist_dist, Real.dist_eq,
    ← ENNReal.ofReal_mul (add_nonneg (abs_nonneg d) hε.le)]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal habs) _

theorem HasDerivAt.ennrealMetricLocalSlope_comp_eq {φ : ℝ → ℝ} {g : X → ℝ} {d : ℝ} {x : X}
    (hφ : HasDerivAt φ d (g x)) (hd : d ≠ 0) (hg : ContinuousAt g x) :
    ennrealMetricLocalSlope (φ ∘ g) x = ENNReal.ofReal |d| * ennrealMetricLocalSlope g x := by
  have hbound : ∀ ε > 0, ε < |d| → ENNReal.ofReal (|d| + (-1) * ε) *
      ennrealMetricLocalSlope g x ≤ ennrealMetricLocalSlope (φ ∘ g) x := fun ε hε hεd ↦ by
    rw [ennrealMetricLocalSlope_def, ennrealMetricLocalSlope_def,
      ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine limsup_le_limsup ?_
    filter_upwards [nhdsWithin_le_nhds (hasDerivAt_comp_eventually_abs hφ hg hε)] with y hy
    have habs : (|d| + (-1) * ε) * |g y - g x| ≤ |φ (g y) - φ (g x)| := by
      have htri := abs_sub_abs_le_abs_sub (d * (g y - g x)) (φ (g y) - φ (g x))
      rw [abs_sub_comm (d * (g y - g x)), abs_mul] at htri; nlinarith
    simp only [Function.comp_apply, ← mul_div_assoc, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ |d| + (-1) * ε)]
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal habs) _
  by_cases hfin : HasFiniteLocalSlope g x
  · refine le_antisymm (HasDerivAt.ennrealMetricLocalSlope_comp_le hφ hfin)
      (le_of_tendsto (tendsto_ofReal_linear_mul (s := -1) hfin) ?_)
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hd)] with ε hε using hbound ε hε.1 hε.2
  · have htop : ennrealMetricLocalSlope g x = ⊤ := not_not.1 hfin
    have h1 := hbound (|d| / 2) (half_pos (abs_pos.2 hd)) (half_lt_self (abs_pos.2 hd))
    rw [show |d| + (-1) * (|d| / 2) = |d| / 2 by ring, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos (abs_pos.2 hd))).ne', top_le_iff] at h1
    rw [h1, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (abs_pos.2 hd)).ne']

theorem HasDerivAt.ennrealLowerLocalSlope_comp_eq_of_pos {φ : ℝ → ℝ} {g : X → ℝ} {d : ℝ}
    {x : X} (hφ : HasDerivAt φ d (g x)) (hd : 0 < d) (hg : ContinuousAt g x) :
    ennrealLowerLocalSlope (φ ∘ g) x = ENNReal.ofReal d * ennrealLowerLocalSlope g x := by
  have hstep : ∀ ε > 0, ε < d →
      ENNReal.ofReal (d + (-1) * ε) * ennrealLowerLocalSlope g x ≤
        ennrealLowerLocalSlope (φ ∘ g) x ∧
      ennrealLowerLocalSlope (φ ∘ g) x ≤
        ENNReal.ofReal (d + 1 * ε) * ennrealLowerLocalSlope g x := fun ε hε hεd ↦ by
    rw [ennrealLowerLocalSlope_def, ennrealLowerLocalSlope_def,
      ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
      ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    constructor <;> refine limsup_le_limsup ?_ <;>
      filter_upwards [nhdsWithin_le_nhds (hasDerivAt_comp_eventually_abs hφ hg hε)] with y hy
    · simp only [Function.comp_apply, ← mul_div_assoc,
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ d + (-1) * ε)]
      refine ENNReal.div_le_div_right ?_ _; rcases le_total (g x - g y) 0 with hxy | hxy
      · rw [ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) hxy)]
        exact bot_le
      · rw [abs_sub_comm (g y) (g x), abs_of_nonneg hxy, abs_le] at hy
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · simp only [Function.comp_apply, ← mul_div_assoc,
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ d + 1 * ε)]
      refine ENNReal.div_le_div_right ?_ _; rcases le_total (g x - g y) 0 with hxy | hxy
      · rw [abs_of_nonneg (by linarith : 0 ≤ g y - g x), abs_le] at hy
        rw [ENNReal.ofReal_eq_zero.2 (by nlinarith : φ (g x) - φ (g y) ≤ 0)]; exact bot_le
      · rw [abs_sub_comm (g y) (g x), abs_of_nonneg hxy, abs_le] at hy
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
  by_cases hfin : ennrealLowerLocalSlope g x ≠ ⊤
  · refine le_antisymm (ge_of_tendsto (tendsto_ofReal_linear_mul (s := 1) hfin) ?_)
      (le_of_tendsto (tendsto_ofReal_linear_mul (s := -1) hfin) ?_)
    · filter_upwards [Ioo_mem_nhdsGT hd] with ε hε using (hstep ε hε.1 hε.2).2
    · filter_upwards [Ioo_mem_nhdsGT hd] with ε hε using (hstep ε hε.1 hε.2).1
  · have htop : ennrealLowerLocalSlope g x = ⊤ := not_not.1 hfin
    have h1 := (hstep (d / 2) (half_pos hd) (half_lt_self hd)).1
    rw [show d + (-1) * (d / 2) = d / 2 by ring, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (half_pos hd)).ne', top_le_iff] at h1
    rw [h1, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hd).ne']

theorem HasDerivAt.ennrealUpperLocalSlope_comp_eq_of_pos {φ : ℝ → ℝ} {g : X → ℝ} {d : ℝ}
    {x : X} (hφ : HasDerivAt φ d (g x)) (hd : 0 < d) (hg : ContinuousAt g x) :
    ennrealUpperLocalSlope (φ ∘ g) x = ENNReal.ofReal d * ennrealUpperLocalSlope g x := by
  have hneg : HasDerivAt (fun r ↦ -φ (-r)) d ((-g) x) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1) (-g x) := (hasDerivAt_id (-g x)).neg
    have h2 : HasDerivAt φ d (-(-g x)) := by simpa using hφ
    have h3 : HasDerivAt (fun r ↦ -φ (-r)) (-(d * -1)) (-g x) := (h2.comp (-g x) h1).neg
    simpa using h3
  have := HasDerivAt.ennrealLowerLocalSlope_comp_eq_of_pos hneg hd hg.neg
  have hcomp : ((fun r ↦ -φ (-r)) ∘ (-g)) = -(φ ∘ g) := by ext y; simp
  rwa [hcomp, ennrealLowerLocalSlope_neg, ennrealLowerLocalSlope_neg] at this

/-- On `ℝ`, a function differentiable at `x` has metric, upper, and lower local slopes `|f'(x)|`. -/
theorem HasDerivAt.lowerLocalSlope_eq_abs {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    lowerLocalSlope f x = |d| := by
  rw [lowerLocalSlope, ennrealLowerLocalSlope_eq_descendingSlope, hf.descendingSlope_eq,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg d)]
theorem HasDerivAt.upperLocalSlope_eq_abs {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    upperLocalSlope f x = |d| := by simpa using HasDerivAt.lowerLocalSlope_eq_abs hf.neg
theorem HasDerivAt.metricLocalSlope_eq_abs {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    metricLocalSlope f x = |d| := by
  have hl : ennrealLowerLocalSlope f x = ENNReal.ofReal |d| := by
    rw [ennrealLowerLocalSlope_eq_descendingSlope, hf.descendingSlope_eq, Real.eNorm_eq_ofReal_abs]
  have hu : ennrealUpperLocalSlope f x = ENNReal.ofReal |d| := by
    rw [ennrealUpperLocalSlope_eq_descendingSlope_neg]
    simpa [Real.eNorm_eq_ofReal_abs] using hf.neg.descendingSlope_eq
  rw [metricLocalSlope, ennrealMetricLocalSlope_eq_max, hu, hl, max_self,
    ENNReal.toReal_ofReal (abs_nonneg d)]

private theorem lipschitzWith_one_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

/-- Separating witness on `ℝ`: `abs` has `upperLocalSlope = 1`, `lowerLocalSlope = 0`, and
`metricLocalSlope = 1` at `0`. -/
theorem upperLocalSlope_abs_zero : upperLocalSlope abs (0 : ℝ) = 1 := by
  have hle : ennrealUpperLocalSlope abs (0 : ℝ) ≤ 1 :=
    (ennrealUpperLocalSlope_le_metric abs 0).trans
      (by simpa using lipschitzWith_one_abs.localLipschitzConstant_le 0)
  have hge : (1 : ℝ≥0∞) ≤ ennrealUpperLocalSlope abs (0 : ℝ) := by
    rw [ennrealUpperLocalSlope_eq_descendingSlope_neg]
    refine le_descendingSlope_of_tendsto (l := 𝓝[>] (0 : ℝ)) (g := id) (f := fun _ ↦ (1 : ℝ≥0∞))
      (tendsto_nhdsWithin_mono_right (s := Ioi 0) (fun _ (ht : 0 < _) ↦ mem_compl_singleton_iff.2
        ht.ne') tendsto_id) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht, edist_dist, Real.dist_eq,
      ENNReal.div_self (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]
  rw [upperLocalSlope, le_antisymm hle hge, ENNReal.toReal_one]
theorem lowerLocalSlope_abs_zero : lowerLocalSlope abs (0 : ℝ) = 0 :=
  IsLocalMin.lowerLocalSlope_eq_zero (Eventually.of_forall fun _ ↦ by simp)
theorem metricLocalSlope_abs_zero : metricLocalSlope abs (0 : ℝ) = 1 := by
  rw [metricLocalSlope_eq_max (LipschitzWith.hasFiniteLocalSlope lipschitzWith_one_abs 0),
    upperLocalSlope_abs_zero, lowerLocalSlope_abs_zero]; norm_num

/-- In any pseudometric space, `y ↦ dist y x₀` has metric local slope at most `1`. -/
theorem metricLocalSlope_dist_le_one (x₀ x : X) : metricLocalSlope (fun y ↦ dist y x₀) x ≤ 1 := by
  simpa using LipschitzWith.metricLocalSlope_le (LipschitzWith.dist_left x₀) x

end ChainRuleAndRadial

section GeodesicRadialSlopes

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X]

/-- In a geodesic space, `y ↦ dist y x₀` has lower and metric local slope `1` at `x ≠ x₀`. -/
theorem IsGeodesicSpace.ennrealLowerLocalSlope_dist {x₀ x : X} (hx : x ≠ x₀) :
    ennrealLowerLocalSlope (fun y ↦ dist y x₀) x = 1 := by
  refine le_antisymm ((ennrealLowerLocalSlope_le_metric _ x).trans
    (by simpa using (LipschitzWith.dist_left x₀).localLipschitzConstant_le x)) ?_
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x x₀
  have hpos : 0 < dist x x₀ := dist_pos.2 hx; rw [ennrealLowerLocalSlope_eq_descendingSlope]
  refine le_descendingSlope_of_tendsto (l := 𝓝[>] (0 : ℝ)) (g := γ) (f := fun _ ↦ (1 : ℝ≥0∞))
    (hγ.tendsto_nhdsGT_zero hpos) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hsub : dist x x₀ - dist (γ t) x₀ = t * dist x x₀ := by rw [hγ.dist_apply_target hI]; ring
  rw [← EReal.coe_sub, EReal.real_coe_toENNReal, hsub, hγ.edist_source_apply hI,
    ENNReal.div_self (ENNReal.ofReal_pos.2 (mul_pos ht.1 hpos)).ne' ENNReal.ofReal_ne_top]
theorem IsGeodesicSpace.ennrealMetricLocalSlope_dist {x₀ x : X} (hx : x ≠ x₀) :
    ennrealMetricLocalSlope (fun y ↦ dist y x₀) x = 1 :=
  le_antisymm (by simpa using (LipschitzWith.dist_left x₀).localLipschitzConstant_le x)
    ((IsGeodesicSpace.ennrealLowerLocalSlope_dist hx).symm.trans_le
      (ennrealLowerLocalSlope_le_metric _ x))
theorem IsGeodesicSpace.lowerLocalSlope_dist {x₀ x : X} (hx : x ≠ x₀) :
    lowerLocalSlope (fun y ↦ dist y x₀) x = 1 := by
  rw [lowerLocalSlope_def, IsGeodesicSpace.ennrealLowerLocalSlope_dist hx, ENNReal.toReal_one]
theorem IsGeodesicSpace.metricLocalSlope_dist {x₀ x : X} (hx : x ≠ x₀) :
    metricLocalSlope (fun y ↦ dist y x₀) x = 1 := by
  rw [metricLocalSlope_def, IsGeodesicSpace.ennrealMetricLocalSlope_dist hx, ENNReal.toReal_one]
theorem IsGeodesicSpace.upperLocalSlope_neg_dist {x₀ x : X} (hx : x ≠ x₀) :
    upperLocalSlope (fun y ↦ -dist y x₀) x = 1 := by
  simpa [show (fun y ↦ -dist y x₀) = -(fun y ↦ dist y x₀) from rfl] using
    IsGeodesicSpace.lowerLocalSlope_dist hx

private theorem radial_chain_slopes {φ : ℝ → ℝ} {d : ℝ} {x₀ x : X}
    (hφ : HasDerivAt φ d (dist x x₀)) (hd : 0 ≤ d) (hx0 : x = x₀ → d = 0) :
    lowerLocalSlope (fun y ↦ φ (dist y x₀)) x = d ∧
    metricLocalSlope (fun y ↦ φ (dist y x₀)) x = d := by
  have hfin := LipschitzWith.hasFiniteLocalSlope (LipschitzWith.dist_left x₀) x
  have hcont := (LipschitzWith.dist_left x₀).continuous.continuousAt (x := x)
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hm0 : ennrealMetricLocalSlope (fun y ↦ φ (dist y x₀)) x = 0 := nonpos_iff_eq_zero.1 <|
      (HasDerivAt.ennrealMetricLocalSlope_comp_le hφ (g := fun y ↦ dist y x₀) hfin).trans (by simp)
    have hl0 : ennrealLowerLocalSlope (fun y ↦ φ (dist y x₀)) x = 0 :=
      nonpos_iff_eq_zero.1 <| (ennrealLowerLocalSlope_le_metric _ x).trans hm0.le
    exact ⟨by rw [lowerLocalSlope_def, hl0, ENNReal.toReal_zero],
      by rw [metricLocalSlope_def, hm0, ENNReal.toReal_zero]⟩
  · have hxne : x ≠ x₀ := fun h ↦ hd_pos.ne' (hx0 h)
    have hm : ennrealMetricLocalSlope (fun y ↦ φ (dist y x₀)) x = ENNReal.ofReal d := by
      have h1 := HasDerivAt.ennrealMetricLocalSlope_comp_eq hφ (g := fun y ↦ dist y x₀)
        hd_pos.ne' hcont
      rwa [IsGeodesicSpace.ennrealMetricLocalSlope_dist hxne, mul_one, abs_of_pos hd_pos] at h1
    have hl : ennrealLowerLocalSlope (fun y ↦ φ (dist y x₀)) x = ENNReal.ofReal d := by
      have h1 := HasDerivAt.ennrealLowerLocalSlope_comp_eq_of_pos hφ (g := fun y ↦ dist y x₀)
        hd_pos hcont
      rwa [IsGeodesicSpace.ennrealLowerLocalSlope_dist hxne, mul_one] at h1
    exact ⟨by rw [lowerLocalSlope_def, hl, ENNReal.toReal_ofReal hd],
      by rw [metricLocalSlope_def, hm, ENNReal.toReal_ofReal hd]⟩

/-- Quadratic and Japanese-bracket radial slopes in a geodesic space. -/
theorem IsGeodesicSpace.lowerLocalSlope_mul_dist_sq {k : ℝ} (hk : 0 ≤ k) (x₀ x : X) :
    lowerLocalSlope (fun y ↦ k * dist y x₀ ^ 2) x = 2 * k * dist x x₀ :=
  (radial_chain_slopes (by simpa [mul_assoc, mul_left_comm] using
    (hasDerivAt_pow 2 (dist x x₀)).const_mul k : HasDerivAt (fun r ↦ k * r ^ 2)
      (2 * k * dist x x₀) (dist x x₀)) (by positivity) fun h ↦ by simp [h]).1
theorem IsGeodesicSpace.metricLocalSlope_mul_dist_sq {k : ℝ} (hk : 0 ≤ k) (x₀ x : X) :
    metricLocalSlope (fun y ↦ k * dist y x₀ ^ 2) x = 2 * k * dist x x₀ :=
  (radial_chain_slopes (by simpa [mul_assoc, mul_left_comm] using
    (hasDerivAt_pow 2 (dist x x₀)).const_mul k : HasDerivAt (fun r ↦ k * r ^ 2)
      (2 * k * dist x x₀) (dist x x₀)) (by positivity) fun h ↦ by simp [h]).2

private theorem hasDerivAt_mul_sqrt_sq_add_sq (k : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ k * Real.sqrt (s ^ 2 + ε ^ 2))
      (k * r / Real.sqrt (r ^ 2 + ε ^ 2)) r := by
  have hpos : 0 < r ^ 2 + ε ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
  convert (h1.sqrt hpos.ne').const_mul k using 1; field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']

theorem IsGeodesicSpace.lowerLocalSlope_mul_sqrt_dist_sq_add_sq {k ε : ℝ} (hk : 0 ≤ k)
    (hε : 0 < ε) (x₀ x : X) :
    lowerLocalSlope (fun y ↦ k * Real.sqrt (dist y x₀ ^ 2 + ε ^ 2)) x =
      k * dist x x₀ / Real.sqrt (dist x x₀ ^ 2 + ε ^ 2) :=
  (radial_chain_slopes (hasDerivAt_mul_sqrt_sq_add_sq k hε (dist x x₀)) (by positivity)
    fun h ↦ by simp [h]).1
theorem IsGeodesicSpace.metricLocalSlope_mul_sqrt_dist_sq_add_sq {k ε : ℝ} (hk : 0 ≤ k)
    (hε : 0 < ε) (x₀ x : X) :
    metricLocalSlope (fun y ↦ k * Real.sqrt (dist y x₀ ^ 2 + ε ^ 2)) x =
      k * dist x x₀ / Real.sqrt (dist x x₀ ^ 2 + ε ^ 2) :=
  (radial_chain_slopes (hasDerivAt_mul_sqrt_sq_add_sq k hε (dist x x₀)) (by positivity)
    fun h ↦ by simp [h]).2

end GeodesicRadialSlopes

/-! ### 3. USC slope envelope and regular test function classes -/

section TestFunctions

variable {X : Type*} [PseudoMetricSpace X]

/-- Extended upper semicontinuous envelope `|\nabla ψ|^*(p)` of the spatial local slope. -/
def ennrealUpperSemicontinuousSlopeEnvelope (ψ : X × ℝ → ℝ) (p : X × ℝ) : ℝ≥0∞ :=
  limsup (fun q : X × ℝ ↦ ennrealMetricLocalSlope (fun x ↦ ψ (x, q.2)) q.1) (𝓝 p)
/-- Real-valued upper semicontinuous envelope `|\nabla ψ|^*(p)` of the spatial local slope. -/
def upperSemicontinuousSlopeEnvelope (ψ : X × ℝ → ℝ) (p : X × ℝ) : ℝ :=
  (ennrealUpperSemicontinuousSlopeEnvelope ψ p).toReal

theorem ennrealUpperSemicontinuousSlopeEnvelope_def (ψ : X × ℝ → ℝ) (p : X × ℝ) :
    ennrealUpperSemicontinuousSlopeEnvelope ψ p =
      limsup (fun q : X × ℝ ↦ ennrealMetricLocalSlope (fun x ↦ ψ (x, q.2)) q.1) (𝓝 p) := by rfl
theorem upperSemicontinuousSlopeEnvelope_def (ψ : X × ℝ → ℝ) (p : X × ℝ) :
    upperSemicontinuousSlopeEnvelope ψ p =
      (ennrealUpperSemicontinuousSlopeEnvelope ψ p).toReal := by rfl
theorem upperSemicontinuousSlopeEnvelope_nonneg (ψ : X × ℝ → ℝ) (p : X × ℝ) :
    0 ≤ upperSemicontinuousSlopeEnvelope ψ p := ENNReal.toReal_nonneg

theorem ennrealMetricLocalSlope_le_ennrealUpperSemicontinuousSlopeEnvelope (ψ : X × ℝ → ℝ)
    (p : X × ℝ) : ennrealMetricLocalSlope (fun x ↦ ψ (x, p.2)) p.1 ≤
      ennrealUpperSemicontinuousSlopeEnvelope ψ p := by
  rw [ennrealUpperSemicontinuousSlopeEnvelope_def,
    (Metric.nhds_basis_ball (x := p)).limsup_eq_iInf_iSup]
  exact le_iInf₂ fun r hr ↦ le_iSup₂ (f := fun q (_ : q ∈ Metric.ball p r) ↦
    ennrealMetricLocalSlope (fun x ↦ ψ (x, q.2)) q.1) p (Metric.mem_ball_self hr)

@[simp, grind =] theorem ennrealUpperSemicontinuousSlopeEnvelope_neg (ψ : X × ℝ → ℝ) (p : X × ℝ) :
    ennrealUpperSemicontinuousSlopeEnvelope (-ψ) p =
      ennrealUpperSemicontinuousSlopeEnvelope ψ p := by
  simp only [ennrealUpperSemicontinuousSlopeEnvelope_def, Pi.neg_apply]
  congr 1 with q; exact ennrealMetricLocalSlope_neg (fun x ↦ ψ (x, q.2)) q.1
@[simp, grind =] theorem upperSemicontinuousSlopeEnvelope_neg (ψ : X × ℝ → ℝ) (p : X × ℝ) :
    upperSemicontinuousSlopeEnvelope (-ψ) p = upperSemicontinuousSlopeEnvelope ψ p := by
  simp only [upperSemicontinuousSlopeEnvelope, ennrealUpperSemicontinuousSlopeEnvelope_neg]
@[simp] theorem upperSemicontinuousSlopeEnvelope_const (c : ℝ) (p : X × ℝ) :
    upperSemicontinuousSlopeEnvelope (fun _ ↦ c) p = 0 := by
  have h : ennrealUpperSemicontinuousSlopeEnvelope (fun _ : X × ℝ ↦ c) p = 0 :=
    nonpos_iff_eq_zero.1 <| limsup_le_of_le (h := Eventually.of_forall fun _ ↦ by simp)
  rw [upperSemicontinuousSlopeEnvelope_def, h, ENNReal.toReal_zero]

/-- The Lipschitz test class `𝒞`: locally Lipschitz on `X × (0, ∞)` with continuous `∂_t ψ`. -/
def IsMetricTestFunction (ψ : X × ℝ → ℝ) : Prop := LocallyLipschitzOn (univ ×ˢ Ioi (0 : ℝ)) ψ ∧
  (∀ p : X × ℝ, 0 < p.2 → DifferentiableAt ℝ (fun t ↦ ψ (p.1, t)) p.2) ∧
  ContinuousOn (fun p : X × ℝ ↦ deriv (fun t ↦ ψ (p.1, t)) p.2) (univ ×ˢ Ioi (0 : ℝ))
/-- The lower-regular test class `𝒞̲`: `ψ ∈ 𝒞` with `|\nabla^- ψ| = |\nabla ψ|` continuous. -/
def IsLowerRegularTestFunction (ψ : X × ℝ → ℝ) : Prop := IsMetricTestFunction ψ ∧
  (∀ p : X × ℝ, 0 < p.2 →
    lowerLocalSlope (fun x ↦ ψ (x, p.2)) p.1 = metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1) ∧
  ContinuousOn (fun p : X × ℝ ↦ metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1) (univ ×ˢ Ioi (0 : ℝ))
/-- The upper-regular test class `𝒞̄`: `ψ ∈ 𝒞` with `|\nabla^+ ψ| = |\nabla ψ|` continuous. -/
def IsUpperRegularTestFunction (ψ : X × ℝ → ℝ) : Prop := IsMetricTestFunction ψ ∧
  (∀ p : X × ℝ, 0 < p.2 →
    upperLocalSlope (fun x ↦ ψ (x, p.2)) p.1 = metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1) ∧
  ContinuousOn (fun p : X × ℝ ↦ metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1) (univ ×ˢ Ioi (0 : ℝ))

theorem isMetricTestFunction_def (ψ : X × ℝ → ℝ) :
    IsMetricTestFunction ψ ↔ LocallyLipschitzOn (univ ×ˢ Ioi (0 : ℝ)) ψ ∧
      (∀ p : X × ℝ, 0 < p.2 → DifferentiableAt ℝ (fun t ↦ ψ (p.1, t)) p.2) ∧
      ContinuousOn (fun p : X × ℝ ↦ deriv (fun t ↦ ψ (p.1, t)) p.2) (univ ×ˢ Ioi (0 : ℝ)) := by rfl
theorem isLowerRegularTestFunction_def (ψ : X × ℝ → ℝ) :
    IsLowerRegularTestFunction ψ ↔ IsMetricTestFunction ψ ∧ (∀ p : X × ℝ, 0 < p.2 →
        lowerLocalSlope (fun x ↦ ψ (x, p.2)) p.1 = metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1) ∧
      ContinuousOn (fun p : X × ℝ ↦ metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1)
        (univ ×ˢ Ioi (0 : ℝ)) := by rfl
theorem isUpperRegularTestFunction_def (ψ : X × ℝ → ℝ) :
    IsUpperRegularTestFunction ψ ↔ IsMetricTestFunction ψ ∧ (∀ p : X × ℝ, 0 < p.2 →
        upperLocalSlope (fun x ↦ ψ (x, p.2)) p.1 = metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1) ∧
      ContinuousOn (fun p : X × ℝ ↦ metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1)
        (univ ×ˢ Ioi (0 : ℝ)) := by rfl

theorem IsMetricTestFunction.continuousOn {ψ : X × ℝ → ℝ} (hψ : IsMetricTestFunction ψ) :
    ContinuousOn ψ (univ ×ˢ Ioi (0 : ℝ)) := fun p hp ↦ by
  obtain ⟨_, U, hU, hlip⟩ := hψ.1 hp; exact (hlip.continuousOn.continuousWithinAt
    (mem_of_mem_nhdsWithin hp hU)).mono_of_mem_nhdsWithin hU

theorem IsMetricTestFunction.ennrealUpperSemicontinuousSlopeEnvelope_ne_top {ψ : X × ℝ → ℝ}
    (hψ : IsMetricTestFunction ψ) {p : X × ℝ} (hp : 0 < p.2) :
    ennrealUpperSemicontinuousSlopeEnvelope ψ p ≠ ⊤ := by
  obtain ⟨K, U, hU, hlip⟩ := hψ.1 ⟨mem_univ p.1, hp⟩
  rw [(isOpen_univ.prod isOpen_Ioi).nhdsWithin_eq ⟨mem_univ p.1, hp⟩] at hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := K)) (limsup_le_of_le (h := ?_))
  filter_upwards [Metric.ball_mem_nhds p (half_pos hr)] with q hq
  refine localLipschitzConstant_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds q.1 (half_pos hr))] with y hy
  have hyU : (y, q.2) ∈ U := hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq ⊢; rw [Metric.mem_ball] at hy
    exact ⟨(dist_triangle y q.1 p.1).trans_lt (by linarith), by linarith⟩
  simpa [show edist (y, q.2) q = edist y q.1 by simp [Prod.edist_eq]] using
    hlip hyU (hball (Metric.ball_subset_ball (half_le_self hr.le) hq))

theorem IsMetricTestFunction.hasFiniteLocalSlope {ψ : X × ℝ → ℝ} (hψ : IsMetricTestFunction ψ)
    {p : X × ℝ} (hp : 0 < p.2) : HasFiniteLocalSlope (fun x ↦ ψ (x, p.2)) p.1 :=
  ne_top_of_le_ne_top (hψ.ennrealUpperSemicontinuousSlopeEnvelope_ne_top hp)
    (ennrealMetricLocalSlope_le_ennrealUpperSemicontinuousSlopeEnvelope ψ p)
theorem IsMetricTestFunction.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope {ψ : X × ℝ → ℝ}
    (hψ : IsMetricTestFunction ψ) {p : X × ℝ} (hp : 0 < p.2) :
    metricLocalSlope (fun x ↦ ψ (x, p.2)) p.1 ≤ upperSemicontinuousSlopeEnvelope ψ p :=
  ENNReal.toReal_mono (hψ.ennrealUpperSemicontinuousSlopeEnvelope_ne_top hp)
    (ennrealMetricLocalSlope_le_ennrealUpperSemicontinuousSlopeEnvelope ψ p)

theorem IsMetricTestFunction.neg {ψ : X × ℝ → ℝ} (hψ : IsMetricTestFunction ψ) :
    IsMetricTestFunction (-ψ) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ (hψ.2.1 p hp).neg,
    hψ.2.2.neg.congr fun p _ ↦ deriv.neg (f := fun t ↦ ψ (p.1, t))⟩
  obtain ⟨K, U, hU, hlip⟩ := hψ.1 hp; exact ⟨K, U, hU, fun a ha b hb ↦ by simpa using hlip ha hb⟩
theorem IsMetricTestFunction.add {ψ₁ ψ₂ : X × ℝ → ℝ} (h₁ : IsMetricTestFunction ψ₁)
    (h₂ : IsMetricTestFunction ψ₂) : IsMetricTestFunction (ψ₁ + ψ₂) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ (h₁.2.1 p hp).add (h₂.2.1 p hp),
    (h₁.2.2.add h₂.2.2).congr fun p hp ↦ deriv_add (h₁.2.1 p hp.2) (h₂.2.1 p hp.2)⟩
  obtain ⟨K₁, U₁, hU₁, hlip₁⟩ := h₁.1 hp; obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := h₂.1 hp
  refine ⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun a ha b hb ↦
    (edist_add_add_le _ _ _ _).trans ?_⟩
  rw [ENNReal.coe_add, add_mul]; exact add_le_add (hlip₁ ha.1 hb.1) (hlip₂ ha.2 hb.2)
theorem isMetricTestFunction_const (c : ℝ) : IsMetricTestFunction (fun _ : X × ℝ ↦ c) :=
  ⟨(LocallyLipschitz.const c).locallyLipschitzOn, fun _ _ ↦ differentiableAt_const c, by
    simpa using continuousOn_const⟩

theorem isUpperRegularTestFunction_neg_iff {ψ : X × ℝ → ℝ} :
    IsUpperRegularTestFunction (-ψ) ↔ IsLowerRegularTestFunction ψ := by
  have heq (p : X × ℝ) : (fun x ↦ (-ψ) (x, p.2)) = -(fun x ↦ ψ (x, p.2)) := rfl
  constructor <;> intro h
  · refine ⟨by simpa using h.1.neg, fun p hp ↦ ?_, h.2.2.congr fun p _ ↦ ?_⟩
    · have := h.2.1 p hp; rwa [heq, upperLocalSlope_neg, metricLocalSlope_neg] at this
    · dsimp only; rw [heq, metricLocalSlope_neg]
  · refine ⟨h.1.neg, fun p hp ↦ ?_, h.2.2.congr fun p _ ↦ ?_⟩
    · rw [heq, upperLocalSlope_neg, metricLocalSlope_neg]; exact h.2.1 p hp
    · dsimp only; rw [heq, metricLocalSlope_neg]
theorem isLowerRegularTestFunction_neg_iff {ψ : X × ℝ → ℝ} :
    IsLowerRegularTestFunction (-ψ) ↔ IsUpperRegularTestFunction ψ := by
  simpa using (isUpperRegularTestFunction_neg_iff (ψ := -ψ)).symm

private theorem locallyLipschitzOn_Ioi_of_deriv {g : ℝ → ℝ}
    (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t) (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    LocallyLipschitzOn (Ioi 0) g := fun t (ht : 0 < t) ↦ by
  have hsub : Icc (t - t / 2) (t + t / 2) ⊆ Ioi 0 := fun _ hs ↦ mem_Ioi.2 (by linarith [hs.1])
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (hg_cont.norm.mono hsub)).bddAbove
  refine ⟨(max M 0).toNNReal, Icc (t - t / 2) (t + t / 2),
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun s hs ↦ hg_diff s (hsub hs)) (fun s hs ↦ ?_)
      (convex_Icc _ _)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
  exact (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)

/-- Separable, purely time-dependent, and spatial-distance test-function constructors. -/
theorem isMetricTestFunction_of_separable {f : X → ℝ} {g : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t) (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsMetricTestFunction (fun p : X × ℝ ↦ f p.1 + g p.2) := by
  have hg_lip := locallyLipschitzOn_Ioi_of_deriv hg_diff hg_cont
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ (hg_diff p.2 hp).const_add (f p.1), ?_⟩
  · obtain ⟨Kf, Uf, hUf, hlipf⟩ := hf p.1
    obtain ⟨Kg, Ug, hUg, hlipg⟩ := hg_lip hp.2; rw [isOpen_Ioi.nhdsWithin_eq hp.2] at hUg
    refine ⟨Kf + Kg, Uf ×ˢ Ug, nhdsWithin_le_nhds (prod_mem_nhds hUf hUg), fun a ha b hb ↦
      (edist_add_add_le _ _ _ _).trans ?_⟩
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add ((hlipf ha.1 hb.1).trans (by gcongr; exact le_max_left _ _))
      ((hlipg ha.2 hb.2).trans (by gcongr; exact le_max_right _ _))
  · have hder : (fun p : X × ℝ ↦ deriv (fun t ↦ f p.1 + g t) p.2) = fun p ↦ deriv g p.2 := by
      ext p; exact deriv_const_add _
    rw [hder]; exact hg_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2

theorem isLowerRegularTestFunction_of_time {g : ℝ → ℝ} (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t)
    (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsLowerRegularTestFunction (fun p : X × ℝ ↦ g p.2) := by
  have hmt : IsMetricTestFunction (fun p : X × ℝ ↦ g p.2) := by
    simpa using isMetricTestFunction_of_separable (X := X) (LocallyLipschitz.const (0 : ℝ))
      hg_diff hg_cont
  exact ⟨hmt, fun _ _ ↦ by simp, by simpa using continuousOn_const⟩
theorem isUpperRegularTestFunction_of_time {g : ℝ → ℝ} (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t)
    (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsUpperRegularTestFunction (fun p : X × ℝ ↦ g p.2) := by
  rw [← isLowerRegularTestFunction_neg_iff]
  exact isLowerRegularTestFunction_of_time (fun t ht ↦ (hg_diff t ht).neg)
    (by simpa [deriv.neg] using hg_cont.neg)

theorem isMetricTestFunction_mul_dist_add {δ : ℝ} (hδ : 0 ≤ δ) (x₀ : X) {g : ℝ → ℝ}
    (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t) (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsMetricTestFunction (fun p : X × ℝ ↦ δ * dist p.1 x₀ + g p.2) := by
  have hlip : LipschitzWith δ.toNNReal (fun x : X ↦ δ * dist x x₀) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hδ, Real.coe_toNNReal _ hδ]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y x₀) hδ
  exact isMetricTestFunction_of_separable hlip.locallyLipschitz hg_diff hg_cont
theorem upperSemicontinuousSlopeEnvelope_mul_dist_add_le {δ : ℝ} (hδ : 0 ≤ δ) (x₀ : X)
    (g : ℝ → ℝ) (p : X × ℝ) :
    upperSemicontinuousSlopeEnvelope (fun q : X × ℝ ↦ δ * dist q.1 x₀ + g q.2) p ≤ δ := by
  have henn : ennrealUpperSemicontinuousSlopeEnvelope
      (fun q : X × ℝ ↦ δ * dist q.1 x₀ + g q.2) p ≤ ENNReal.ofReal δ := by
    refine limsup_le_of_le (h := Eventually.of_forall fun q ↦ ?_)
    dsimp only; rw [ennrealMetricLocalSlope_add_const, ennrealMetricLocalSlope_const_mul,
      abs_of_nonneg hδ]
    have h1 : ennrealMetricLocalSlope (fun y ↦ dist y x₀) q.1 ≤ 1 := by
      simpa using (LipschitzWith.dist_left x₀).localLipschitzConstant_le q.1
    exact (mul_le_mul_of_nonneg_left h1 bot_le).trans (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq (ENNReal.toReal_ofReal hδ)

end TestFunctions

section GeodesicTestFunctions

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X]

/-- Quadratic and Japanese-bracket radial regular test functions in a geodesic space. -/
theorem IsGeodesicSpace.isLowerRegularTestFunction_mul_dist_sq_add {k : ℝ} (hk : 0 ≤ k) (x₀ : X)
    {g : ℝ → ℝ} (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t)
    (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsLowerRegularTestFunction (fun p : X × ℝ ↦ k * dist p.1 x₀ ^ 2 + g p.2) := by
  have hf_lip : LocallyLipschitz (fun x : X ↦ k * dist x x₀ ^ 2) := fun x ↦ by
    refine ⟨(2 * k * (dist x x₀ + 1)).toNNReal, Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    have ha' : dist a x₀ ≤ dist x x₀ + 1 :=
      (dist_triangle a x x₀).trans (by linarith [Metric.mem_ball.1 ha])
    have hb' : dist b x₀ ≤ dist x x₀ + 1 :=
      (dist_triangle b x x₀).trans (by linarith [Metric.mem_ball.1 hb])
    rw [Real.dist_eq, show k * dist a x₀ ^ 2 - k * dist b x₀ ^ 2 =
      k * (dist a x₀ + dist b x₀) * (dist a x₀ - dist b x₀) by ring, abs_mul, abs_mul,
      abs_of_nonneg hk, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg),
      Real.coe_toNNReal _ (by positivity)]
    have hsum : dist a x₀ + dist b x₀ ≤ 2 * (dist x x₀ + 1) := by linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsum hk) (abs_dist_sub_le a b x₀)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨isMetricTestFunction_of_separable hf_lip hg_diff hg_cont, fun p _ ↦ by
      simp [IsGeodesicSpace.lowerLocalSlope_mul_dist_sq hk,
        IsGeodesicSpace.metricLocalSlope_mul_dist_sq hk], ?_⟩
  have heq : (fun p : X × ℝ ↦ metricLocalSlope (fun x ↦ k * dist x x₀ ^ 2 + g p.2) p.1) =
      fun p : X × ℝ ↦ 2 * k * dist p.1 x₀ := by
    ext p; rw [metricLocalSlope_add_const, IsGeodesicSpace.metricLocalSlope_mul_dist_sq hk]
  rw [heq]; exact (continuous_const.mul (continuous_fst.dist continuous_const)).continuousOn

theorem IsGeodesicSpace.isUpperRegularTestFunction_neg_mul_dist_sq_add {k : ℝ} (hk : 0 ≤ k)
    (x₀ : X) {g : ℝ → ℝ} (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t)
    (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsUpperRegularTestFunction (fun p : X × ℝ ↦ -(k * dist p.1 x₀ ^ 2) + g p.2) := by
  rw [← isLowerRegularTestFunction_neg_iff]
  convert IsGeodesicSpace.isLowerRegularTestFunction_mul_dist_sq_add hk x₀
    (fun t ht ↦ (hg_diff t ht).neg) (by simpa [deriv.neg] using hg_cont.neg) using 1
  ext p; simp; ring

theorem IsGeodesicSpace.isLowerRegularTestFunction_mul_sqrt_dist_sq_add_sq_add {k ε : ℝ}
    (hk : 0 ≤ k) (hε : 0 < ε) (x₀ : X) {g : ℝ → ℝ} (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t)
    (hg_cont : ContinuousOn (deriv g) (Ioi 0)) :
    IsLowerRegularTestFunction
      (fun p : X × ℝ ↦ k * Real.sqrt (dist p.1 x₀ ^ 2 + ε ^ 2) + g p.2) := by
  have hlip_r : LipschitzWith k.toNNReal (fun r : ℝ ↦ k * Real.sqrt (r ^ 2 + ε ^ 2)) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun r ↦ (hasDerivAt_mul_sqrt_sq_add_sq k hε r).differentiableAt) fun r ↦ by
        have hpos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
        rw [(hasDerivAt_mul_sqrt_sq_add_sq k hε r).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
          Real.coe_toNNReal _ hk, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hk,
          abs_of_pos hpos, div_le_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_sq_eq_abs r ▸
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))) hk
  have hlip : LipschitzWith k.toNNReal (fun x : X ↦ k * Real.sqrt (dist x x₀ ^ 2 + ε ^ 2)) := by
    simpa only [mul_one, Function.comp_def] using hlip_r.comp (LipschitzWith.dist_left x₀)
  refine ⟨isMetricTestFunction_of_separable hlip.locallyLipschitz hg_diff hg_cont, fun p _ ↦ by
      simp [IsGeodesicSpace.lowerLocalSlope_mul_sqrt_dist_sq_add_sq hk hε,
        IsGeodesicSpace.metricLocalSlope_mul_sqrt_dist_sq_add_sq hk hε], ?_⟩
  have heq : (fun p : X × ℝ ↦
      metricLocalSlope (fun x ↦ k * Real.sqrt (dist x x₀ ^ 2 + ε ^ 2) + g p.2) p.1) =
      fun p : X × ℝ ↦ k * dist p.1 x₀ / Real.sqrt (dist p.1 x₀ ^ 2 + ε ^ 2) := by
    ext p
    rw [metricLocalSlope_add_const, IsGeodesicSpace.metricLocalSlope_mul_sqrt_dist_sq_add_sq hk hε]
  rw [heq]; exact ((continuous_const.mul (continuous_fst.dist continuous_const)).div
    (((continuous_fst.dist continuous_const).pow 2 |>.add continuous_const).sqrt)
    fun p ↦ (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos hε))).ne').continuousOn

end GeodesicTestFunctions

section TestFunctionWitnesses

private theorem abs_slopes_eq_one (x : ℝ) :
    upperLocalSlope abs x = 1 ∧ metricLocalSlope abs x = 1 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hd : HasDerivAt (abs : ℝ → ℝ) (-1) x := ((hasDerivAt_id x).neg).congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun _ hy ↦ abs_of_neg hy
    simp [HasDerivAt.upperLocalSlope_eq_abs hd, HasDerivAt.metricLocalSlope_eq_abs hd]
  · exact ⟨upperLocalSlope_abs_zero, metricLocalSlope_abs_zero⟩
  · have hd : HasDerivAt (abs : ℝ → ℝ) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun _ hy ↦ abs_of_pos hy
    simp [HasDerivAt.upperLocalSlope_eq_abs hd, HasDerivAt.metricLocalSlope_eq_abs hd]

/-- Separating witness on `ℝ`: `(x, t) ↦ |x| + t` lies in `𝒞̄` but not in `𝒞̲`. -/
theorem isUpperRegularTestFunction_abs_add_snd :
    IsUpperRegularTestFunction (fun p : ℝ × ℝ ↦ |p.1| + p.2) := by
  refine ⟨isMetricTestFunction_of_separable lipschitzWith_one_abs.locallyLipschitz
    (fun _ _ ↦ differentiableAt_id) (by simpa [deriv_id''] using continuousOn_const),
    fun p _ ↦ by simp [(abs_slopes_eq_one p.1).1, (abs_slopes_eq_one p.1).2], ?_⟩
  have heq : (fun p : ℝ × ℝ ↦ metricLocalSlope (fun x ↦ |x| + p.2) p.1) = fun _ ↦ 1 := by
    ext p; rw [metricLocalSlope_add_const, (abs_slopes_eq_one p.1).2]
  rw [heq]; exact continuousOn_const

theorem not_isLowerRegularTestFunction_abs_add_snd :
    ¬ IsLowerRegularTestFunction (fun p : ℝ × ℝ ↦ |p.1| + p.2) := fun h ↦ by
  have h0 := h.2.1 (0, 1) one_pos; simp [lowerLocalSlope_abs_zero, metricLocalSlope_abs_zero] at h0

end TestFunctionWitnesses

/-! ### 4. Hamiltonian relaxation envelopes and metric viscosity solutions -/

section HamiltonianEnvelopes

/-- Lower Hamiltonian relaxation envelope `H_a(p) = inf { H(q) | q ≥ 0, |q - p| ≤ max a 0 }`. -/
def hamiltonianSubEnvelope (H : ℝ → ℝ) (a p : ℝ) : ℝ :=
  sInf (H '' (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0)))
/-- Upper Hamiltonian relaxation envelope `H^a(p) = sup { H(q) | q ≥ 0, |q - p| ≤ max a 0 }`. -/
def hamiltonianSupEnvelope (H : ℝ → ℝ) (a p : ℝ) : ℝ :=
  sSup (H '' (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0)))

theorem hamiltonianSubEnvelope_def (H : ℝ → ℝ) (a p : ℝ) : hamiltonianSubEnvelope H a p =
    sInf (H '' (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0))) := by rfl
theorem hamiltonianSupEnvelope_def (H : ℝ → ℝ) (a p : ℝ) : hamiltonianSupEnvelope H a p =
    sSup (H '' (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0))) := by rfl

private theorem ici_inter_Icc_eq (a p : ℝ) (ha : 0 ≤ a) :
    Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0) = Icc (max (p - a) 0) (p + a) := by
  rw [max_eq_left ha]; ext q; simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]; tauto
private theorem ici_inter_Icc_nonempty {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) :
    (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0)).Nonempty :=
  ⟨p, hp, by rw [max_eq_left ha]; exact ⟨by linarith, by linarith⟩⟩

@[simp, grind =] theorem hamiltonianSubEnvelope_neg (H : ℝ → ℝ) (a p : ℝ) :
    hamiltonianSubEnvelope (-H) a p = -hamiltonianSupEnvelope H a p := by
  rw [hamiltonianSubEnvelope_def, hamiltonianSupEnvelope_def]
  have him : (-H) '' (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0)) =
      -(H '' (Ici (0 : ℝ) ∩ Icc (p - max a 0) (p + max a 0))) := by
    rw [← Set.image_neg_eq_neg, ← image_comp]; rfl
  rw [him, Real.sInf_neg]
@[simp, grind =] theorem hamiltonianSupEnvelope_neg (H : ℝ → ℝ) (a p : ℝ) :
    hamiltonianSupEnvelope (-H) a p = -hamiltonianSubEnvelope H a p := by
  have h := hamiltonianSubEnvelope_neg (-H) a p; rw [neg_neg] at h; linarith
@[simp, grind =] theorem hamiltonianSubEnvelope_zero_of_nonneg (H : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    hamiltonianSubEnvelope H 0 p = H p := by
  rw [hamiltonianSubEnvelope_def, ici_inter_Icc_eq 0 p le_rfl, sub_zero, add_zero,
    max_eq_left hp, Icc_self, image_singleton, csInf_singleton]
@[simp, grind =] theorem hamiltonianSupEnvelope_zero_of_nonneg (H : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    hamiltonianSupEnvelope H 0 p = H p := by
  have := hamiltonianSubEnvelope_zero_of_nonneg (-H) hp
  rw [hamiltonianSubEnvelope_neg] at this; simpa using congr_arg Neg.neg this

theorem hamiltonianSubEnvelope_le_apply {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {a p q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hqp : |q - p| ≤ a) :
    hamiltonianSubEnvelope H a p ≤ H q := by
  refine csInf_le (((isCompact_Icc.inter_left isClosed_Ici).image_of_continuousOn
    (hH.mono inter_subset_left)).bddBelow) ⟨q, ⟨hq, ?_⟩, rfl⟩
  rw [max_eq_left ha]; rw [abs_le] at hqp; exact ⟨by linarith, by linarith⟩
theorem apply_le_hamiltonianSupEnvelope {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {a p q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hqp : |q - p| ≤ a) :
    H q ≤ hamiltonianSupEnvelope H a p := by
  have := hamiltonianSubEnvelope_le_apply hH.neg ha hq hqp
  rw [hamiltonianSubEnvelope_neg] at this; simp only [Pi.neg_apply] at this; linarith
theorem hamiltonianSubEnvelope_anti {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {a₁ a₂ p : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hp : 0 ≤ p) :
    hamiltonianSubEnvelope H a₂ p ≤ hamiltonianSubEnvelope H a₁ p := by
  refine csInf_le_csInf (((isCompact_Icc.inter_left isClosed_Ici).image_of_continuousOn
    (hH.mono inter_subset_left)).bddBelow) ((ici_inter_Icc_nonempty ha₁ hp).image H)
    (image_mono (inter_subset_inter_right _ ?_))
  rw [max_eq_left ha₁, max_eq_left (ha₁.trans ha)]; exact Icc_subset_Icc (by linarith) (by linarith)
theorem hamiltonianSupEnvelope_mono {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {a₁ a₂ p : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hp : 0 ≤ p) :
    hamiltonianSupEnvelope H a₁ p ≤ hamiltonianSupEnvelope H a₂ p := by
  have := hamiltonianSubEnvelope_anti hH.neg ha₁ ha hp
  rw [hamiltonianSubEnvelope_neg, hamiltonianSubEnvelope_neg] at this; linarith

/-- Explicit formulas for monotone Hamiltonians and right-continuity at `a = 0⁺`. -/
theorem hamiltonianSubEnvelope_eq_of_monotoneOn {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) : hamiltonianSubEnvelope H a p = H (max (p - a) 0) := by
  rw [hamiltonianSubEnvelope_def, ici_inter_Icc_eq a p ha]
  have hmem : max (p - a) 0 ∈ Icc (max (p - a) 0) (p + a) :=
    ⟨le_rfl, max_le (by linarith) (by linarith)⟩
  have hle : ∀ y ∈ H '' Icc (max (p - a) 0) (p + a), H (max (p - a) 0) ≤ y := by
    rintro _ ⟨q, hq, rfl⟩; exact hH (le_max_right _ 0) ((le_max_right _ 0).trans hq.1) hq.1
  exact le_antisymm (csInf_le ⟨H (max (p - a) 0), hle⟩ ⟨_, hmem, rfl⟩)
    (le_csInf ⟨_, ⟨_, hmem, rfl⟩⟩ hle)
theorem hamiltonianSupEnvelope_eq_of_monotoneOn {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) : hamiltonianSupEnvelope H a p = H (p + a) := by
  rw [hamiltonianSupEnvelope_def, ici_inter_Icc_eq a p ha]
  have hmem : p + a ∈ Icc (max (p - a) 0) (p + a) := ⟨max_le (by linarith) (by linarith), le_rfl⟩
  have hpa : 0 ≤ p + a := by linarith
  have hle : ∀ y ∈ H '' Icc (max (p - a) 0) (p + a), y ≤ H (p + a) := by
    rintro _ ⟨q, hq, rfl⟩; exact hH ((le_max_right _ 0).trans hq.1) hpa hq.2
  exact le_antisymm (csSup_le ⟨_, ⟨_, hmem, rfl⟩⟩ hle) (le_csSup ⟨H (p + a), hle⟩ ⟨_, hmem, rfl⟩)

theorem tendsto_hamiltonianSubEnvelope_nhdsGE_zero {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun a : ℝ ↦ hamiltonianSubEnvelope H a p) (𝓝[≥] 0) (𝓝 (H p)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hH p hp) (ε / 2) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin]
    with a ha (ha0 : 0 ≤ a)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha0] at ha
  have hle : hamiltonianSubEnvelope H a p ≤ H p :=
    hamiltonianSubEnvelope_le_apply hH ha0 hp (by simp [ha0])
  have hge : H p - ε / 2 ≤ hamiltonianSubEnvelope H a p := by
    refine le_csInf ((ici_inter_Icc_nonempty ha0 hp).image H) ?_
    rintro _ ⟨q, ⟨hq0, hql, hqu⟩, rfl⟩; rw [max_eq_left ha0] at hql hqu
    have hqp := hball hq0 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hqp; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
theorem tendsto_hamiltonianSupEnvelope_nhdsGE_zero {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0))
    {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun a : ℝ ↦ hamiltonianSupEnvelope H a p) (𝓝[≥] 0) (𝓝 (H p)) := by
  simpa only [hamiltonianSubEnvelope_neg, Pi.neg_apply, neg_neg] using
    (tendsto_hamiltonianSubEnvelope_nhdsGE_zero hH.neg hp).neg

end HamiltonianEnvelopes

section MetricViscosity

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric viscosity subsolution of `∂_t u + H(|\nabla u|) = 0` in `X × (0, ∞)`. -/
def IsMetricViscositySubsolution (H : ℝ → ℝ) (u : X × ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn u (univ ×ˢ Ioi (0 : ℝ)) ∧
  ∀ ψ₁ ψ₂ : X × ℝ → ℝ, IsLowerRegularTestFunction ψ₁ → IsMetricTestFunction ψ₂ →
    ∀ p : X × ℝ, 0 < p.2 → IsLocalMax (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p →
      deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
        hamiltonianSubEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p)
          (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) ≤ 0

/-- Metric viscosity supersolution of `∂_t u + H(|\nabla u|) = 0` in `X × (0, ∞)`. -/
def IsMetricViscositySupersolution (H : ℝ → ℝ) (u : X × ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn u (univ ×ˢ Ioi (0 : ℝ)) ∧
  ∀ ψ₁ ψ₂ : X × ℝ → ℝ, IsUpperRegularTestFunction ψ₁ → IsMetricTestFunction ψ₂ →
    ∀ p : X × ℝ, 0 < p.2 → IsLocalMin (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p →
      0 ≤ deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
        hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p)
          (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1)

/-- Metric viscosity solution of `∂_t u + H(|\nabla u|) = 0` in `X × (0, ∞)`. -/
def IsMetricViscositySolution (H : ℝ → ℝ) (u : X × ℝ → ℝ) : Prop :=
  IsMetricViscositySubsolution H u ∧ IsMetricViscositySupersolution H u
/-- Metric viscosity subsolution of `∂_t u - H(|\nabla u|) = 0` (`(HJ2)`). -/
def IsNegativeMetricViscositySubsolution (H : ℝ → ℝ) (u : X × ℝ → ℝ) : Prop :=
  IsMetricViscositySubsolution (-H) u
/-- Metric viscosity supersolution of `∂_t u - H(|\nabla u|) = 0` (`(HJ2)`). -/
def IsNegativeMetricViscositySupersolution (H : ℝ → ℝ) (u : X × ℝ → ℝ) : Prop :=
  IsMetricViscositySupersolution (-H) u
/-- Metric viscosity solution of `∂_t u - H(|\nabla u|) = 0` (`(HJ2)`). -/
def IsNegativeMetricViscositySolution (H : ℝ → ℝ) (u : X × ℝ → ℝ) : Prop :=
  IsMetricViscositySolution (-H) u

theorem isMetricViscositySubsolution_def (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsMetricViscositySubsolution H u ↔ UpperSemicontinuousOn u (univ ×ˢ Ioi (0 : ℝ)) ∧
      ∀ ψ₁ ψ₂ : X × ℝ → ℝ, IsLowerRegularTestFunction ψ₁ → IsMetricTestFunction ψ₂ →
        ∀ p : X × ℝ, 0 < p.2 → IsLocalMax (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p →
          deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
            hamiltonianSubEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p)
              (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) ≤ 0 := by rfl
theorem isMetricViscositySupersolution_def (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsMetricViscositySupersolution H u ↔ LowerSemicontinuousOn u (univ ×ˢ Ioi (0 : ℝ)) ∧
      ∀ ψ₁ ψ₂ : X × ℝ → ℝ, IsUpperRegularTestFunction ψ₁ → IsMetricTestFunction ψ₂ →
        ∀ p : X × ℝ, 0 < p.2 → IsLocalMin (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p →
          0 ≤ deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
            hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p)
              (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) := by rfl
@[grind =] theorem isMetricViscositySolution_iff (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsMetricViscositySolution H u ↔
      IsMetricViscositySubsolution H u ∧ IsMetricViscositySupersolution H u := by rfl
theorem isNegativeMetricViscositySubsolution_iff (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsNegativeMetricViscositySubsolution H u ↔ UpperSemicontinuousOn u (univ ×ˢ Ioi (0 : ℝ)) ∧
      ∀ ψ₁ ψ₂ : X × ℝ → ℝ, IsLowerRegularTestFunction ψ₁ → IsMetricTestFunction ψ₂ →
        ∀ p : X × ℝ, 0 < p.2 → IsLocalMax (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p →
          deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 -
            hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p)
              (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) ≤ 0 := by
  simp only [IsNegativeMetricViscositySubsolution, isMetricViscositySubsolution_def,
    hamiltonianSubEnvelope_neg, sub_eq_add_neg]
theorem isNegativeMetricViscositySupersolution_iff (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsNegativeMetricViscositySupersolution H u ↔ LowerSemicontinuousOn u (univ ×ˢ Ioi (0 : ℝ)) ∧
      ∀ ψ₁ ψ₂ : X × ℝ → ℝ, IsUpperRegularTestFunction ψ₁ → IsMetricTestFunction ψ₂ →
        ∀ p : X × ℝ, 0 < p.2 → IsLocalMin (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p →
          0 ≤ deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 -
            hamiltonianSubEnvelope H (upperSemicontinuousSlopeEnvelope ψ₂ p)
              (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) := by
  simp only [IsNegativeMetricViscositySupersolution, isMetricViscositySupersolution_def,
    hamiltonianSupEnvelope_neg, sub_eq_add_neg]
theorem isNegativeMetricViscositySolution_iff (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsNegativeMetricViscositySolution H u ↔
      IsNegativeMetricViscositySubsolution H u ∧
      IsNegativeMetricViscositySupersolution H u := by rfl

omit [PseudoMetricSpace X] in
private theorem deriv_neg_add_neg (ψ₁ ψ₂ : X × ℝ → ℝ) (p : X × ℝ) :
    deriv (fun t ↦ (-ψ₁) (p.1, t) + (-ψ₂) (p.1, t)) p.2 =
      -deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 := by
  rw [show (fun t ↦ (-ψ₁) (p.1, t) + (-ψ₂) (p.1, t)) = -(fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) by
    ext t; simp only [Pi.neg_apply]; ring, deriv.neg]

/-- Negation duality for metric viscosity subsolutions, supersolutions, and `(HJ2)` solutions. -/
theorem isMetricViscositySupersolution_iff_neg (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsMetricViscositySupersolution H u ↔ IsMetricViscositySubsolution (-H) (-u) := by
  constructor
  · intro ⟨hlsc, hvisc⟩
    refine ⟨hlsc.neg, fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmax ↦ ?_⟩
    have hmin : IsLocalMin (fun q ↦ u q - ((-ψ₁) q + (-ψ₂) q)) p := by
      have heq : (fun q ↦ u q - ((-ψ₁) q + (-ψ₂) q)) = fun q ↦ -((-u) q - (ψ₁ q + ψ₂ q)) := by
        ext q; simp only [Pi.neg_apply]; ring
      rw [heq]; exact hmax.neg
    have h := hvisc (-ψ₁) (-ψ₂) (isUpperRegularTestFunction_neg_iff.2 hψ₁) hψ₂.neg p hp hmin
    rw [deriv_neg_add_neg, show (fun x ↦ (-ψ₁) (x, p.2)) = -(fun x ↦ ψ₁ (x, p.2)) from rfl,
      metricLocalSlope_neg, upperSemicontinuousSlopeEnvelope_neg] at h
    rw [hamiltonianSubEnvelope_neg]; linarith
  · intro ⟨husc, hvisc⟩
    refine ⟨by simpa using husc.neg, fun ψ₁ ψ₂ hψ₁ hψ₂ p hp hmin ↦ ?_⟩
    have hmax : IsLocalMax (fun q ↦ (-u) q - ((-ψ₁) q + (-ψ₂) q)) p := by
      have heq : (fun q ↦ (-u) q - ((-ψ₁) q + (-ψ₂) q)) = fun q ↦ -(u q - (ψ₁ q + ψ₂ q)) := by
        ext q; simp only [Pi.neg_apply]; ring
      rw [heq]; exact hmin.neg
    have h := hvisc (-ψ₁) (-ψ₂) (isLowerRegularTestFunction_neg_iff.2 hψ₁) hψ₂.neg p hp hmax
    rw [deriv_neg_add_neg, show (fun x ↦ (-ψ₁) (x, p.2)) = -(fun x ↦ ψ₁ (x, p.2)) from rfl,
      metricLocalSlope_neg, upperSemicontinuousSlopeEnvelope_neg, hamiltonianSubEnvelope_neg] at h
    linarith
theorem isMetricViscositySubsolution_iff_neg (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsMetricViscositySubsolution H u ↔ IsMetricViscositySupersolution (-H) (-u) := by
  simpa using (isMetricViscositySupersolution_iff_neg (-H) (-u)).symm
theorem isNegativeMetricViscositySolution_iff_neg (H : ℝ → ℝ) (u : X × ℝ → ℝ) :
    IsNegativeMetricViscositySolution H u ↔ IsMetricViscositySolution H (-u) := by
  have h1 := isMetricViscositySubsolution_iff_neg (-H) u
  have h2 := isMetricViscositySupersolution_iff_neg (-H) u; rw [neg_neg] at h1 h2
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨h2.1 hb, h1.1 ha⟩, fun ⟨ha, hb⟩ ↦ ⟨h1.2 hb, h2.2 ha⟩⟩

private theorem lowerLocalSlope_le_add_of_isLocalMin_sub {f g h : X → ℝ} {x : X}
    (hg : HasFiniteLocalSlope g x) (hh : HasFiniteLocalSlope h x)
    (hmin : IsLocalMin (fun y ↦ f y - (g y + h y)) x) :
    lowerLocalSlope f x ≤ metricLocalSlope g x + metricLocalSlope h x := by
  have henn : ennrealLowerLocalSlope f x ≤
      ennrealMetricLocalSlope g x + ennrealMetricLocalSlope h x := by
    rw [ennrealLowerLocalSlope_def, ennrealMetricLocalSlope_def, ennrealMetricLocalSlope_def]
    refine (limsup_le_limsup ?_).trans (ENNReal.limsup_add_le _ _)
    filter_upwards [nhdsWithin_le_nhds hmin] with y (hy : f x - (g x + h x) ≤ f y - (g y + h y))
    have hdiff : f x - f y ≤ |g y - g x| + |h y - h x| := by
      linarith [abs_sub_comm (g y) (g x) ▸ le_abs_self (g x - g y),
        abs_sub_comm (h y) (h x) ▸ le_abs_self (h x - h y)]
    simp only [Pi.add_apply, ← ENNReal.add_div, edist_comm x y]
    refine ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal hdiff).trans_eq ?_) _
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]; simp [edist_dist, Real.dist_eq]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg, hh⟩) henn).trans
    (by rw [ENNReal.toReal_add hg hh]; rfl)

private theorem upperLocalSlope_le_add_of_isLocalMin_sub {f g h : X → ℝ} {x : X}
    (hf : HasFiniteLocalSlope f x) (hh : HasFiniteLocalSlope h x)
    (hmin : IsLocalMin (fun y ↦ f y - (g y + h y)) x) :
    upperLocalSlope g x ≤ metricLocalSlope f x + metricLocalSlope h x := by
  have hmin' : IsLocalMin (fun y ↦ (-g) y - ((-f) y + h y)) x := by
    convert hmin using 1; ext y; simp only [Pi.neg_apply]; ring
  have hf' : HasFiniteLocalSlope (-f) x := by
    rw [hasFiniteLocalSlope_def, ennrealMetricLocalSlope_neg]; exact hf
  have h1 := lowerLocalSlope_le_add_of_isLocalMin_sub hf' hh hmin'
  rwa [lowerLocalSlope_neg, metricLocalSlope_neg] at h1

/-- Classical consistency (`[GaS, Lemma 2.8]`): `u ∈ 𝒞̲` with `∂_t u + H(|\nabla u|) ≥ 0` is a
supersolution, and dually `u ∈ 𝒞̄` with `∂_t u + H(|\nabla u|) ≤ 0` is a subsolution. -/
theorem IsLowerRegularTestFunction.isMetricViscositySupersolution {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ} (hu : IsLowerRegularTestFunction u)
    (hpde : ∀ p : X × ℝ, 0 < p.2 →
      0 ≤ deriv (fun t ↦ u (p.1, t)) p.2 + H (metricLocalSlope (fun x ↦ u (x, p.2)) p.1)) :
    IsMetricViscositySupersolution H u := by
  refine ⟨hu.1.continuousOn.lowerSemicontinuousOn, fun φ₁ φ₂ hφ₁ hφ₂ p hp hmin ↦ ?_⟩
  have hmin_t : IsLocalMin (fun t ↦ u (p.1, t) - (φ₁ (p.1, t) + φ₂ (p.1, t))) p.2 :=
    hmin.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
  have hder0 : deriv (fun t ↦ u (p.1, t)) p.2 - deriv (fun t ↦ φ₁ (p.1, t) + φ₂ (p.1, t)) p.2 =
      0 := by
    have h0 := IsLocalMin.deriv_eq_zero hmin_t
    rwa [deriv_fun_sub (hu.1.2.1 p hp) ((hφ₁.1.2.1 p hp).fun_add (hφ₂.2.1 p hp))] at h0
  have hmin_x : IsLocalMin (fun y ↦ u (y, p.2) - (φ₁ (y, p.2) + φ₂ (y, p.2))) p.1 :=
    hmin.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
  have h1 := lowerLocalSlope_le_add_of_isLocalMin_sub
    (hφ₁.1.hasFiniteLocalSlope hp) (hφ₂.hasFiniteLocalSlope hp) hmin_x
  have h2 := upperLocalSlope_le_add_of_isLocalMin_sub
    (hu.1.hasFiniteLocalSlope hp) (hφ₂.hasFiniteLocalSlope hp) hmin_x
  rw [hu.2.1 p hp] at h1; rw [hφ₁.2.1 p hp] at h2
  have habs : |metricLocalSlope (fun x ↦ u (x, p.2)) p.1 -
      metricLocalSlope (fun x ↦ φ₁ (x, p.2)) p.1| ≤ upperSemicontinuousSlopeEnvelope φ₂ p := by
    rw [abs_le]; constructor <;>
      linarith [hφ₂.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hp]
  have hH_le := apply_le_hamiltonianSupEnvelope hH (upperSemicontinuousSlopeEnvelope_nonneg φ₂ p)
    (metricLocalSlope_nonneg (fun x ↦ u (x, p.2)) p.1) habs
  linarith [hpde p hp]

theorem IsUpperRegularTestFunction.isMetricViscositySubsolution {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ} (hu : IsUpperRegularTestFunction u)
    (hpde : ∀ p : X × ℝ, 0 < p.2 →
      deriv (fun t ↦ u (p.1, t)) p.2 + H (metricLocalSlope (fun x ↦ u (x, p.2)) p.1) ≤ 0) :
    IsMetricViscositySubsolution H u := by
  rw [isMetricViscositySubsolution_iff_neg]
  refine (isLowerRegularTestFunction_neg_iff.2 hu).isMetricViscositySupersolution hH.neg
    fun p hp ↦ ?_
  have hder : deriv (fun t ↦ (-u) (p.1, t)) p.2 = -deriv (fun t ↦ u (p.1, t)) p.2 := deriv.neg
  have hml : metricLocalSlope (fun x ↦ (-u) (x, p.2)) p.1 =
      metricLocalSlope (fun x ↦ u (x, p.2)) p.1 := metricLocalSlope_neg _ _
  rw [hder, hml]; simp only [Pi.neg_apply]; linarith [hpde p hp]

/-- General Lipschitz test-function consistency (`[GaS, Lemma 2.8]`) for sub/supersolutions. -/
theorem IsMetricTestFunction.isMetricViscositySubsolution_of_supEnvelope {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ} (hu : IsMetricTestFunction u)
    (hpde : ∀ p : X × ℝ, 0 < p.2 → deriv (fun t ↦ u (p.1, t)) p.2 +
        hamiltonianSupEnvelope H (upperSemicontinuousSlopeEnvelope u p) 0 ≤ 0) :
    IsMetricViscositySubsolution H u := by
  refine ⟨hu.continuousOn.upperSemicontinuousOn, fun φ₁ φ₂ hφ₁ hφ₂ p hp hmax ↦ ?_⟩
  have hmax_t : IsLocalMax (fun t ↦ u (p.1, t) - (φ₁ (p.1, t) + φ₂ (p.1, t))) p.2 :=
    hmax.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
  have h0 : deriv (fun t ↦ u (p.1, t)) p.2 - deriv (fun t ↦ φ₁ (p.1, t) + φ₂ (p.1, t)) p.2 = 0 := by
    have h0' := IsLocalMax.deriv_eq_zero hmax_t
    rwa [deriv_fun_sub (hu.2.1 p hp) ((hφ₁.1.2.1 p hp).fun_add (hφ₂.2.1 p hp))] at h0'
  have hmin_x : IsLocalMin (fun y ↦ (-u) (y, p.2) - ((-φ₁) (y, p.2) + (-φ₂) (y, p.2))) p.1 := by
    have heq : (fun y ↦ (-u) (y, p.2) - ((-φ₁) (y, p.2) + (-φ₂) (y, p.2))) =
        fun y ↦ -(u (y, p.2) - (φ₁ (y, p.2) + φ₂ (y, p.2))) := by
      ext y; simp only [Pi.neg_apply]; ring
    rw [heq]; exact (hmax.comp_continuous (continuous_id.prodMk continuous_const).continuousAt).neg
  have hslope := upperLocalSlope_le_add_of_isLocalMin_sub
    (hu.neg.hasFiniteLocalSlope hp) (hφ₂.neg.hasFiniteLocalSlope hp) hmin_x
  rw [show (fun y ↦ (-φ₁) (y, p.2)) = -(fun y ↦ φ₁ (y, p.2)) from rfl, upperLocalSlope_neg,
    hφ₁.2.1 p hp,
    show metricLocalSlope (fun y ↦ (-u) (y, p.2)) p.1 = metricLocalSlope (fun y ↦ u (y, p.2)) p.1
      from metricLocalSlope_neg _ _,
    show metricLocalSlope (fun y ↦ (-φ₂) (y, p.2)) p.1 = metricLocalSlope (fun y ↦ φ₂ (y, p.2)) p.1
      from metricLocalSlope_neg _ _] at hslope
  set q : ℝ := max (metricLocalSlope (fun x ↦ φ₁ (x, p.2)) p.1 -
    upperSemicontinuousSlopeEnvelope φ₂ p) 0
  have hq0 : 0 ≤ q := le_max_right _ 0
  have hq_φ₂ : |q - metricLocalSlope (fun x ↦ φ₁ (x, p.2)) p.1| ≤
      upperSemicontinuousSlopeEnvelope φ₂ p := by
    rw [abs_le]
    exact ⟨by linarith [le_max_left (metricLocalSlope (fun x ↦ φ₁ (x, p.2)) p.1 -
      upperSemicontinuousSlopeEnvelope φ₂ p) 0],
      sub_le_iff_le_add.2 (max_le (by linarith [upperSemicontinuousSlopeEnvelope_nonneg φ₂ p])
        (by linarith [metricLocalSlope_nonneg (fun x ↦ φ₁ (x, p.2)) p.1,
          upperSemicontinuousSlopeEnvelope_nonneg φ₂ p]))⟩
  have hq_u : |q - 0| ≤ upperSemicontinuousSlopeEnvelope u p := by
    rw [sub_zero, abs_of_nonneg hq0]
    exact max_le (by linarith [hu.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hp,
      hφ₂.metricLocalSlope_le_upperSemicontinuousSlopeEnvelope hp])
      (upperSemicontinuousSlopeEnvelope_nonneg u p)
  have hsub := hamiltonianSubEnvelope_le_apply hH
    (upperSemicontinuousSlopeEnvelope_nonneg φ₂ p) hq0 hq_φ₂
  have hsup := apply_le_hamiltonianSupEnvelope hH
    (upperSemicontinuousSlopeEnvelope_nonneg u p) hq0 hq_u
  linarith [hpde p hp]

theorem IsMetricTestFunction.isMetricViscositySupersolution_of_subEnvelope {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ} (hu : IsMetricTestFunction u)
    (hpde : ∀ p : X × ℝ, 0 < p.2 → 0 ≤ deriv (fun t ↦ u (p.1, t)) p.2 +
        hamiltonianSubEnvelope H (upperSemicontinuousSlopeEnvelope u p) 0) :
    IsMetricViscositySupersolution H u := by
  rw [isMetricViscositySupersolution_iff_neg]
  refine hu.neg.isMetricViscositySubsolution_of_supEnvelope hH.neg fun p hp ↦ ?_
  have hder : deriv (fun t ↦ (-u) (p.1, t)) p.2 = -deriv (fun t ↦ u (p.1, t)) p.2 := deriv.neg
  rw [hder, upperSemicontinuousSlopeEnvelope_neg, hamiltonianSupEnvelope_neg]; linarith [hpde p hp]

/-- Lipschitz and Ekeland distance test-perturbation monotonicity for sub/supersolutions. -/
theorem IsMetricViscositySubsolution.deriv_add_hamiltonianSubEnvelope_le_of_slope_le {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ} (hu : IsMetricViscositySubsolution H u)
    {ψ₁ ψ₂ : X × ℝ → ℝ} (hψ₁ : IsLowerRegularTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂)
    {p : X × ℝ} (hp : 0 < p.2) (hmax : IsLocalMax (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p)
    {K : ℝ} (hK : upperSemicontinuousSlopeEnvelope ψ₂ p ≤ K) :
    deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
      hamiltonianSubEnvelope H K (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) ≤ 0 := by
  linarith [hu.2 ψ₁ ψ₂ hψ₁ hψ₂ p hp hmax, hamiltonianSubEnvelope_anti hH
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p) hK
    (metricLocalSlope_nonneg (fun x ↦ ψ₁ (x, p.2)) p.1)]
theorem IsMetricViscositySupersolution.le_deriv_add_hamiltonianSupEnvelope_of_slope_le {H : ℝ → ℝ}
    (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ} (hu : IsMetricViscositySupersolution H u)
    {ψ₁ ψ₂ : X × ℝ → ℝ} (hψ₁ : IsUpperRegularTestFunction ψ₁) (hψ₂ : IsMetricTestFunction ψ₂)
    {p : X × ℝ} (hp : 0 < p.2) (hmin : IsLocalMin (fun q ↦ u q - (ψ₁ q + ψ₂ q)) p)
    {K : ℝ} (hK : upperSemicontinuousSlopeEnvelope ψ₂ p ≤ K) :
    0 ≤ deriv (fun t ↦ ψ₁ (p.1, t) + ψ₂ (p.1, t)) p.2 +
      hamiltonianSupEnvelope H K (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) := by
  linarith [hu.2 ψ₁ ψ₂ hψ₁ hψ₂ p hp hmin, hamiltonianSupEnvelope_mono hH
    (upperSemicontinuousSlopeEnvelope_nonneg ψ₂ p) hK
    (metricLocalSlope_nonneg (fun x ↦ ψ₁ (x, p.2)) p.1)]

theorem IsMetricViscositySubsolution.deriv_add_hamiltonianSubEnvelope_le_of_dist_perturbation
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ}
    (hu : IsMetricViscositySubsolution H u) {ψ₁ : X × ℝ → ℝ} (hψ₁ : IsLowerRegularTestFunction ψ₁)
    {δ : ℝ} (hδ : 0 ≤ δ) (x₀ : X) {g : ℝ → ℝ}
    (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t) (hg_cont : ContinuousOn (deriv g) (Ioi 0))
    {p : X × ℝ} (hp : 0 < p.2)
    (hmax : IsLocalMax (fun q ↦ u q - (ψ₁ q + (δ * dist q.1 x₀ + g q.2))) p) :
    deriv (fun t ↦ ψ₁ (p.1, t) + (δ * dist p.1 x₀ + g t)) p.2 +
      hamiltonianSubEnvelope H δ (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) ≤ 0 :=
  hu.deriv_add_hamiltonianSubEnvelope_le_of_slope_le hH hψ₁
    (isMetricTestFunction_mul_dist_add (X := X) hδ x₀ hg_diff hg_cont) hp hmax
    (upperSemicontinuousSlopeEnvelope_mul_dist_add_le (X := X) hδ x₀ g p)
theorem IsMetricViscositySupersolution.le_deriv_add_hamiltonianSupEnvelope_of_dist_perturbation
    {H : ℝ → ℝ} (hH : ContinuousOn H (Ici 0)) {u : X × ℝ → ℝ}
    (hu : IsMetricViscositySupersolution H u) {ψ₁ : X × ℝ → ℝ}
    (hψ₁ : IsUpperRegularTestFunction ψ₁) {δ : ℝ} (hδ : 0 ≤ δ) (x₀ : X) {g : ℝ → ℝ}
    (hg_diff : ∀ t > 0, DifferentiableAt ℝ g t) (hg_cont : ContinuousOn (deriv g) (Ioi 0))
    {p : X × ℝ} (hp : 0 < p.2)
    (hmin : IsLocalMin (fun q ↦ u q - (ψ₁ q + (δ * dist q.1 x₀ + g q.2))) p) :
    0 ≤ deriv (fun t ↦ ψ₁ (p.1, t) + (δ * dist p.1 x₀ + g t)) p.2 +
      hamiltonianSupEnvelope H δ (metricLocalSlope (fun x ↦ ψ₁ (x, p.2)) p.1) :=
  hu.le_deriv_add_hamiltonianSupEnvelope_of_slope_le hH hψ₁
    (isMetricTestFunction_mul_dist_add (X := X) hδ x₀ hg_diff hg_cont) hp hmin
    (upperSemicontinuousSlopeEnvelope_mul_dist_add_le (X := X) hδ x₀ g p)

end MetricViscosity

section ViscosityWitnesses

/-- Positive witness on `ℝ`: `(x, t) ↦ x - t` solves `∂_t u + |\nabla u| = 0`. -/
theorem isMetricViscositySolution_eikonal_sub :
    IsMetricViscositySolution id (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  have hmt : IsMetricTestFunction (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
    convert isMetricTestFunction_of_separable (X := ℝ) LocallyLipschitz.id (g := fun t : ℝ ↦ -t)
      (fun _ _ ↦ differentiableAt_id.neg)
      (by simpa [deriv.neg, deriv_id''] using continuousOn_const) using 1
    ext p; simp [sub_eq_add_neg]
  have hslope (p : ℝ × ℝ) : metricLocalSlope (fun x : ℝ ↦ x - p.2) p.1 = 1 ∧
      lowerLocalSlope (fun x : ℝ ↦ x - p.2) p.1 = 1 ∧
      upperLocalSlope (fun x : ℝ ↦ x - p.2) p.1 = 1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x - p.2) 1 p.1 := (hasDerivAt_id p.1).sub_const p.2
    simp [HasDerivAt.metricLocalSlope_eq_abs hd, HasDerivAt.lowerLocalSlope_eq_abs hd,
      HasDerivAt.upperLocalSlope_eq_abs hd]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ metricLocalSlope (fun x ↦ x - p.2) p.1)
      (univ ×ˢ Ioi (0 : ℝ)) := by
    have : (fun p : ℝ × ℝ ↦ metricLocalSlope (fun x ↦ x - p.2) p.1) = fun _ ↦ 1 := by
      ext p; exact (hslope p).1
    rw [this]; exact continuousOn_const
  refine ⟨IsUpperRegularTestFunction.isMetricViscositySubsolution continuous_id.continuousOn
      ⟨hmt, fun p _ ↦ by rw [(hslope p).2.2, (hslope p).1], hcont⟩ fun p _ ↦ by
        simp [(hslope p).1],
    IsLowerRegularTestFunction.isMetricViscositySupersolution continuous_id.continuousOn
      ⟨hmt, fun p _ ↦ by rw [(hslope p).2.1, (hslope p).1], hcont⟩ fun p _ ↦ by
        simp [(hslope p).1]⟩

/-- Separating witness on `ℝ`: `(x, t) ↦ t` is a supersolution but not a subsolution of
`∂_t u + |\nabla u| = 0`. -/
theorem isMetricViscositySupersolution_eikonal_snd :
    IsMetricViscositySupersolution id (fun p : ℝ × ℝ ↦ p.2) := by
  have hlow := isLowerRegularTestFunction_of_time (X := ℝ) (g := fun t : ℝ ↦ t)
    (fun _ _ ↦ differentiableAt_id) (by simpa [deriv_id''] using continuousOn_const)
  refine hlow.isMetricViscositySupersolution continuous_id.continuousOn fun p _ ↦ ?_
  rw [deriv_id'', metricLocalSlope_const]; simp
theorem not_isMetricViscositySubsolution_eikonal_snd :
    ¬ IsMetricViscositySubsolution id (fun p : ℝ × ℝ ↦ p.2) := fun hsub ↦ by
  have hlow := isLowerRegularTestFunction_of_time (X := ℝ) (g := fun t : ℝ ↦ t)
    (fun _ _ ↦ differentiableAt_id) (by simpa [deriv_id''] using continuousOn_const)
  have hineq := hsub.2 (fun q ↦ q.2) (fun _ ↦ 0) hlow (isMetricTestFunction_const 0)
    (0, 1) one_pos (Eventually.of_forall fun _ ↦ by simp)
  simp only [add_zero, deriv_id'', upperSemicontinuousSlopeEnvelope_const, metricLocalSlope_const,
    hamiltonianSubEnvelope_zero_of_nonneg _ le_rfl, id_eq] at hineq
  norm_num at hineq

end ViscosityWitnesses

/-! ### 5. Product-compact spatial Ekeland variational principle -/

section ProductEkeland

/-- **Product-compact spatial Ekeland variational principle.** Let `M` be a complete metric space,
`K` a topological space, `s ⊆ K` a nonempty compact set, and `Φ : M × K → ℝ` upper semicontinuous
and bounded above on `univ ×ˢ s`. For any `(m₀, k₀) ∈ univ ×ˢ s` and `δ > 0`, there exists
`(m̂, k̂) ∈ univ ×ˢ s` with `Φ (m₀, k₀) ≤ Φ (m̂, k̂) - δ * dist m̂ m₀` maximizing
`(m, k) ↦ Φ (m, k) - δ * dist m m̂` over `univ ×ˢ s`, strictly whenever `m ≠ m̂`. -/
theorem exists_max_sub_mul_dist_on_prod_compact_of_upperSemicontinuousOn
    {M K : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace K]
    {s : Set K} (hs_ne : s.Nonempty) (hs_cpt : IsCompact s)
    {Φ : M × K → ℝ} (hΦ_usc : UpperSemicontinuousOn Φ (univ ×ˢ s))
    (hΦ_bdd : BddAbove (Φ '' (univ ×ˢ s)))
    (m₀ : M) {k₀ : K} (hk₀ : k₀ ∈ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ mHat : M, ∃ kHat ∈ s, Φ (m₀, k₀) ≤ Φ (mHat, kHat) - δ * dist mHat m₀ ∧
      (∀ m : M, ∀ k ∈ s, Φ (m, k) - δ * dist m mHat ≤ Φ (mHat, kHat)) ∧
      (∀ m : M, m ≠ mHat → ∀ k ∈ s, Φ (m, k) - δ * dist m mHat < Φ (mHat, kHat)) := by
  have hslice (m : M) : UpperSemicontinuousOn (fun k ↦ Φ (m, k)) s := fun k hk c hc ↦
    ((continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin (s := s)
      (t := univ ×ˢ s) (fun k' hk' ↦ ⟨mem_univ m, hk'⟩)) (hΦ_usc (m, k) ⟨mem_univ m, hk⟩ c hc)
  set ψ : M → ℝ := fun m ↦ sSup ((fun k ↦ Φ (m, k)) '' s)
  have hψ_att (m : M) : ∃ k ∈ s, Φ (m, k) = ψ m ∧ ∀ k' ∈ s, Φ (m, k') ≤ ψ m := by
    obtain ⟨k, hk, hmax⟩ := (hslice m).exists_isMaxOn hs_ne hs_cpt
    have heq : ψ m = Φ (m, k) :=
      le_antisymm (csSup_le (hs_ne.image _) (by rintro _ ⟨k', hk', rfl⟩; exact hmax hk'))
        (le_csSup ⟨Φ (m, k), by rintro _ ⟨k', hk', rfl⟩; exact hmax hk'⟩ ⟨k, hk, rfl⟩)
    exact ⟨k, hk, heq.symm, fun k' hk' ↦ heq ▸ hmax hk'⟩
  have hψ_usc : UpperSemicontinuous ψ := fun m c hc ↦ by
    have hcover : ∀ k ∈ s, ∃ U : Set M, ∃ V : Set K, IsOpen U ∧ IsOpen V ∧ m ∈ U ∧ k ∈ V ∧
        ∀ m' ∈ U, ∀ k' ∈ V ∩ s, Φ (m', k') < c := fun k hk ↦ by
      obtain ⟨_, _, _, hle⟩ := hψ_att m; obtain ⟨W, hWopen, hWmk, hWsub⟩ := mem_nhdsWithin.1
        (hΦ_usc (m, k) ⟨mem_univ m, hk⟩ c ((hle k hk).trans_lt hc))
      obtain ⟨U, V, hUopen, hVopen, hmU, hkV, hUV⟩ := isOpen_prod_iff.1 hWopen m k hWmk
      exact ⟨U, V, hUopen, hVopen, hmU, hkV, fun m' hm' k' hk' ↦
        hWsub ⟨hUV ⟨hm', hk'.1⟩, ⟨mem_univ m', hk'.2⟩⟩⟩
    choose U V hUopen hVopen hmU hkV hlt using hcover
    obtain ⟨t, ht⟩ := hs_cpt.elim_finite_subcover (fun k : {k // k ∈ s} ↦ V k.val k.property)
      (fun k ↦ hVopen k.val k.property) fun k hk ↦ mem_iUnion.2 ⟨⟨k, hk⟩, hkV k hk⟩
    filter_upwards [(Filter.biInter_finset_mem t).2 fun k _ ↦
      (hUopen k.val k.property).mem_nhds (hmU k.val k.property)] with m' hm'
    obtain ⟨k', hk's, hk'eq, _⟩ := hψ_att m'; obtain ⟨k₀, hk₀t, hk'V⟩ := mem_iUnion₂.1 (ht hk's)
    exact hk'eq ▸ hlt k₀.val k₀.property m' (mem_iInter₂.1 hm' k₀ hk₀t) k' ⟨hk'V, hk's⟩
  have hφ_bdd : BddBelow (range fun m : M ↦ -ψ m) := by
    obtain ⟨B, hB⟩ := hΦ_bdd; refine ⟨-B, ?_⟩
    rintro _ ⟨m, rfl⟩; obtain ⟨k, hk, hkeq, _⟩ := hψ_att m
    linarith [hkeq ▸ hB ⟨(m, k), ⟨mem_univ m, hk⟩, rfl⟩]
  obtain ⟨mHat, hstep, hstrict⟩ :=
    hψ_usc.neg.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hδ m₀
  simp only [Pi.neg_apply] at hstep hstrict
  obtain ⟨kHat, hkHat, hkHat_eq, hkHat_max⟩ := hψ_att mHat; obtain ⟨_, _, _, hm₀_max⟩ := hψ_att m₀
  refine ⟨mHat, kHat, hkHat, by linarith [hm₀_max k₀ hk₀], fun m k hk ↦ ?_, fun m hm k hk ↦ ?_⟩
  · by_cases hm : m = mHat
    · subst hm; rw [dist_self, mul_zero, sub_zero, hkHat_eq]; exact hkHat_max k hk
    · obtain ⟨_, _, _, hm_max⟩ := hψ_att m; linarith [hm_max k hk, hstrict m hm]
  · obtain ⟨_, _, _, hm_max⟩ := hψ_att m; linarith [hm_max k hk, hstrict m hm]

end ProductEkeland

end PaperLib.MetricViscosity
