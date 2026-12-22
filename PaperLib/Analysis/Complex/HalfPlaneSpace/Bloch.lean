module

public import PaperLib.Analysis.Complex.BlochBMOA
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Analysis.Complex.HalfPlaneRigidity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper Half-Plane Bloch Space $B_\infty(\Pi_+)$ and Boundary Rigidity

Develops the functional-analytic framework for the upper half-plane Bloch space $B_\infty(\Pi_+)$
on $\Pi_+ = \{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$ (`UpperHalfPlane.upperHalfPlaneSet`),
bridging `Complex.IsBlochUHP` to the extended Bloch seminorm/norm, constructing the complex Banach
space `Complex.HalfPlaneBlochSpace` with norm $\|f\|_{B_\infty(\Pi_+)} = |f(i)| + B(f)$,
embedding $H^\infty(\Pi_+) \hookrightarrow B_\infty(\Pi_+)$ with constant $3$, establishing
concrete witnesses including $z \mapsto \exp(i z)$, and proving boundary-vanishing Schwarz
reflection rigidity on $\Pi_+$.

## Main declarations

* `Complex.halfPlaneBlochESeminorm`, `Complex.halfPlaneBlochENorm`,
  `Complex.halfPlaneBlochESeminorm_lt_top_iff_isBlochUHP`: extended Bloch seminorm/norm and
  equivalence with `Complex.IsBlochUHP`.
* `Complex.HalfPlaneBlochSpace`, `Complex.HalfPlaneBlochSpace.mkOfDifferentiableOn`,
  `Complex.HalfPlaneBlochSpace.seminorm`, `Complex.HalfPlaneBlochSpace.norm_def`,
  `Complex.HalfPlaneBlochSpace.coe_norm_eq_halfPlaneBlochENorm`: Banach space $B_\infty(\Pi_+)$
  normalized to `0` outside $\Pi_+$.
* `Complex.HalfPlaneBlochSpace.instNormedAddCommGroup`,
  `Complex.HalfPlaneBlochSpace.instNormedSpaceComplex`,
  `Complex.HalfPlaneBlochSpace.instNormedSpaceReal`,
  `Complex.HalfPlaneBlochSpace.instCompleteSpace`, `Complex.HalfPlaneBlochSpace.instNontrivial`:
  Banach space and nontriviality instances.
* `Complex.HalfPlaneBlochSpace.norm_sub_I_le`, `Complex.HalfPlaneBlochSpace.norm_apply_le`,
  `Complex.HalfPlaneBlochSpace.norm_apply_le_of_mem_compact`,
  `Complex.HalfPlaneBlochSpace.evalCLM`, `Complex.HalfPlaneBlochSpace.derivEvalCLM`:
  pointwise/compact-set uniform bounds and continuous evaluation functionals.
* `Complex.IsBoundedHolomorphicOn.isBlochUHP`, `Complex.HalfPlaneBlochSpace.ofBoundedHolomorphic`,
  `Complex.HalfPlaneBlochSpace.norm_ofBoundedHolomorphic_le`: embedding
  $H^\infty(\Pi_+) \hookrightarrow B_\infty(\Pi_+)$.
* `Complex.HalfPlaneBlochSpace.const`, `Complex.isBoundedHolomorphicOn_exp_I_mul`,
  `Complex.HalfPlaneBlochSpace.expIMul`: positive and non-constant concrete witnesses.
* `Complex.eqOn_zero_of_tendsto_nhdsWithin_uhp_real`,
  `Complex.eqOn_zero_of_norm_le_mul_sqrt_im_of_im_lt`, `Complex.eqOn_zero_of_norm_le_mul_sqrt_im`:
  boundary-vanishing Schwarz reflection rigidity on $\Pi_+$.

## References

* Ning Xu, *Integral-type operators from Hardy space to Bloch space on the upper half-plane*,
  arXiv:1212.1526 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Extended Bloch Seminorm, Extended Norm, and `IsBlochUHP` Bridge -/
section ExtendedSeminorm

/-- Extended upper half-plane Bloch seminorm
$\sup_{z \in \Pi_+} \mathrm{Im}\, z \, \|f'(z)\| \in [0, \infty]$. -/
noncomputable def halfPlaneBlochESeminorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 0 < z.im), ‖z.im‖ₑ * ‖deriv f z‖ₑ

/-- Definitional expansion of `Complex.halfPlaneBlochESeminorm`. -/
theorem halfPlaneBlochESeminorm_def (f : ℂ → ℂ) :
    halfPlaneBlochESeminorm f = ⨆ (z : ℂ) (_ : 0 < z.im), ‖z.im‖ₑ * ‖deriv f z‖ₑ := rfl

/-- Characterization of `halfPlaneBlochESeminorm f ≤ M` on the upper half-plane. -/
theorem halfPlaneBlochESeminorm_le_iff {f : ℂ → ℂ} {M : ℝ≥0∞} :
    halfPlaneBlochESeminorm f ≤ M ↔ ∀ z : ℂ, 0 < z.im → ‖z.im‖ₑ * ‖deriv f z‖ₑ ≤ M := by
  rw [halfPlaneBlochESeminorm_def]; simp only [iSup_le_iff]

/-- Pointwise weighted derivative bound by `halfPlaneBlochESeminorm f`. -/
theorem mul_enorm_deriv_le_halfPlaneBlochESeminorm (f : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖z.im‖ₑ * ‖deriv f z‖ₑ ≤ halfPlaneBlochESeminorm f :=
  le_iSup₂ (f := fun z (_ : 0 < z.im) ↦ ‖z.im‖ₑ * ‖deriv f z‖ₑ) z hz

/-- `halfPlaneBlochESeminorm` depends only on the values of `f` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneBlochESeminorm_congr_on_uhp {f g : ℂ → ℂ}
    (h : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneBlochESeminorm f = halfPlaneBlochESeminorm g := by
  simp only [halfPlaneBlochESeminorm_def]
  refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
  have hev : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz, h⟩
  rw [hev.deriv_eq]

@[simp] theorem halfPlaneBlochESeminorm_zero : halfPlaneBlochESeminorm (0 : ℂ → ℂ) = 0 := by
  simp [halfPlaneBlochESeminorm_def]

@[simp] theorem halfPlaneBlochESeminorm_neg (f : ℂ → ℂ) :
    halfPlaneBlochESeminorm (-f) = halfPlaneBlochESeminorm f := by
  simp only [halfPlaneBlochESeminorm_def]
  refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  rw [show (-f : ℂ → ℂ) = fun w ↦ -f w from rfl, deriv.fun_neg, eNorm_neg]

@[simp] theorem halfPlaneBlochESeminorm_const_smul (c : ℂ) (f : ℂ → ℂ) :
    halfPlaneBlochESeminorm (c • f) = ‖c‖ₑ * halfPlaneBlochESeminorm f := by
  simp only [halfPlaneBlochESeminorm_def]
  have hmul : ∀ z : ℂ, ‖z.im‖ₑ * ‖deriv (c • f) z‖ₑ = ‖c‖ₑ * (‖z.im‖ₑ * ‖deriv f z‖ₑ) :=
    fun z ↦ by
      rw [show (c • f : ℂ → ℂ) = fun w ↦ c * f w from rfl, deriv_const_mul_field, eNorm_mul,
        mul_left_comm]
  simp_rw [hmul, ← ENNReal.mul_iSup]

/-- Subadditivity of `halfPlaneBlochESeminorm` for holomorphic functions on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneBlochESeminorm_add_le {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneBlochESeminorm (f + g) ≤ halfPlaneBlochESeminorm f + halfPlaneBlochESeminorm g := by
  rw [halfPlaneBlochESeminorm_le_iff]; intro z hz
  have hdf := hf.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hdg := hg.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  calc ‖z.im‖ₑ * ‖deriv (f + g) z‖ₑ
      = ‖z.im‖ₑ * ‖deriv f z + deriv g z‖ₑ := by
        rw [show (f + g : ℂ → ℂ) = fun w ↦ f w + g w from rfl, deriv_fun_add hdf hdg]
    _ ≤ ‖z.im‖ₑ * (‖deriv f z‖ₑ + ‖deriv g z‖ₑ) :=
        mul_le_mul_of_nonneg_left (eNorm_add_le _ _) zero_le
    _ = ‖z.im‖ₑ * ‖deriv f z‖ₑ + ‖z.im‖ₑ * ‖deriv g z‖ₑ := mul_add _ _ _
    _ ≤ halfPlaneBlochESeminorm f + halfPlaneBlochESeminorm g :=
        add_le_add (mul_enorm_deriv_le_halfPlaneBlochESeminorm f hz)
          (mul_enorm_deriv_le_halfPlaneBlochESeminorm g hz)

/-- Extended upper half-plane Bloch norm
$\|f(i)\| + \sup_{z \in \Pi_+} \mathrm{Im}\, z \, \|f'(z)\| \in [0, \infty]$. -/
noncomputable def halfPlaneBlochENorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ‖f Complex.I‖ₑ + halfPlaneBlochESeminorm f

/-- Definitional expansion of `Complex.halfPlaneBlochENorm`. -/
theorem halfPlaneBlochENorm_def (f : ℂ → ℂ) :
    halfPlaneBlochENorm f = ‖f Complex.I‖ₑ + halfPlaneBlochESeminorm f := rfl

/-- `halfPlaneBlochENorm` depends only on the values of `f` on `UpperHalfPlane.upperHalfPlaneSet`.
-/
theorem halfPlaneBlochENorm_congr_on_uhp {f g : ℂ → ℂ}
    (h : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneBlochENorm f = halfPlaneBlochENorm g := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  rw [halfPlaneBlochENorm_def, halfPlaneBlochENorm_def, h hI,
    halfPlaneBlochESeminorm_congr_on_uhp h]

@[simp] theorem halfPlaneBlochENorm_zero : halfPlaneBlochENorm (0 : ℂ → ℂ) = 0 := by
  simp [halfPlaneBlochENorm_def]

@[simp] theorem halfPlaneBlochENorm_neg (f : ℂ → ℂ) :
    halfPlaneBlochENorm (-f) = halfPlaneBlochENorm f := by simp [halfPlaneBlochENorm_def]

@[simp] theorem halfPlaneBlochENorm_const_smul (c : ℂ) (f : ℂ → ℂ) :
    halfPlaneBlochENorm (c • f) = ‖c‖ₑ * halfPlaneBlochENorm f := by
  simp [halfPlaneBlochENorm_def, mul_add]

/-- Subadditivity of `halfPlaneBlochENorm` for holomorphic functions on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneBlochENorm_add_le {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneBlochENorm (f + g) ≤ halfPlaneBlochENorm f + halfPlaneBlochENorm g := by
  simp only [halfPlaneBlochENorm_def, Pi.add_apply]
  calc ‖f Complex.I + g Complex.I‖ₑ + halfPlaneBlochESeminorm (f + g)
      ≤ (‖f Complex.I‖ₑ + ‖g Complex.I‖ₑ) +
          (halfPlaneBlochESeminorm f + halfPlaneBlochESeminorm g) :=
        add_le_add (eNorm_add_le _ _) (halfPlaneBlochESeminorm_add_le hf hg)
    _ = (‖f Complex.I‖ₑ + halfPlaneBlochESeminorm f) +
          (‖g Complex.I‖ₑ + halfPlaneBlochESeminorm g) := by ac_rfl

private lemma enorm_im_mul_deriv_eq {f : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im) :
    ‖z.im‖ₑ * ‖deriv f z‖ₑ = ENNReal.ofReal (z.im * ‖deriv f z‖) := by
  rw [Real.eNorm_eq_ofReal hz.le, ← ofReal_norm, ← ENNReal.ofReal_mul hz.le]

/-- Equivalence between `halfPlaneBlochESeminorm f < ⊤` and `Complex.IsBlochUHP f` for functions
holomorphic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneBlochESeminorm_lt_top_iff_isBlochUHP {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet) :
    halfPlaneBlochESeminorm f < ⊤ ↔ IsBlochUHP f := by
  rw [isBlochUHP_iff]
  constructor
  · intro hlt; refine ⟨hf, (halfPlaneBlochESeminorm f).toReal, fun z hz ↦ ?_⟩
    have hle : ENNReal.ofReal (z.im * ‖deriv f z‖) ≤
        ENNReal.ofReal (halfPlaneBlochESeminorm f).toReal := by
      rw [← enorm_im_mul_deriv_eq hz, ENNReal.ofReal_toReal hlt.ne]
      exact mul_enorm_deriv_le_halfPlaneBlochESeminorm f hz
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  · rintro ⟨_, M, hM⟩
    have hle : halfPlaneBlochESeminorm f ≤ ENNReal.ofReal (max M 0) := by
      rw [halfPlaneBlochESeminorm_le_iff]; intro z hz; rw [enorm_im_mul_deriv_eq hz]
      exact ENNReal.ofReal_le_ofReal ((hM z hz).trans (le_max_left M 0))
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Full characterization of `Complex.IsBlochUHP` via holomorphicity on
`UpperHalfPlane.upperHalfPlaneSet` and finiteness of `halfPlaneBlochESeminorm`. -/
theorem isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top {f : ℂ → ℂ} :
    IsBlochUHP f ↔
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧ halfPlaneBlochESeminorm f < ⊤ :=
  ⟨fun hf ↦ ⟨(isBlochUHP_iff.mp hf).1,
      (halfPlaneBlochESeminorm_lt_top_iff_isBlochUHP (isBlochUHP_iff.mp hf).1).mpr hf⟩,
    fun ⟨hd, hlt⟩ ↦ (halfPlaneBlochESeminorm_lt_top_iff_isBlochUHP hd).mp hlt⟩

lemma IsBlochUHP.halfPlaneBlochESeminorm_lt_top {f : ℂ → ℂ} (hf : IsBlochUHP f) :
    halfPlaneBlochESeminorm f < ⊤ :=  (isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top.mp hf).2

lemma IsBlochUHP.halfPlaneBlochENorm_lt_top {f : ℂ → ℂ} (hf : IsBlochUHP f) :
    halfPlaneBlochENorm f < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, hf.halfPlaneBlochESeminorm_lt_top⟩

/-- `Complex.IsBlochUHP` is invariant under pointwise equality on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem IsBlochUHP.congr {f g : ℂ → ℂ} (hf : IsBlochUHP f)
    (h : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) : IsBlochUHP g := by
  rw [isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top] at hf ⊢
  exact ⟨hf.1.congr fun z hz ↦ (h hz).symm, (halfPlaneBlochESeminorm_congr_on_uhp h) ▸ hf.2⟩

lemma isBlochUHP_zero : IsBlochUHP (0 : ℂ → ℂ) :=
  isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top.mpr ⟨differentiableOn_const 0, by simp⟩

lemma IsBlochUHP.neg {f : ℂ → ℂ} (hf : IsBlochUHP f) : IsBlochUHP (-f) := by
  rw [isBlochUHP_iff_halfPlaneBlochESeminorm_lt_top] at hf ⊢; exact ⟨hf.1.neg, by simpa using hf.2⟩

lemma IsBlochUHP.sub {f g : ℂ → ℂ} (hf : IsBlochUHP f) (hg : IsBlochUHP g) : IsBlochUHP (f - g) :=
  (hf.add hg.neg).congr fun _ _ ↦ by simp [sub_eq_add_neg]

lemma IsBlochUHP.smul (c : ℂ) {f : ℂ → ℂ} (hf : IsBlochUHP f) : IsBlochUHP (c • f) :=
  hf.const_mul c
end ExtendedSeminorm

/-! ### Canonical Banach Space `Complex.HalfPlaneBlochSpace` -/

/-- The canonical upper half-plane Bloch Banach space $B_\infty(\Pi_+)$ of holomorphic functions on
`UpperHalfPlane.upperHalfPlaneSet` with finite Bloch seminorm, normalized to `0` outside
`UpperHalfPlane.upperHalfPlaneSet`. -/
structure HalfPlaneBlochSpace where
  /-- Underlying function `ℂ → ℂ`, normalized to `0` off `UpperHalfPlane.upperHalfPlaneSet`. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on `UpperHalfPlane.upperHalfPlaneSet`. -/
  differentiableOn' : DifferentiableOn ℂ toFun UpperHalfPlane.upperHalfPlaneSet
  /-- Normalization to `0` outside `UpperHalfPlane.upperHalfPlaneSet`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ UpperHalfPlane.upperHalfPlaneSet → toFun z = 0
  /-- Upper half-plane Bloch membership predicate `Complex.IsBlochUHP`. -/
  isBlochUHP' : IsBlochUHP toFun

namespace HalfPlaneBlochSpace

/-- Function-like coercion evaluating `f : HalfPlaneBlochSpace` on `ℂ`. -/
instance instFunLike : FunLike HalfPlaneBlochSpace ℂ ℂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] lemma toFun_eq_coe (f : HalfPlaneBlochSpace) : f.toFun = (f : ℂ → ℂ) := rfl

@[ext] theorem ext {f g : HalfPlaneBlochSpace} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma apply_eq_zero_of_notMem (f : HalfPlaneBlochSpace) {z : ℂ}
    (hz : z ∉ UpperHalfPlane.upperHalfPlaneSet) : f z = 0 := f.eq_zero_of_notMem' z hz

/-- Extensionality for `HalfPlaneBlochSpace` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem ext_on_uhp {f g : HalfPlaneBlochSpace}
    (h : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z = g z) : f = g := by
  ext z; by_cases hz : z ∈ UpperHalfPlane.upperHalfPlaneSet
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]

lemma differentiableOn (f : HalfPlaneBlochSpace) :
    DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet := f.differentiableOn'

lemma differentiableAt (f : HalfPlaneBlochSpace) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ f z :=
  f.differentiableOn.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

lemma analyticOnNhd (f : HalfPlaneBlochSpace) :
    AnalyticOnNhd ℂ f UpperHalfPlane.upperHalfPlaneSet :=
  f.differentiableOn.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet

lemma isBlochUHP (f : HalfPlaneBlochSpace) : IsBlochUHP f := f.isBlochUHP'

lemma halfPlaneBlochESeminorm_lt_top (f : HalfPlaneBlochSpace) :
    halfPlaneBlochESeminorm f < ⊤ := f.isBlochUHP.halfPlaneBlochESeminorm_lt_top

lemma halfPlaneBlochENorm_lt_top (f : HalfPlaneBlochSpace) :
    halfPlaneBlochENorm f < ⊤ := f.isBlochUHP.halfPlaneBlochENorm_lt_top

/-- Construct an element of `HalfPlaneBlochSpace` from a holomorphic function on
`UpperHalfPlane.upperHalfPlaneSet` satisfying a uniform Bloch derivative bound, normalizing it to
`0` outside `UpperHalfPlane.upperHalfPlaneSet`. -/
noncomputable def mkOfDifferentiableOn (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bound : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv g z‖ ≤ M) :
    HalfPlaneBlochSpace where
  toFun z := by classical exact if z ∈ UpperHalfPlane.upperHalfPlaneSet then g z else 0
  differentiableOn' := by refine hg_diff.congr fun _ hz ↦ ?_; classical simp [hz]
  eq_zero_of_notMem' _ hz := by classical simp [hz]
  isBlochUHP' := by
    refine (isBlochUHP_iff.mpr ⟨hg_diff, hg_bound⟩).congr fun _ hz ↦ ?_; classical simp [hz]

lemma mkOfDifferentiableOn_def (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bound : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv g z‖ ≤ M) (z : ℂ) :
    mkOfDifferentiableOn g hg_diff hg_bound z =
      by classical exact if z ∈ UpperHalfPlane.upperHalfPlaneSet then g z else 0 := rfl

@[simp, grind =] lemma mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bound : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv g z‖ ≤ M) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    mkOfDifferentiableOn g hg_diff hg_bound z = g z := by
  classical simp [mkOfDifferentiableOn_def, hz]

@[simp] lemma deriv_mkOfDifferentiableOn_of_mem (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bound : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖deriv g z‖ ≤ M) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (mkOfDifferentiableOn g hg_diff hg_bound) z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz,
      fun _ hw ↦ mkOfDifferentiableOn_of_mem g hg_diff hg_bound hw⟩)

/-- Construct an element of `HalfPlaneBlochSpace` directly from `Complex.IsBlochUHP`. -/
noncomputable def mkOfIsBlochUHP (g : ℂ → ℂ) (hg : IsBlochUHP g) : HalfPlaneBlochSpace :=
  mkOfDifferentiableOn g (isBlochUHP_iff.mp hg).1 (isBlochUHP_iff.mp hg).2

@[simp, grind =] lemma mkOfIsBlochUHP_of_mem (g : ℂ → ℂ) (hg : IsBlochUHP g) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : mkOfIsBlochUHP g hg z = g z :=
  mkOfDifferentiableOn_of_mem g _ _ hz

@[simp] lemma deriv_mkOfIsBlochUHP_of_mem (g : ℂ → ℂ) (hg : IsBlochUHP g) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : deriv (mkOfIsBlochUHP g hg) z = deriv g z :=
  deriv_mkOfDifferentiableOn_of_mem g _ _ hz

/-! #### Bloch Seminorm and Banach Space Instances -/

/-- The upper half-plane Bloch seminorm $B(f) = \sup_{z \in \Pi_+} \mathrm{Im}\, z \, |f'(z)|$. -/
noncomputable def seminorm (f : HalfPlaneBlochSpace) : ℝ :=
  (halfPlaneBlochESeminorm f).toReal

lemma seminorm_def (f : HalfPlaneBlochSpace) :
    f.seminorm = (halfPlaneBlochESeminorm f).toReal := rfl

lemma seminorm_nonneg (f : HalfPlaneBlochSpace) : 0 ≤ f.seminorm := ENNReal.toReal_nonneg

lemma ofReal_seminorm (f : HalfPlaneBlochSpace) :
    ENNReal.ofReal f.seminorm = halfPlaneBlochESeminorm f :=
  ENNReal.ofReal_toReal f.halfPlaneBlochESeminorm_lt_top.ne

/-- Pointwise weighted derivative bound `z.im * ‖deriv f z‖ ≤ f.seminorm`. -/
lemma im_mul_norm_deriv_le_seminorm (f : HalfPlaneBlochSpace) {z : ℂ} (hz : 0 < z.im) :
    z.im * ‖deriv f z‖ ≤ f.seminorm := by
  have hle : ENNReal.ofReal (z.im * ‖deriv f z‖) ≤ ENNReal.ofReal f.seminorm := by
    rw [← enorm_im_mul_deriv_eq hz, f.ofReal_seminorm]
    exact mul_enorm_deriv_le_halfPlaneBlochESeminorm f hz
  exact (ENNReal.ofReal_le_ofReal_iff f.seminorm_nonneg).mp hle

lemma seminorm_le_iff (f : HalfPlaneBlochSpace) {C : ℝ} :
    f.seminorm ≤ C ↔ ∀ z : ℂ, 0 < z.im → z.im * ‖deriv f z‖ ≤ C := by
  refine ⟨fun h z hz ↦ (f.im_mul_norm_deriv_le_seminorm hz).trans h, fun h ↦ ?_⟩
  have hC0 : 0 ≤ C := (mul_nonneg (by simp) (norm_nonneg _)).trans (h Complex.I (by simp))
  have hle : halfPlaneBlochESeminorm f ≤ ENNReal.ofReal C := by
    rw [halfPlaneBlochESeminorm_le_iff]; intro z hz; rw [enorm_im_mul_deriv_eq hz]
    exact ENNReal.ofReal_le_ofReal (h z hz)
  rw [← f.ofReal_seminorm] at hle; exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hle

/-- Zero element of `HalfPlaneBlochSpace`. -/
noncomputable instance instZero : Zero HalfPlaneBlochSpace where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, isBlochUHP_zero⟩

/-- Pointwise addition on `HalfPlaneBlochSpace`. -/
noncomputable instance instAdd : Add HalfPlaneBlochSpace where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    f.isBlochUHP.add g.isBlochUHP⟩

/-- Pointwise negation on `HalfPlaneBlochSpace`. -/
noncomputable instance instNeg : Neg HalfPlaneBlochSpace where
  neg f := ⟨fun z ↦ -f z, f.differentiableOn.neg,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz], f.isBlochUHP.neg⟩

/-- Pointwise subtraction on `HalfPlaneBlochSpace`. -/
noncomputable instance instSub : Sub HalfPlaneBlochSpace where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    f.isBlochUHP.sub g.isBlochUHP⟩

/-- Pointwise `ℂ`-scalar multiplication on `HalfPlaneBlochSpace`. -/
noncomputable instance instSMulComplex : SMul ℂ HalfPlaneBlochSpace where
  smul c f := ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz], f.isBlochUHP.smul c⟩

/-- Pointwise `ℝ`-scalar multiplication on `HalfPlaneBlochSpace`. -/
noncomputable instance instSMulReal : SMul ℝ HalfPlaneBlochSpace where smul r f := (r : ℂ) • f

@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : HalfPlaneBlochSpace) z = 0 := rfl

@[simp, grind =] lemma add_apply (f g : HalfPlaneBlochSpace) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] lemma neg_apply (f : HalfPlaneBlochSpace) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] lemma sub_apply (f g : HalfPlaneBlochSpace) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] lemma smul_apply (c : ℂ) (f : HalfPlaneBlochSpace) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] lemma real_smul_apply (r : ℝ) (f : HalfPlaneBlochSpace) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := rfl

/-- Additive commutative group structure on `HalfPlaneBlochSpace`. -/
noncomputable instance instAddCommGroup : AddCommGroup HalfPlaneBlochSpace where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

@[simp] lemma seminorm_zero : (0 : HalfPlaneBlochSpace).seminorm = 0 := by
  rw [seminorm_def, show (⇑(0 : HalfPlaneBlochSpace) : ℂ → ℂ) = 0 from funext zero_apply,
    halfPlaneBlochESeminorm_zero, ENNReal.toReal_zero]

@[simp] lemma seminorm_neg (f : HalfPlaneBlochSpace) : (-f).seminorm = f.seminorm := by
  rw [seminorm_def, seminorm_def, show (⇑(-f) : ℂ → ℂ) = -⇑f from funext (neg_apply f),
    halfPlaneBlochESeminorm_neg]

lemma seminorm_add_le (f g : HalfPlaneBlochSpace) :
    (f + g).seminorm ≤ f.seminorm + g.seminorm := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg f.seminorm_nonneg g.seminorm_nonneg),
    ENNReal.ofReal_add f.seminorm_nonneg g.seminorm_nonneg, ofReal_seminorm, ofReal_seminorm,
    ofReal_seminorm, show (⇑(f + g) : ℂ → ℂ) = ⇑f + ⇑g from funext (add_apply f g)]
  exact halfPlaneBlochESeminorm_add_le f.differentiableOn g.differentiableOn

lemma seminorm_smul (c : ℂ) (f : HalfPlaneBlochSpace) :
    (c • f).seminorm = ‖c‖ * f.seminorm := by
  rw [seminorm_def, seminorm_def, show (⇑(c • f) : ℂ → ℂ) = c • ⇑f from funext (smul_apply c f),
    halfPlaneBlochESeminorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

private lemma convex_uhp : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).im; change 0 < x.im at hx; change 0 < y.im at hy
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · nlinarith

/-- Normed additive commutative group structure on `Complex.HalfPlaneBlochSpace` with
`‖f‖ = ‖f Complex.I‖ + f.seminorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup HalfPlaneBlochSpace where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f Complex.I‖ + f.seminorm
  dist f g := ‖(-f + g) Complex.I‖ + (-f + g).seminorm
  dist_self f := by simp [neg_add_cancel]
  dist_comm f g := by rw [show -f + g = -(-g + f) by abel, neg_apply, norm_neg, seminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, add_apply]
    linarith [norm_add_le ((-f + g) Complex.I) ((-g + h) Complex.I),
      seminorm_add_le (-f + g) (-g + h)]
  eq_of_dist_eq_zero {f g} h := by
    have hI : (-f + g) Complex.I = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg ((-f + g) Complex.I), (-f + g).seminorm_nonneg])
    have hsem : (-f + g).seminorm = 0 :=
      by linarith [norm_nonneg ((-f + g) Complex.I), (-f + g).seminorm_nonneg]
    have hI_mem : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
    refine neg_add_eq_zero.mp <| ext_on_uhp fun z hz ↦ ?_
    refine (UpperHalfPlane.isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      convex_uhp.isPreconnected (-f + g).differentiableOn (fun w hw ↦ ?_) hz hI_mem).trans hI
    have hle := ((-f + g).im_mul_norm_deriv_le_seminorm hw).trans_eq hsem
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hw) (norm_nonneg _))
  dist_eq _ _ := rfl

/-- Complex normed vector space structure on `Complex.HalfPlaneBlochSpace`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ HalfPlaneBlochSpace where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _
  norm_smul_le c f := by
    change ‖(c • f) Complex.I‖ + (c • f).seminorm ≤ ‖c‖ * (‖f Complex.I‖ + f.seminorm)
    rw [smul_apply, norm_mul, seminorm_smul, mul_add]

/-- Real normed vector space structure on `Complex.HalfPlaneBlochSpace`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ HalfPlaneBlochSpace where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp
  norm_smul_le r f := by
    change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖
    simpa only [Complex.norm_real] using norm_smul_le (r : ℂ) f

/-- Compatibility of real and complex scalar multiplication on `HalfPlaneBlochSpace`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ HalfPlaneBlochSpace where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_assoc]

/-- Definitional unfolding of `‖f‖` on `HalfPlaneBlochSpace`. -/
lemma norm_def (f : HalfPlaneBlochSpace) : ‖f‖ = ‖f Complex.I‖ + f.seminorm := rfl

/-- Compatibility between `‖f‖ₑ` on `HalfPlaneBlochSpace` and `Complex.halfPlaneBlochENorm`. -/
theorem coe_norm_eq_halfPlaneBlochENorm (f : HalfPlaneBlochSpace) :
    ‖f‖ₑ = halfPlaneBlochENorm f := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_add (norm_nonneg _) f.seminorm_nonneg,
    ofReal_norm, f.ofReal_seminorm, halfPlaneBlochENorm_def]

lemma norm_apply_I_le (f : HalfPlaneBlochSpace) : ‖f Complex.I‖ ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.seminorm_nonneg]

lemma seminorm_le_norm (f : HalfPlaneBlochSpace) : f.seminorm ≤ ‖f‖ := by
  rw [norm_def]; linarith [norm_nonneg (f Complex.I)]

/-- Pointwise weighted derivative bound `z.im * ‖deriv f z‖ ≤ ‖f‖` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem im_mul_norm_deriv_le (f : HalfPlaneBlochSpace) {z : ℂ} (hz : 0 < z.im) :
    z.im * ‖deriv f z‖ ≤ ‖f‖ :=
  (f.im_mul_norm_deriv_le_seminorm hz).trans f.seminorm_le_norm

/-! #### Segment Growth Bound, Compact Uniform Bound, and Completeness -/

/-- Quantitative segment bound on `‖f z - f Complex.I‖` for `z ∈ UpperHalfPlane.upperHalfPlaneSet`.
-/
theorem norm_sub_I_le (f : HalfPlaneBlochSpace) {z : ℂ} (hz : 0 < z.im) :
    ‖f z - f Complex.I‖ ≤ (‖z - Complex.I‖ / min 1 z.im) * f.seminorm := by
  let γ : ℝ → ℂ := fun t ↦ Complex.I + (t : ℂ) * (z - Complex.I)
  have hmin : 0 < min 1 z.im := lt_min zero_lt_one hz
  have hγ_im : ∀ t ∈ uIcc (0 : ℝ) 1, min 1 z.im ≤ (γ t).im := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have him : (γ t).im = (1 - t) * 1 + t * z.im := by
      simp only [γ, add_im, I_im, mul_im, ofReal_re, ofReal_im, sub_im, zero_mul, add_zero]; ring
    rw [him]
    linarith [mul_le_mul_of_nonneg_left (min_le_left 1 z.im) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (min_le_right 1 z.im) ht.1]
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ UpperHalfPlane.upperHalfPlaneSet := fun t ht ↦
    hmin.trans_le (hγ_im t ht)
  let φ : ℝ → ℂ := fun t ↦ deriv f (γ t) * (z - Complex.I)
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hφ_cont : ContinuousOn φ (uIcc (0 : ℝ) 1) :=
    (f.analyticOnNhd.deriv.continuousOn.comp hγ_cont.continuousOn hγ_mem).mul continuousOn_const
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ f (γ s)) (φ t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℂ ↦ Complex.I + s * (z - Complex.I))
        (z - Complex.I) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (z - Complex.I)).const_add Complex.I
    simpa only [Function.comp_def, γ, φ] using
      ((f.differentiableAt (hγ_mem t ht)).hasDerivAt.comp (t : ℂ) hline).comp_ofReal
  have hftc : ∫ t in (0 : ℝ)..1, φ t = f z - f Complex.I := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ_cont.intervalIntegrable]; simp [γ]
  calc ‖f z - f Complex.I‖ = ‖∫ t in (0 : ℝ)..1, φ t‖ := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖φ t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, (‖z - Complex.I‖ / min 1 z.im) * f.seminorm := by
        refine intervalIntegral.integral_mono_on zero_le_one hφ_cont.norm.intervalIntegrable
          intervalIntegrable_const fun t ht ↦ ?_
        have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
        have hderiv_le : ‖deriv f (γ t)‖ ≤ f.seminorm / min 1 z.im := by
          rw [le_div_iff₀ hmin]
          calc ‖deriv f (γ t)‖ * min 1 z.im ≤ ‖deriv f (γ t)‖ * (γ t).im :=
                mul_le_mul_of_nonneg_left (hγ_im t ht') (norm_nonneg _)
            _ = (γ t).im * ‖deriv f (γ t)‖ := mul_comm _ _
            _ ≤ f.seminorm := f.im_mul_norm_deriv_le_seminorm (hγ_mem t ht')
        calc ‖φ t‖ = ‖deriv f (γ t)‖ * ‖z - Complex.I‖ := norm_mul _ _
          _ ≤ (f.seminorm / min 1 z.im) * ‖z - Complex.I‖ :=
              mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _)
          _ = (‖z - Complex.I‖ / min 1 z.im) * f.seminorm := by ring
    _ = (‖z - Complex.I‖ / min 1 z.im) * f.seminorm := by simp

/-- Pointwise growth bound on `UpperHalfPlane.upperHalfPlaneSet` in terms of `‖f‖`. -/
theorem norm_apply_le (f : HalfPlaneBlochSpace) {z : ℂ} (hz : 0 < z.im) :
    ‖f z‖ ≤ (1 + ‖z - Complex.I‖ / min 1 z.im) * ‖f‖ := by
  have hfac : 0 ≤ ‖z - Complex.I‖ / min 1 z.im :=
    div_nonneg (norm_nonneg _) (lt_min zero_lt_one hz).le
  have htri : ‖f z‖ ≤ ‖f Complex.I‖ + ‖f z - f Complex.I‖ := by
    simpa using norm_add_le (f Complex.I) (f z - f Complex.I)
  calc ‖f z‖ ≤ ‖f Complex.I‖ + (‖z - Complex.I‖ / min 1 z.im) * f.seminorm := by
        linarith [f.norm_sub_I_le hz]
    _ ≤ ‖f‖ + (‖z - Complex.I‖ / min 1 z.im) * ‖f‖ :=
        add_le_add f.norm_apply_I_le (mul_le_mul_of_nonneg_left f.seminorm_le_norm hfac)
    _ = (1 + ‖z - Complex.I‖ / min 1 z.im) * ‖f‖ := by ring

/-- Uniform pointwise bound on any compact subset `K ⊆ UpperHalfPlane.upperHalfPlaneSet`, with a
constant independent of `f : HalfPlaneBlochSpace`. -/
theorem norm_apply_le_of_mem_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HalfPlaneBlochSpace) {z : ℂ}, z ∈ K → ‖f z‖ ≤ C * ‖f‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ hz ↦ False.elim hz⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
    obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hKne
      ((continuous_id'.sub continuous_const).norm.continuousOn)
    have hδ_pos : 0 < min 1 z₀.im := lt_min zero_lt_one (hK_sub hz₀)
    refine ⟨1 + ‖z₁ - Complex.I‖ / min 1 z₀.im,
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) hδ_pos.le), fun f z hz ↦ ?_⟩
    have hmin_le : min 1 z₀.im ≤ min 1 z.im := le_min (min_le_left _ _)
      ((min_le_right _ _).trans (hmin hz))
    have hratio : ‖z - Complex.I‖ / min 1 z.im ≤ ‖z₁ - Complex.I‖ / min 1 z₀.im :=
      div_le_div₀ (norm_nonneg _) (hmax hz) hδ_pos hmin_le
    exact (f.norm_apply_le (hK_sub hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))

/-- `Complex.HalfPlaneBlochSpace` is a complete metric space (hence a complex Banach space). -/
noncomputable instance instCompleteSpace : CompleteSpace HalfPlaneBlochSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ u n z) := fun z ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε; by_cases hz : 0 < z.im
    · set C : ℝ := 1 + ‖z - Complex.I‖ / min 1 z.im
      have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (norm_nonneg _) (lt_min zero_lt_one hz).le)
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / C) (div_pos hε hC)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← sub_apply]
      exact ((u m - u n).norm_apply_le hz).trans_lt <|
        (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hC).trans_eq
          (mul_div_cancel₀ ε hC.ne')
    · exact ⟨0, fun m _ n _ ↦ by
        simp [(u m).apply_eq_zero_of_notMem hz, (u n).apply_eq_zero_of_notMem hz, hε]⟩
  choose g hg using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hg_zero : ∀ z, z ∉ UpperHalfPlane.upperHalfPlaneSet → g z = 0 := fun z hz ↦ by
    have hlim := hg z
    rw [show (fun n ↦ u n z) = fun _ ↦ (0 : ℂ) from
      funext fun n ↦ (u n).apply_eq_zero_of_notMem hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop
      UpperHalfPlane.upperHalfPlaneSet := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact UpperHalfPlane.isOpen_upperHalfPlaneSet]
    intro K hK_sub hK_comp
    obtain ⟨C, hC_pos, hC⟩ := norm_apply_le_of_mem_compact hK_comp hK_sub
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / (2 * C)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hle : ∀ m ≥ N, dist (u m z) (u n z) ≤ C * (ε / (2 * C)) := fun m hm ↦ by
      rw [dist_eq_norm, ← sub_apply]
      exact (hC (u m - u n) hz).trans
        (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN m hm n hn).le) hC_pos.le)
    exact ((le_of_tendsto ((hg z).dist tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨N, hle⟩)).trans_eq (by field_simp [hC_pos.ne'])).trans_lt
      (half_lt_self hε)
  have hu_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u n) UpperHalfPlane.upperHalfPlaneSet :=
    Eventually.of_forall fun n ↦ (u n).differentiableOn
  have hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet :=
    hloc.differentiableOn hu_diff UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hderiv_loc := hloc.deriv hu_diff UpperHalfPlane.isOpen_upperHalfPlaneSet
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ z : ℂ, 0 < z.im →
      ‖g Complex.I - u m Complex.I‖ + z.im * ‖deriv g z - deriv (u m) z‖ ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) ε hε
    refine ⟨N, fun m hm z hz ↦ ?_⟩
    refine le_of_tendsto ((((hg Complex.I).sub tendsto_const_nhds).norm).add
      (tendsto_const_nhds.mul (((hderiv_loc.tendsto_at hz).sub tendsto_const_nhds).norm)))
      (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hI_le := (u n - u m).norm_apply_I_le
    have hderiv_le := (u n - u m).im_mul_norm_deriv_le_seminorm hz
    rw [show ⇑(u n - u m) = fun w ↦ u n w - u m w from funext fun _ ↦ sub_apply _ _ _,
      deriv_fun_sub ((u n).differentiableAt hz) ((u m).differentiableAt hz)] at hderiv_le
    dsimp only [Function.comp_apply] at hderiv_le ⊢; rw [sub_apply] at hI_le
    have hsum : ‖u n Complex.I - u m Complex.I‖ + z.im * ‖deriv (u n) z - deriv (u m) z‖ ≤
        ‖u n - u m‖ := by
      rw [norm_def]; simpa [sub_apply] using add_le_add_left hderiv_le ‖(u n - u m) Complex.I‖
    exact hsum.trans (by simpa [dist_eq_norm] using (hN n hn m hm).le)
  obtain ⟨N₀, hN₀⟩ := htail 1 zero_lt_one
  have hg_bloch : IsBlochUHP g := by
    refine isBlochUHP_iff.mpr ⟨hg_diff, 1 + (u N₀).seminorm, fun z hz ↦ ?_⟩
    have htri : ‖deriv g z‖ ≤ ‖deriv g z - deriv (u N₀) z‖ + ‖deriv (u N₀) z‖ := by
      simpa using norm_add_le (deriv g z - deriv (u N₀) z) (deriv (u N₀) z)
    nlinarith [mul_le_mul_of_nonneg_left htri hz.le, norm_nonneg (g Complex.I - u N₀ Complex.I),
      hN₀ N₀ le_rfl z hz, (u N₀).im_mul_norm_deriv_le_seminorm hz]
  let f : HalfPlaneBlochSpace := ⟨g, hg_diff, hg_zero, hg_bloch⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun m hm ↦ ?_⟩
  have hsem : (f - u m).seminorm ≤ ε / 2 - ‖g Complex.I - u m Complex.I‖ := by
    rw [seminorm_le_iff]; intro z hz
    rw [show ⇑(f - u m) = fun w ↦ g w - u m w from funext fun _ ↦ sub_apply _ _ _,
      deriv_fun_sub (hg_diff.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz))
        ((u m).differentiableAt hz)]
    linarith [hN m hm z hz]
  rw [dist_comm, dist_eq_norm, norm_def, sub_apply]
  have hbound : ‖f Complex.I - u m Complex.I‖ + (f - u m).seminorm ≤ ε / 2 := by
    change ‖g Complex.I - u m Complex.I‖ + (f - u m).seminorm ≤ ε / 2; linarith
  exact hbound.trans_lt (half_lt_self hε)

/-- Constant function $z \mapsto c$ on $\Pi_+$, normalized to `0` outside $\Pi_+$. -/
noncomputable def const (c : ℂ) : HalfPlaneBlochSpace :=
  mkOfDifferentiableOn (fun _ ↦ c) (differentiableOn_const c) ⟨0, fun _ _ ↦ by simp⟩

lemma const_def (c : ℂ) (z : ℂ) :
    const c z = by classical exact if z ∈ UpperHalfPlane.upperHalfPlaneSet then c else 0 := rfl

@[simp, grind =] lemma const_apply_of_mem (c : ℂ) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : const c z = c :=
  mkOfDifferentiableOn_of_mem _ _ _ hz

@[simp] lemma seminorm_const (c : ℂ) : (const c).seminorm = 0 := by
  refine le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ ?_) (seminorm_nonneg _)
  rw [const, deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]; simp

@[simp] lemma norm_const (c : ℂ) : ‖const c‖ = ‖c‖ := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  rw [norm_def, const_apply_of_mem c hI, seminorm_const, add_zero]

/-- Nontriviality instance for `Complex.HalfPlaneBlochSpace`. -/
instance instNontrivial : Nontrivial HalfPlaneBlochSpace where
  exists_pair_ne := ⟨const 1, 0, fun h ↦ by
    have hI_mem : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
    have hI := DFunLike.congr_fun h Complex.I; simp [const_apply_of_mem 1 hI_mem] at hI⟩

/-- Continuous point evaluation functional $f \mapsto f(z)$ on `HalfPlaneBlochSpace`. -/
noncomputable def evalCLM {z : ℂ} (hz : 0 < z.im) : HalfPlaneBlochSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun f g ↦ add_apply f g z,
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + ‖z - Complex.I‖ / min 1 z.im) (fun f ↦ f.norm_apply_le hz)

lemma evalCLM_def {z : ℂ} (hz : 0 < z.im) (f : HalfPlaneBlochSpace) : evalCLM hz f = f z := rfl

@[simp, grind =] lemma evalCLM_apply {z : ℂ} (hz : 0 < z.im) (f : HalfPlaneBlochSpace) :
    evalCLM hz f = f z := rfl

/-- Continuous derivative evaluation functional $f \mapsto f'(z)$ on `HalfPlaneBlochSpace`. -/
noncomputable def derivEvalCLM {z : ℂ} (hz : 0 < z.im) : HalfPlaneBlochSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : HalfPlaneBlochSpace ↦ deriv f z,
      map_add' := fun f g ↦ deriv_fun_add (f.differentiableAt hz) (g.differentiableAt hz),
      map_smul' := fun c f ↦ deriv_const_mul c (f.differentiableAt hz) }
    z.im⁻¹ fun f ↦ by rw [inv_mul_eq_div, le_div_iff₀' hz]; exact f.im_mul_norm_deriv_le hz

lemma derivEvalCLM_def {z : ℂ} (hz : 0 < z.im) (f : HalfPlaneBlochSpace) :
    derivEvalCLM hz f = deriv f z := rfl

@[simp, grind =] lemma derivEvalCLM_apply {z : ℂ} (hz : 0 < z.im) (f : HalfPlaneBlochSpace) :
    derivEvalCLM hz f = deriv f z := rfl
end HalfPlaneBlochSpace

/-! ### Continuous Embedding $H^\infty(\Pi_+) \hookrightarrow B_\infty(\Pi_+)$ and Witnesses -/
section BoundedHolomorphic

/-- Cauchy derivative estimate on `Metric.ball z (z.im / 2)`: if `g` is holomorphic on
`UpperHalfPlane.upperHalfPlaneSet` and bounded by `M` there, then `z.im * ‖deriv g z‖ ≤ 2 * M`. -/
theorem im_mul_norm_deriv_le_of_isBoundedHolomorphicOn {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bdd : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) {z : ℂ} (hz : 0 < z.im) :
    z.im * ‖deriv g z‖ ≤ 2 * M := by
  set r : ℝ := z.im / 2 with hr_def; have hr : 0 < r := half_pos hz
  have hsub : closedBall z r ⊆ UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    have him := abs_le.mp ((by simp : |w.im - z.im| = |(w - z).im|).trans_le
      ((abs_im_le_norm (w - z)).trans hw))
    change 0 < w.im; linarith [him.1, hr_def]
  have hdiff : DiffContOnCl ℂ g (ball z r) :=
    ⟨hg_diff.mono (ball_subset_closedBall.trans hsub),
      (hg_diff.mono hsub).continuousOn.mono closure_ball_subset_closedBall⟩
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff
    fun w hw ↦ hg_bdd w (hsub (sphere_subset_closedBall hw))
  calc z.im * ‖deriv g z‖ ≤ z.im * (M / r) := mul_le_mul_of_nonneg_left hcauchy hz.le
    _ = 2 * M := by rw [hr_def]; field_simp [hz.ne']

/-- Extended Bloch seminorm bound `halfPlaneBlochESeminorm g ≤ ENNReal.ofReal (2 * M)` for bounded
holomorphic functions on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem halfPlaneBlochESeminorm_le_of_bounded {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bdd : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) :
    halfPlaneBlochESeminorm g ≤ ENNReal.ofReal (2 * M) := by
  rw [halfPlaneBlochESeminorm_le_iff]; intro z hz; rw [enorm_im_mul_deriv_eq hz]
  exact ENNReal.ofReal_le_ofReal (im_mul_norm_deriv_le_of_isBoundedHolomorphicOn hg_diff hg_bdd hz)

/-- Every bounded holomorphic function on `UpperHalfPlane.upperHalfPlaneSet` satisfies
`Complex.IsBlochUHP`. -/
theorem IsBoundedHolomorphicOn.isBlochUHP {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) : IsBlochUHP g := by
  rcases hg.exists_norm_le with ⟨M, _, hM⟩
  exact isBlochUHP_iff.mpr ⟨hg.differentiableOn, 2 * M,
    fun z hz ↦ im_mul_norm_deriv_le_of_isBoundedHolomorphicOn hg.differentiableOn hM hz⟩

namespace HalfPlaneBlochSpace

/-- Embed a bounded holomorphic function `g ∈ H^\infty(Π_+)` into `HalfPlaneBlochSpace`. -/
noncomputable def ofBoundedHolomorphic (g : ℂ → ℂ)
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) : HalfPlaneBlochSpace :=
  mkOfIsBlochUHP g hg.isBlochUHP

lemma ofBoundedHolomorphic_def (g : ℂ → ℂ)
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) (z : ℂ) :
    ofBoundedHolomorphic g hg z =
      by classical exact if z ∈ UpperHalfPlane.upperHalfPlaneSet then g z else 0 := rfl

@[simp, grind =] lemma ofBoundedHolomorphic_apply_of_mem (g : ℂ → ℂ)
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : ofBoundedHolomorphic g hg z = g z :=
  mkOfIsBlochUHP_of_mem g hg.isBlochUHP hz

@[simp] lemma deriv_ofBoundedHolomorphic_of_mem (g : ℂ → ℂ)
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    deriv (ofBoundedHolomorphic g hg) z = deriv g z :=
  deriv_mkOfIsBlochUHP_of_mem g hg.isBlochUHP hz

/-- Bloch seminorm bound `(ofBoundedHolomorphic g hg).seminorm ≤ 2 * M` when `‖g z‖ ≤ M` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem seminorm_ofBoundedHolomorphic_le {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) {M : ℝ}
    (hM : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) : (ofBoundedHolomorphic g hg).seminorm ≤ 2 * M := by
  rw [seminorm_le_iff]; intro z hz; rw [deriv_ofBoundedHolomorphic_of_mem g hg hz]
  exact im_mul_norm_deriv_le_of_isBoundedHolomorphicOn hg.differentiableOn hM hz

/-- Bloch norm bound `‖ofBoundedHolomorphic g hg‖ ≤ ‖g Complex.I‖ + 2 * supNorm g` in terms of
`BoundedHolomorphicAlg.supNorm`. -/
theorem norm_ofBoundedHolomorphic_le_add_supNorm {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    ‖ofBoundedHolomorphic g hg‖ ≤
      ‖g Complex.I‖ + 2 * BoundedHolomorphicAlg.supNorm UpperHalfPlane.upperHalfPlaneSet g := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  have hsem := seminorm_ofBoundedHolomorphic_le hg fun z hz ↦
    BoundedHolomorphicAlg.norm_apply_le_supNorm hg hz
  rw [norm_def, ofBoundedHolomorphic_apply_of_mem g hg hI]; linarith

/-- Sharp inclusion bound `‖ofBoundedHolomorphic g hg‖ ≤ 3 * M` whenever `‖g z‖ ≤ M` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem norm_ofBoundedHolomorphic_le {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) {M : ℝ}
    (hM : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M) : ‖ofBoundedHolomorphic g hg‖ ≤ 3 * M := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  have hsem := seminorm_ofBoundedHolomorphic_le hg hM
  have hgI : ‖g Complex.I‖ ≤ M := hM Complex.I (by simp)
  rw [norm_def, ofBoundedHolomorphic_apply_of_mem g hg hI]; linarith

/-- Inclusion norm bound `‖ofBoundedHolomorphic g hg‖ ≤ 3 * supNorm g` in terms of
`BoundedHolomorphicAlg.supNorm`. -/
theorem norm_ofBoundedHolomorphic_le_three_mul_supNorm {g : ℂ → ℂ}
    (hg : IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet g) :
    ‖ofBoundedHolomorphic g hg‖ ≤
      3 * BoundedHolomorphicAlg.supNorm UpperHalfPlane.upperHalfPlaneSet g :=
  norm_ofBoundedHolomorphic_le hg fun _ hz ↦ BoundedHolomorphicAlg.norm_apply_le_supNorm hg hz

/-- Complex linear embedding `BoundedHolomorphicAlg UpperHalfPlane.upperHalfPlaneSet →ₗ[ℂ]
HalfPlaneBlochSpace`. -/
noncomputable def ofBoundedHolomorphicLM :
    BoundedHolomorphicAlg UpperHalfPlane.upperHalfPlaneSet →ₗ[ℂ] HalfPlaneBlochSpace where
  toFun g := ofBoundedHolomorphic g.val (BoundedHolomorphicAlg.mem_iff.mp g.property)
  map_add' f g := ext_on_uhp fun z hz ↦ by
    rw [add_apply, ofBoundedHolomorphic_apply_of_mem _ _ hz,
      ofBoundedHolomorphic_apply_of_mem _ _ hz, ofBoundedHolomorphic_apply_of_mem _ _ hz]; rfl
  map_smul' c f := ext_on_uhp fun z hz ↦ by
    dsimp; rw [ofBoundedHolomorphic_apply_of_mem _ _ hz,
      ofBoundedHolomorphic_apply_of_mem _ _ hz]; rfl

@[simp, grind =] lemma ofBoundedHolomorphicLM_apply
    (g : BoundedHolomorphicAlg UpperHalfPlane.upperHalfPlaneSet) :
    ofBoundedHolomorphicLM g =
      ofBoundedHolomorphic g.val (BoundedHolomorphicAlg.mem_iff.mp g.property) := rfl

end HalfPlaneBlochSpace

/-- Every constant function on $\mathbb{C}$ satisfies `Complex.IsBlochUHP`. -/
theorem isBlochUHP_const (c : ℂ) : IsBlochUHP (fun _ : ℂ ↦ c) :=
  (isBoundedHolomorphicOn_const UpperHalfPlane.upperHalfPlaneSet c).isBlochUHP

/-- The bounded oscillatory exponential $z \mapsto \exp(i z)$ belongs to
$H^\infty(\Pi_+)$ with uniform modulus bound $1$. -/
theorem isBoundedHolomorphicOn_exp_I_mul :
    IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet (fun z : ℂ ↦ exp (I * z)) := by
  refine isBoundedHolomorphicOn_iff.mpr ⟨?_, 1, zero_le_one, fun z hz ↦ ?_⟩
  · exact (differentiable_exp.comp (differentiable_id.const_mul I)).differentiableOn
  · have hz_im : 0 < z.im := hz
    rw [Complex.norm_exp, show (I * z).re = -z.im by simp]
    exact Real.exp_le_one_iff.mpr (by linarith)

/-- Membership of $z \mapsto \exp(i z)$ in `BoundedHolomorphicAlg UpperHalfPlane.upperHalfPlaneSet`.
-/
theorem mem_boundedHolomorphicAlg_exp_I_mul :
    (fun z : ℂ ↦ exp (I * z)) ∈ BoundedHolomorphicAlg UpperHalfPlane.upperHalfPlaneSet :=
  BoundedHolomorphicAlg.mem_iff.mpr isBoundedHolomorphicOn_exp_I_mul

/-- The exponential $z \mapsto \exp(i z)$ belongs to `Complex.IsBlochUHP`. -/
theorem isBlochUHP_exp_I_mul : IsBlochUHP (fun z : ℂ ↦ exp (I * z)) :=
  isBoundedHolomorphicOn_exp_I_mul.isBlochUHP

namespace HalfPlaneBlochSpace

/-- Concrete non-constant element $z \mapsto \exp(i z)$ of `Complex.HalfPlaneBlochSpace`. -/
noncomputable def expIMul : HalfPlaneBlochSpace :=
  ofBoundedHolomorphic (fun z : ℂ ↦ exp (I * z)) isBoundedHolomorphicOn_exp_I_mul

lemma expIMul_def (z : ℂ) : expIMul z =
    by classical exact if z ∈ UpperHalfPlane.upperHalfPlaneSet then exp (I * z) else 0 := rfl

@[simp, grind =] lemma expIMul_apply_of_mem {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : expIMul z = exp (I * z) :=
  ofBoundedHolomorphic_apply_of_mem _ _ hz

@[simp] lemma seminorm_expIMul : expIMul.seminorm = Real.exp (-1) := by
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ exp (I * w)) z = I * exp (I * z) := fun z ↦ by
    have hd := (hasDerivAt_exp (I * z)).comp z ((hasDerivAt_id z).const_mul I)
    simp [mul_comm]
  refine le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ ?_) ?_
  · rw [expIMul, deriv_ofBoundedHolomorphic_of_mem _ _ hz, hderiv, norm_mul, norm_I, one_mul,
      Complex.norm_exp, show (I * z).re = -z.im by simp]
    have hexp_le : z.im ≤ Real.exp (z.im - 1) := by linarith [Real.add_one_le_exp (z.im - 1)]
    calc z.im * Real.exp (-z.im) ≤ Real.exp (z.im - 1) * Real.exp (-z.im) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  · have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
    have hle := expIMul.im_mul_norm_deriv_le_seminorm (z := Complex.I) (by simp)
    change 1 * ‖deriv (ofBoundedHolomorphic (fun z ↦ exp (I * z))
      isBoundedHolomorphicOn_exp_I_mul) Complex.I‖ ≤ expIMul.seminorm at hle
    rw [deriv_ofBoundedHolomorphic_of_mem _ _ hI, hderiv] at hle
    simpa [Complex.norm_exp] using hle

@[simp] lemma norm_expIMul : ‖expIMul‖ = 2 * Real.exp (-1) := by
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
  rw [norm_def, expIMul_apply_of_mem hI, seminorm_expIMul, Complex.norm_exp]; simp [two_mul]

end HalfPlaneBlochSpace
end BoundedHolomorphic

/-! ### Boundary-Vanishing Schwarz Reflection Rigidity -/
section BoundaryRigidity

/-- **Boundary-vanishing Schwarz reflection rigidity**: if `g` is holomorphic on
`UpperHalfPlane.upperHalfPlaneSet` and tends to `0` along `𝓝[UpperHalfPlane.upperHalfPlaneSet] x`
for every `x : ℝ`, then `g` vanishes identically on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem eqOn_zero_of_tendsto_nhdsWithin_uhp_real {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_lim : ∀ x : ℝ, Tendsto g (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (𝓝 0)) :
    Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet := by
  let g₀ : ℂ → ℂ := fun z ↦ if 0 < z.im then g z else 0
  have hg₀_holo : DifferentiableOn ℂ g₀ {z : ℂ | 0 < z.im} :=
    hg_diff.congr fun z hz ↦ by have hz' : 0 < z.im := hz; simp [g₀, hz']
  have hg₀_bdy : ∀ z : ℂ, z.im = 0 → (g₀ z).im = 0 := fun z hz ↦ by simp [g₀, hz]
  have hg₀_cont : ContinuousOn g₀ {z : ℂ | 0 ≤ z.im} := by
    intro z hz; change 0 ≤ z.im at hz
    rcases lt_or_eq_of_le hz with hz_pos | hz_zero
    · have hev : g₀ =ᶠ[𝓝 z] g :=
        Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz_pos)
          fun w hw ↦ by have hw' : 0 < w.im := hw; simp [g₀, hw']
      have hc : ContinuousAt g z := (hg_diff.continuousOn.continuousWithinAt hz_pos).continuousAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz_pos)
      exact (hc.congr_of_eventuallyEq hev).continuousWithinAt
    · have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hz_zero)
      have hg₀_z : g₀ z = 0 := by simp [g₀, ← hz_zero]
      rw [ContinuousWithinAt, hg₀_z, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg_lim z.re) ε hε
      refine ⟨δ, hδ_pos, fun w _ hw_dist ↦ ?_⟩
      by_cases hw_pos : 0 < w.im
      · simp only [g₀, hw_pos, ↓reduceIte]; rw [hz_real] at hδ; exact hδ hw_pos hw_dist
      · simp [g₀, hw_pos, hε]
  let G : ℂ → ℂ := schwarzReflectionShift 0 0 g₀
  have hG_diff := differentiable_schwarzReflectionShift_of_im_eq hg₀_cont hg₀_holo hg₀_bdy
  have hG_ana : AnalyticOnNhd ℂ G univ := hG_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hG_real : ∀ x : ℝ, G (x : ℂ) = 0 := fun x ↦ by
    dsimp [G]; rw [schwarzReflectionShift_of_im_eq (by simp : ((x : ℂ)).im = 0)]; simp [g₀]
  have hG_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    refine ⟨((δ / 2 : ℝ) : ℂ), hδ_sub ⟨?_, by simpa using (half_pos hδ_pos).ne'⟩, hG_real (δ / 2)⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_pos).le]
    exact half_lt_self hδ_pos
  have hG_zero := hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ 0) hG_freq
  intro z hz; have hz_pos : 0 < z.im := hz
  have hGz : G z = g z := by
    dsimp [G]; rw [schwarzReflectionShift_of_le_im hz_pos.le]; simp [g₀, hz_pos]
  rw [← hGz]; exact hG_zero (mem_univ z)

/-- **Strip square-root boundary-vanishing rigidity**: if `g` is holomorphic on
`UpperHalfPlane.upperHalfPlaneSet` and satisfies `‖g z‖ ≤ M * Real.sqrt z.im` for all
`z ∈ UpperHalfPlane.upperHalfPlaneSet` with `z.im < r₀` (`0 < r₀`), then `g` vanishes identically
on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem eqOn_zero_of_norm_le_mul_sqrt_im_of_im_lt {g : ℂ → ℂ} {M r₀ : ℝ}
    (hr₀ : 0 < r₀) (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bdd : ∀ z : ℂ, 0 < z.im → z.im < r₀ → ‖g z‖ ≤ M * Real.sqrt z.im) :
    Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet := by
  refine eqOn_zero_of_tendsto_nhdsWithin_uhp_real hg_diff fun x ↦ ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have him_tend : Tendsto (fun z : ℂ ↦ z.im)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (𝓝 0) := by
    simpa using (Complex.continuous_im.continuousAt (x := (x : ℂ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hmaj_tend : Tendsto (fun z : ℂ ↦ max M 0 * Real.sqrt z.im)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x : ℂ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp him_tend)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_tend
  filter_upwards [self_mem_nhdsWithin, him_tend (Iio_mem_nhds hr₀)] with z hz_uhp hz_lt
  exact (hg_bdd z hz_uhp hz_lt).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
    (Real.sqrt_nonneg _))

/-- **Global square-root boundary-vanishing rigidity**: if `g` is holomorphic on
`UpperHalfPlane.upperHalfPlaneSet` and satisfies `‖g z‖ ≤ M * Real.sqrt z.im` on all of
`UpperHalfPlane.upperHalfPlaneSet`, then `g` vanishes identically on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem eqOn_zero_of_norm_le_mul_sqrt_im {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hg_bdd : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ M * Real.sqrt z.im) :
    Set.EqOn g 0 UpperHalfPlane.upperHalfPlaneSet :=
  eqOn_zero_of_norm_le_mul_sqrt_im_of_im_lt zero_lt_one hg_diff fun z hz _ ↦ hg_bdd z hz

end BoundaryRigidity
end Complex
