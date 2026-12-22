module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Periodic $H(\mathrm{div})$ Hilbert Space on the Anisotropic Rectangular Torus

This module develops the Hilbert space $H(\mathrm{div}; \mathbb{T}^d_L)$ of square-integrable
vector fields with square-integrable weak divergence on the anisotropic rectangular $d$-torus
$\mathbb{T}^d_L = \prod_{i=0}^{d-1} (\mathbb{R} / L_i \mathbb{Z})$ with periods $L_i > 0$,
proved under standard Lean axioms.

## Main declarations

* `PeriodicHDiv.RectTorus`, `PeriodicHDiv.volume_rectTorus_univ`, `PeriodicHDiv.toRectTorus`,
  `PeriodicHDiv.isQuotientMap_toRectTorus`: the anisotropic rectangular $d$-torus of volume
  $\prod_i L_i$ and its quotient covering map from $\mathbb{R}^d$.
* `PeriodicHDiv.IsSmoothPeriodic`, `PeriodicHDiv.periodicGrad`, `PeriodicHDiv.periodicDiv`:
  smooth periodic fields on $\mathbb{T}^d_L$ and classical periodic gradient and divergence.
* `PeriodicHDiv.JetLp`, `PeriodicHDiv.greenFunctional`, `PeriodicHDiv.closedSubmodule`,
  `PeriodicHDiv.Space`: ambient $L^2$ jet space and complete Hilbert subspace
  $H(\mathrm{div}; \mathbb{T}^d_L)$.
* `PeriodicHDiv.valueL`, `PeriodicHDiv.value`, `PeriodicHDiv.divL`, `PeriodicHDiv.div`,
  `PeriodicHDiv.mk`, `PeriodicHDiv.integral_inner_periodicGrad_add_div_mul_eq_zero`: projections,
  constructor, graph-norm formulas, and weak periodic Green identities.
* `PeriodicHDiv.smoothPeriodicSubalgebra`, `PeriodicHDiv.ext_value`: Stone-Weierstrass density of
  smooth periodic functions and uniqueness of the weak divergence.
* `PeriodicHDiv.integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero`,
  `PeriodicHDiv.ofContDiffPeriodic`, `PeriodicHDiv.ofSmoothPeriodic`: classical periodic
  integration by parts and embedding of $C^1$-periodic and smooth periodic vector fields.
* `PeriodicHDiv.fundamentalSinMode`, `PeriodicHDiv.fundamentalModeHDiv`,
  `PeriodicHDiv.instNontrivial`: explicit non-solenoidal mode for $d \ge 1$.

## Source correspondence

* R. Temam, *Navier-Stokes Equations: Theory and Numerical Analysis*, North-Holland, 1979,
  Chapter I, Section 1.
* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*,
  Springer-Verlag, 1986, Chapter I, Section 2.

## References

* Linwan Feng, David Shirokoff, Wooyoung Choi, *Preconditioning and Linearly Implicit Time
  Integration for the Serre-Green-Naghdi Equations*, arXiv:2506.16045 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Real InnerProductSpace

namespace PeriodicHDiv

/-! ### Anisotropic rectangular torus and covering projection -/

/-- The anisotropic rectangular $d$-torus $\prod_{i=0}^{d-1} (\mathbb{R} / L_i \mathbb{Z})$
modeled as the finite product of circle groups `AddCircle (L i)`. -/
abbrev RectTorus (d : ℕ) (L : Fin d → ℝ) := (i : Fin d) → AddCircle (L i)

private lemma volume_addCircle_univ {T : ℝ} [hT : Fact (0 < T)] :
    (volume : Measure (AddCircle T)) Set.univ = ENNReal.ofReal T := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, measure_univ, smul_eq_mul, mul_one]

private local instance instIsFiniteMeasureAddCircle {T : ℝ} [hT : Fact (0 < T)] :
    IsFiniteMeasure (volume : Measure (AddCircle T)) :=
  ⟨by rw [volume_addCircle_univ]; exact ENNReal.ofReal_lt_top⟩

private local instance instNeZeroVolumeAddCircle {T : ℝ} [hT : Fact (0 < T)] :
    NeZero (volume : Measure (AddCircle T)) := by
  refine ⟨fun h ↦ ?_⟩
  have huniv : (volume : Measure (AddCircle T)) Set.univ = 0 := by simp [h]
  rw [volume_addCircle_univ] at huniv
  exact (ENNReal.ofReal_pos.mpr hT.out).ne' huniv

/-- The product volume measure of the rectangular torus $\mathbb{T}^d_L$ has total mass
$\prod_{i=0}^{d-1} L_i$. -/
theorem volume_rectTorus_univ (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    (volume : Measure (RectTorus d L)) Set.univ = ∏ i : Fin d, ENNReal.ofReal (L i) := by
  change (Measure.pi fun i : Fin d ↦ (volume : Measure (AddCircle (L i)))) Set.univ = _
  rw [← Set.pi_univ Set.univ, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ volume_addCircle_univ

/-- The canonical covering projection $\mathbb{R}^d \to \mathbb{T}^d_L$ sending each Euclidean
coordinate $x_i$ to its residue class in `AddCircle (L i)`. -/
def toRectTorus {d : ℕ} (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : RectTorus d L :=
  fun i ↦ (x.ofLp i : AddCircle (L i))

/-- Unapplied formula for `PeriodicHDiv.toRectTorus`. -/
theorem toRectTorus_def {d : ℕ} (L : Fin d → ℝ) :
    toRectTorus L = fun x i ↦ (x.ofLp i : AddCircle (L i)) := by rfl

@[simp] theorem toRectTorus_apply {d : ℕ} (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : toRectTorus L x i = (x.ofLp i : AddCircle (L i)) := by rfl

@[simp] theorem toRectTorus_zero {d : ℕ} (L : Fin d → ℝ) : toRectTorus L 0 = 0 := by ext i; simp

@[simp] theorem toRectTorus_add {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    toRectTorus L (x + y) = toRectTorus L x + toRectTorus L y := by
  ext i; simp [QuotientAddGroup.mk_add]

@[simp] theorem toRectTorus_neg {d : ℕ} (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    toRectTorus L (-x) = -toRectTorus L x := by ext i; simp

@[simp] theorem toRectTorus_sub {d : ℕ} (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    toRectTorus L (x - y) = toRectTorus L x - toRectTorus L y := by ext i; simp [sub_eq_add_neg]

/-- Shifting the $i$-th Euclidean coordinate by period $L_i$ leaves `toRectTorus L` invariant. -/
theorem toRectTorus_add_period {d : ℕ} (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : toRectTorus L (x + L i • EuclideanSpace.single i 1) = toRectTorus L x := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- The covering projection `toRectTorus L` is continuous. -/
theorem continuous_toRectTorus {d : ℕ} (L : Fin d → ℝ) : Continuous (toRectTorus L) :=
  continuous_pi fun i ↦
    continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- The covering projection `toRectTorus L` is surjective. -/
theorem surjective_toRectTorus {d : ℕ} (L : Fin d → ℝ) :
    Function.Surjective (toRectTorus L) := fun z ↦
  ⟨WithLp.toLp 2 fun i ↦ Quotient.out (z i), funext fun i ↦ Quotient.out_eq (z i)⟩

/-- The covering projection `toRectTorus L` is an open map. -/
theorem isOpenMap_toRectTorus {d : ℕ} (L : Fin d → ℝ) : IsOpenMap (toRectTorus L) := by
  rw [show toRectTorus L = (Pi.map fun i : Fin d ↦ ((↑) : ℝ → AddCircle (L i))) ∘
      (EuclideanSpace.equiv (Fin d) ℝ) from by ext x i; rfl]
  exact (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenMap

/-- The covering projection `toRectTorus L` is a topological quotient map. -/
theorem isQuotientMap_toRectTorus {d : ℕ} (L : Fin d → ℝ) :
    Topology.IsQuotientMap (toRectTorus L) :=
  (isOpenMap_toRectTorus L).isQuotientMap (continuous_toRectTorus L) (surjective_toRectTorus L)

/-! ### Smooth periodic functions and classical periodic differential operators -/

section SmoothPeriodic
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function $f : \mathbb{T}^d_L \to F$ is *smooth periodic* if $f \circ \mathrm{toRectTorus}_L$
is $C^\infty$-smooth. -/
def IsSmoothPeriodic (L : Fin d → ℝ) (f : RectTorus d L → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (f ∘ toRectTorus L)

/-- Definitional formula for `PeriodicHDiv.IsSmoothPeriodic`. -/
theorem isSmoothPeriodic_def (L : Fin d → ℝ) (f : RectTorus d L → F) :
    IsSmoothPeriodic L f = ContDiff ℝ (⊤ : ℕ∞) (f ∘ toRectTorus L) := by rfl

@[simp] theorem isSmoothPeriodic_iff {L : Fin d → ℝ} {f : RectTorus d L → F} :
    IsSmoothPeriodic L f ↔ ContDiff ℝ (⊤ : ℕ∞) (f ∘ toRectTorus L) := by rfl

/-- Any function on $\mathbb{T}^d_L$ with $C^n$ Euclidean pullback is continuous. -/
theorem continuous_of_contDiff_comp_toRectTorus {L : Fin d → ℝ} {n : WithTop ℕ∞}
    {f : RectTorus d L → F} (hf : ContDiff ℝ n (f ∘ toRectTorus L)) : Continuous f :=
  (isQuotientMap_toRectTorus L).continuous_iff.mpr hf.continuous

/-- Every smooth periodic function on $\mathbb{T}^d_L$ is continuous. -/
theorem IsSmoothPeriodic.continuous {L : Fin d → ℝ} {f : RectTorus d L → F}
    (hf : IsSmoothPeriodic L f) : Continuous f :=
  continuous_of_contDiff_comp_toRectTorus (isSmoothPeriodic_iff.mp hf)

private lemma memLp_of_continuous_rectTorus {E : Type*} [NormedAddCommGroup E]
    {L : Fin d → ℝ} [∀ i, Fact (0 < L i)] {f : RectTorus d L → E} (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p (volume : Measure (RectTorus d L)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ hC z (Set.mem_univ z))

/-- Smooth periodic functions belong to $L^p(\mathbb{T}^d_L)$ for every $p \in [0, \infty]$. -/
theorem IsSmoothPeriodic.memLp {L : Fin d → ℝ} [∀ i, Fact (0 < L i)] {f : RectTorus d L → F}
    (hf : IsSmoothPeriodic L f) (p : ℝ≥0∞) : MemLp f p (volume : Measure (RectTorus d L)) :=
  memLp_of_continuous_rectTorus hf.continuous p

/-- Constant functions on $\mathbb{T}^d_L$ are smooth periodic. -/
theorem isSmoothPeriodic_const (L : Fin d → ℝ) (c : F) :
    IsSmoothPeriodic L (fun _ ↦ c) := by rw [isSmoothPeriodic_iff]; exact contDiff_const

/-- Smooth periodic functions are closed under addition. -/
theorem IsSmoothPeriodic.add {L : Fin d → ℝ} {f g : RectTorus d L → F}
    (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) : IsSmoothPeriodic L (f + g) := by
  rw [isSmoothPeriodic_iff] at hf hg ⊢; exact ContDiff.add hf hg

/-- Smooth periodic functions are closed under negation. -/
theorem IsSmoothPeriodic.neg {L : Fin d → ℝ} {f : RectTorus d L → F}
    (hf : IsSmoothPeriodic L f) : IsSmoothPeriodic L (-f) := by
  rw [isSmoothPeriodic_iff] at hf ⊢; exact ContDiff.neg hf

/-- Smooth periodic functions are closed under subtraction. -/
theorem IsSmoothPeriodic.sub {L : Fin d → ℝ} {f g : RectTorus d L → F}
    (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) : IsSmoothPeriodic L (f - g) := by
  rw [isSmoothPeriodic_iff] at hf hg ⊢; exact ContDiff.sub hf hg

/-- Smooth periodic functions are closed under scalar multiplication. -/
theorem IsSmoothPeriodic.smul {L : Fin d → ℝ} {c : ℝ} {f : RectTorus d L → F}
    (hf : IsSmoothPeriodic L f) : IsSmoothPeriodic L (c • f) := by
  rw [isSmoothPeriodic_iff] at hf ⊢; exact ContDiff.const_smul c hf

private lemma fderiv_comp_toRectTorus_eq_of_eq (L : Fin d → ℝ) (f : RectTorus d L → F)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : toRectTorus L x = toRectTorus L y) :
    fderiv ℝ (f ∘ toRectTorus L) x = fderiv ℝ (f ∘ toRectTorus L) y := by
  have hshift : (fun z ↦ (f ∘ toRectTorus L) (z + (y - x))) = f ∘ toRectTorus L := by
    funext z; simp [Function.comp_apply, toRectTorus_add, toRectTorus_sub, hxy]
  have hfderiv := congr_arg (fun g ↦ fderiv ℝ g x) hshift
  rw [fderiv_comp_add_right (y - x), add_sub_cancel] at hfderiv; exact hfderiv.symm

end SmoothPeriodic

/-- Real-valued smooth periodic functions are closed under pointwise multiplication. -/
theorem IsSmoothPeriodic.mul {d : ℕ} {L : Fin d → ℝ} {f g : RectTorus d L → ℝ}
    (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) : IsSmoothPeriodic L (f * g) := by
  rw [isSmoothPeriodic_iff] at hf hg ⊢; exact ContDiff.mul hf hg

private lemma gradient_comp_toRectTorus_eq_of_eq {d : ℕ} (L : Fin d → ℝ)
    (φ : RectTorus d L → ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : toRectTorus L x = toRectTorus L y) :
    gradient (φ ∘ toRectTorus L) x = gradient (φ ∘ toRectTorus L) y := by
  simp only [gradient, fderiv_comp_toRectTorus_eq_of_eq L φ hxy]

/-- The classical gradient of a scalar function $\varphi : \mathbb{T}^d_L \to \mathbb{R}$,
descended from the Euclidean gradient of $\varphi \circ \mathrm{toRectTorus}_L$. -/
def periodicGrad {d : ℕ} (L : Fin d → ℝ) (φ : RectTorus d L → ℝ) (z : RectTorus d L) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (φ ∘ toRectTorus L) (Function.surjInv (surjective_toRectTorus L) z)

/-- Unapplied formula for `PeriodicHDiv.periodicGrad`. -/
theorem periodicGrad_def {d : ℕ} (L : Fin d → ℝ) (φ : RectTorus d L → ℝ) :
    periodicGrad L φ = fun z ↦
      gradient (φ ∘ toRectTorus L) (Function.surjInv (surjective_toRectTorus L) z) := by rfl

@[simp] theorem periodicGrad_toRectTorus {d : ℕ} (L : Fin d → ℝ) (φ : RectTorus d L → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodicGrad L φ (toRectTorus L x) = gradient (φ ∘ toRectTorus L) x :=
  gradient_comp_toRectTorus_eq_of_eq L φ
    (Function.surjInv_eq (surjective_toRectTorus L) (toRectTorus L x))

/-- The periodic gradient of a smooth periodic scalar function is smooth periodic. -/
theorem IsSmoothPeriodic.periodicGrad {d : ℕ} {L : Fin d → ℝ} {φ : RectTorus d L → ℝ}
    (hφ : IsSmoothPeriodic L φ) : IsSmoothPeriodic L (PeriodicHDiv.periodicGrad L φ) := by
  rw [isSmoothPeriodic_iff] at hφ ⊢
  rw [show PeriodicHDiv.periodicGrad L φ ∘ toRectTorus L = gradient (φ ∘ toRectTorus L) from
    funext (periodicGrad_toRectTorus L φ)]
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (φ ∘ toRectTorus L) x))
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl)

/-- The classical divergence of a vector field $u : \mathbb{T}^d_L \to \mathbb{R}^d$, descended
from the Euclidean coordinate divergence of $u \circ \mathrm{toRectTorus}_L$. -/
def periodicDiv {d : ℕ} (L : Fin d → ℝ) (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (z : RectTorus d L) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i)
      (Function.surjInv (surjective_toRectTorus L) z) (EuclideanSpace.single i 1)

/-- Unapplied formula for `PeriodicHDiv.periodicDiv`. -/
theorem periodicDiv_def {d : ℕ} (L : Fin d → ℝ)
    (u : RectTorus d L → EuclideanSpace ℝ (Fin d)) :
    periodicDiv L u = fun z ↦ ∑ i : Fin d,
      fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i)
        (Function.surjInv (surjective_toRectTorus L) z) (EuclideanSpace.single i 1) := by rfl

@[simp] theorem periodicDiv_toRectTorus {d : ℕ} (L : Fin d → ℝ)
    (u : RectTorus d L → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    periodicDiv L u (toRectTorus L x) = ∑ i : Fin d,
      fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i) x (EuclideanSpace.single i 1) :=
  Finset.sum_congr rfl fun i _ ↦ congr_arg (fun T ↦ T (EuclideanSpace.single i 1))
    (fderiv_comp_toRectTorus_eq_of_eq L (fun z ↦ (u z).ofLp i)
      (Function.surjInv_eq (surjective_toRectTorus L) (toRectTorus L x)))

/-- If the pullback of $u : \mathbb{T}^d_L \to \mathbb{R}^d$ is $C^1$-smooth, then its periodic
divergence is continuous on $\mathbb{T}^d_L$. -/
theorem continuous_periodicDiv_of_contDiff {d : ℕ} {L : Fin d → ℝ}
    {u : RectTorus d L → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 (u ∘ toRectTorus L)) :
    Continuous (periodicDiv L u) := by
  rw [(isQuotientMap_toRectTorus L).continuous_iff,
    show periodicDiv L u ∘ toRectTorus L = fun x ↦ ∑ i : Fin d,
      fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i) x (EuclideanSpace.single i 1) from
      funext (periodicDiv_toRectTorus L u)]
  have hcoord : ∀ i : Fin d, Continuous (fun x ↦
      fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i) x (EuclideanSpace.single i 1)) := fun i ↦
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      hu).continuous_fderiv one_ne_zero).clm_apply continuous_const
  fun_prop

/-- The periodic divergence of a smooth periodic vector field is smooth periodic. -/
theorem IsSmoothPeriodic.periodicDiv {d : ℕ} {L : Fin d → ℝ}
    {u : RectTorus d L → EuclideanSpace ℝ (Fin d)} (hu : IsSmoothPeriodic L u) :
    IsSmoothPeriodic L (PeriodicHDiv.periodicDiv L u) := by
  rw [isSmoothPeriodic_iff] at hu ⊢
  rw [show PeriodicHDiv.periodicDiv L u ∘ toRectTorus L = fun x ↦ ∑ i : Fin d,
      fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i) x (EuclideanSpace.single i 1) from
    funext (periodicDiv_toRectTorus L u)]
  refine ContDiff.sum fun i _ ↦ ?_
  have hui : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (u (toRectTorus L y)).ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hu
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hui.fderiv_right (m := (⊤ : ℕ∞)) le_rfl)

/-! ### Ambient $L^2$ jet space and closed Hilbert subspace $H(\mathrm{div}; \mathbb{T}^d_L)$ -/

/-- The ambient $\ell^2$-product Hilbert space
$L^2(\mathbb{T}^d_L; \mathbb{R}^d) \times_2 L^2(\mathbb{T}^d_L; \mathbb{R})$ of vector-field and
scalar-divergence pairs on the rectangular torus. -/
abbrev JetLp (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :=
  WithLp 2 (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)) ×
    Lp ℝ 2 (volume : Measure (RectTorus d L)))

private lemma integrable_green_terms {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    (v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (g : Lp ℝ 2 (volume : Measure (RectTorus d L)))
    {φ : RectTorus d L → ℝ} (hφ : IsSmoothPeriodic L φ) :
    ((fun z ↦ ⟪v z, ((hφ.periodicGrad.memLp 2).toLp (periodicGrad L φ)) z⟫_ℝ) =ᵐ[volume]
        fun z ↦ ⟪v z, periodicGrad L φ z⟫_ℝ) ∧
      ((fun z ↦ ⟪g z, ((hφ.memLp 2).toLp φ) z⟫_ℝ) =ᵐ[volume] fun z ↦ g z * φ z) ∧
      Integrable (fun z ↦ ⟪v z, periodicGrad L φ z⟫_ℝ) volume ∧
      Integrable (fun z ↦ g z * φ z) volume := by
  have h1_ae :
      (fun z ↦ ⟪v z, ((hφ.periodicGrad.memLp 2).toLp (periodicGrad L φ)) z⟫_ℝ) =ᵐ[volume]
      fun z ↦ ⟪v z, periodicGrad L φ z⟫_ℝ := by
    filter_upwards [(hφ.periodicGrad.memLp 2).coeFn_toLp] with z hz; rw [hz]
  have h2_ae :
      (fun z ↦ ⟪g z, ((hφ.memLp 2).toLp φ) z⟫_ℝ) =ᵐ[volume] fun z ↦ g z * φ z := by
    filter_upwards [(hφ.memLp 2).coeFn_toLp] with z hz; rw [hz]; simp [mul_comm]
  exact ⟨h1_ae, h2_ae,
    (L2.integrable_inner v ((hφ.periodicGrad.memLp 2).toLp (periodicGrad L φ))).congr h1_ae,
    (L2.integrable_inner g ((hφ.memLp 2).toLp φ)).congr h2_ae⟩

/-- The continuous linear Green functional on `JetLp d L` associated with a smooth periodic scalar
test function $\varphi$, sending $(u, g)$ to
$\int_{\mathbb{T}^d_L} (\langle u(z), \nabla_{\mathrm{per}}\varphi(z)\rangle + g(z)\varphi(z))\,dz$.
-/
def greenFunctional {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    (φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ}) : JetLp d L →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2
    ((φ.property.periodicGrad.memLp 2).toLp (periodicGrad L φ.val),
      (φ.property.memLp 2).toLp φ.val))

/-- Unapplied formula for `PeriodicHDiv.greenFunctional` as an ambient $L^2$ jet inner product. -/
theorem greenFunctional_def {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    (φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ}) :
    greenFunctional φ = innerSL ℝ (WithLp.toLp 2
      ((φ.property.periodicGrad.memLp 2).toLp (periodicGrad L φ.val),
        (φ.property.memLp 2).toLp φ.val)) := by rfl

@[simp] theorem greenFunctional_apply {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    (φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ}) (J : JetLp d L) :
    greenFunctional φ J = ∫ z : RectTorus d L,
      (⟪(WithLp.fst J) z, periodicGrad L φ.val z⟫_ℝ + (WithLp.snd J) z * φ.val z) := by
  rw [greenFunctional_def, innerSL_apply_apply, real_inner_comm, WithLp.prod_inner_apply]
  obtain ⟨h1_ae, h2_ae, hint1, hint2⟩ :=
    integrable_green_terms (WithLp.fst J) (WithLp.snd J) φ.property
  change ⟪WithLp.fst J, _⟫_ℝ + ⟪WithLp.snd J, _⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def, integral_congr_ae h1_ae, integral_congr_ae h2_ae,
    ← integral_add hint1 hint2]

/-- The closed weak-divergence graph submodule of `JetLp d L`, defined as the intersection of the
kernels of `greenFunctional φ` over all smooth periodic scalar test functions $\varphi$. -/
def closedSubmodule (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    ClosedSubmodule ℝ (JetLp d L) where
  toSubmodule := ⨅ φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ},
    LinearMap.ker (greenFunctional φ).toLinearMap
  isClosed' := by
    change IsClosed ((⨅ φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ},
      LinearMap.ker (greenFunctional φ).toLinearMap : Submodule ℝ (JetLp d L)) : Set (JetLp d L))
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun φ ↦ (greenFunctional φ).isClosed_ker

/-- The underlying submodule of `PeriodicHDiv.closedSubmodule` is the infimum of the kernels of all
smooth periodic Green functionals. -/
theorem closedSubmodule_def (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    (closedSubmodule d L).toSubmodule = ⨅ φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ},
      LinearMap.ker (greenFunctional φ).toLinearMap := by rfl

@[simp] theorem mem_closedSubmodule_iff {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    (J : JetLp d L) : J ∈ closedSubmodule d L ↔
      ∀ φ : {φ : RectTorus d L → ℝ // IsSmoothPeriodic L φ}, greenFunctional φ J = 0 := by
  change J ∈ (closedSubmodule d L).toSubmodule ↔ _; simp [closedSubmodule_def]

/-- The periodic Hilbert space $H(\mathrm{div}; \mathbb{T}^d_L)$ of square-integrable vector
fields on $\mathbb{T}^d_L$ with square-integrable weak divergence. -/
abbrev Space (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] := (closedSubmodule d L).toSubmodule

/-- `PeriodicHDiv.Space d L` is a complete real Hilbert space. -/
instance instCompleteSpace (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    CompleteSpace (Space d L) := (closedSubmodule d L).isClosed.completeSpace_coe

/-! ### Projections, constructor, graph norm, and Green's identity -/

section Projections

variable {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]

/-- Continuous linear projection from $H(\mathrm{div}; \mathbb{T}^d_L)$ onto the $L^2$
vector-field component. -/
def valueL : Space d L →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)) :=
  (WithLp.fstL 2 ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (Lp ℝ 2 (volume : Measure (RectTorus d L)))).comp (closedSubmodule d L).toSubmodule.subtypeL

/-- The underlying $L^2(\mathbb{T}^d_L; \mathbb{R}^d)$ vector field of an element of
$H(\mathrm{div}; \mathbb{T}^d_L)$. -/
def value (u : Space d L) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)) := valueL u

/-- Definitional formula for `PeriodicHDiv.valueL` as restriction of the first jet coordinate. -/
theorem valueL_def : valueL (d := d) (L := L) =
    (WithLp.fstL 2 ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
      (Lp ℝ 2 (volume : Measure (RectTorus d L)))).comp
        (closedSubmodule d L).toSubmodule.subtypeL := by rfl

/-- Evaluation formula for `PeriodicHDiv.value` via `valueL`. -/
theorem value_def (u : Space d L) : value u = valueL u := by rfl

@[simp] theorem valueL_apply (u : Space d L) : valueL u = value u := by rfl

/-- `PeriodicHDiv.value` is the first component of the underlying ambient $L^2$ jet. -/
theorem value_coe (u : Space d L) : value u = WithLp.fst (u : JetLp d L) := by rfl

@[simp] theorem value_zero : value (0 : Space d L) = 0 := map_zero valueL

@[simp] theorem value_add (u v : Space d L) : value (u + v) = value u + value v :=
  map_add valueL u v

@[simp] theorem value_neg (u : Space d L) : value (-u) = -value u := map_neg valueL u

@[simp] theorem value_sub (u v : Space d L) : value (u - v) = value u - value v :=
  map_sub valueL u v

@[simp] theorem value_smul (c : ℝ) (u : Space d L) : value (c • u) = c • value u :=
  map_smul valueL c u

/-- Continuous linear projection from $H(\mathrm{div}; \mathbb{T}^d_L)$ onto the $L^2$
weak-divergence component. -/
def divL : Space d L →L[ℝ] Lp ℝ 2 (volume : Measure (RectTorus d L)) :=
  (WithLp.sndL 2 ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (Lp ℝ 2 (volume : Measure (RectTorus d L)))).comp (closedSubmodule d L).toSubmodule.subtypeL

/-- The weak divergence in $L^2(\mathbb{T}^d_L; \mathbb{R})$ of an element of
$H(\mathrm{div}; \mathbb{T}^d_L)$. -/
def div (u : Space d L) : Lp ℝ 2 (volume : Measure (RectTorus d L)) := divL u

/-- Definitional formula for `PeriodicHDiv.divL` as restriction of the second jet coordinate. -/
theorem divL_def : divL (d := d) (L := L) =
    (WithLp.sndL 2 ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
      (Lp ℝ 2 (volume : Measure (RectTorus d L)))).comp
        (closedSubmodule d L).toSubmodule.subtypeL := by rfl

/-- Evaluation formula for `PeriodicHDiv.div` via `divL`. -/
theorem div_def (u : Space d L) : div u = divL u := by rfl

@[simp] theorem divL_apply (u : Space d L) : divL u = div u := by rfl

/-- `PeriodicHDiv.div` is the second component of the underlying ambient $L^2$ jet. -/
theorem div_coe (u : Space d L) : div u = WithLp.snd (u : JetLp d L) := by rfl

@[simp] theorem div_zero : div (0 : Space d L) = 0 := map_zero divL

@[simp] theorem div_add (u v : Space d L) : div (u + v) = div u + div v := map_add divL u v

@[simp] theorem div_neg (u : Space d L) : div (-u) = -div u := map_neg divL u

@[simp] theorem div_sub (u v : Space d L) : div (u - v) = div u - div v := map_sub divL u v

@[simp] theorem div_smul (c : ℝ) (u : Space d L) : div (c • u) = c • div u := map_smul divL c u

/-- Construct an element of $H(\mathrm{div}; \mathbb{T}^d_L)$ from an $L^2$ vector field `u`, an
$L^2$ scalar field `g`, and the periodic weak-divergence identity against smooth periodic tests. -/
def mk (u : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (g : Lp ℝ 2 (volume : Measure (RectTorus d L)))
    (h : ∀ φ : RectTorus d L → ℝ, IsSmoothPeriodic L φ →
      ∫ z : RectTorus d L, (⟪u z, periodicGrad L φ z⟫_ℝ + g z * φ z) = 0) : Space d L :=
  ⟨WithLp.toLp 2 (u, g), by
    change WithLp.toLp 2 (u, g) ∈ closedSubmodule d L
    rw [mem_closedSubmodule_iff]; intro φ; rw [greenFunctional_apply]; exact h φ.val φ.property⟩

/-- Coercing `PeriodicHDiv.mk u g h` to the ambient jet space recovers `WithLp.toLp 2 (u, g)`. -/
theorem coe_mk (u : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (g : Lp ℝ 2 (volume : Measure (RectTorus d L)))
    (h : ∀ φ : RectTorus d L → ℝ, IsSmoothPeriodic L φ →
      ∫ z : RectTorus d L, (⟪u z, periodicGrad L φ z⟫_ℝ + g z * φ z) = 0) :
    ((mk u g h : Space d L) : JetLp d L) = WithLp.toLp 2 (u, g) := by rfl

@[simp] theorem value_mk (u : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (g : Lp ℝ 2 (volume : Measure (RectTorus d L)))
    (h : ∀ φ : RectTorus d L → ℝ, IsSmoothPeriodic L φ →
      ∫ z : RectTorus d L, (⟪u z, periodicGrad L φ z⟫_ℝ + g z * φ z) = 0) :
    value (mk u g h) = u := by rfl

@[simp] theorem div_mk (u : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (RectTorus d L)))
    (g : Lp ℝ 2 (volume : Measure (RectTorus d L)))
    (h : ∀ φ : RectTorus d L → ℝ, IsSmoothPeriodic L φ →
      ∫ z : RectTorus d L, (⟪u z, periodicGrad L φ z⟫_ℝ + g z * φ z) = 0) :
    div (mk u g h) = g := by rfl

/-- The inner product on `PeriodicHDiv.Space d L` is the sum of the component $L^2$ inner
products. -/
theorem inner_eq (u v : Space d L) : ⟪u, v⟫_ℝ = ⟪value u, value v⟫_ℝ + ⟪div u, div v⟫_ℝ := by
  change ⟪(u : JetLp d L), (v : JetLp d L)⟫_ℝ = _
  rw [WithLp.prod_inner_apply, value_coe, value_coe, div_coe, div_coe]; rfl

/-- Integral representation of the Hilbert inner product on `PeriodicHDiv.Space d L`. -/
theorem inner_eq_integral (u v : Space d L) :
    ⟪u, v⟫_ℝ = ∫ z : RectTorus d L, (⟪value u z, value v z⟫_ℝ + div u z * div v z) := by
  rw [inner_eq, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (value u) (value v))
      (L2.integrable_inner (div u) (div v))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])

/-- The squared graph norm on `PeriodicHDiv.Space d L` is `‖value u‖ ^ 2 + ‖div u‖ ^ 2`. -/
theorem norm_sq_eq (u : Space d L) : ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖div u‖ ^ 2 := by
  change ‖(u : JetLp d L)‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2, value_coe, div_coe]

/-- Integral formula for the squared graph norm on `PeriodicHDiv.Space d L`. -/
theorem norm_sq_eq_integral (u : Space d L) :
    ‖u‖ ^ 2 = ∫ z : RectTorus d L, (‖value u z‖ ^ 2 + (div u z) ^ 2) := by
  have h1_ae : (fun z ↦ ⟪value u z, value u z⟫_ℝ) =ᵐ[volume] fun z ↦ ‖value u z‖ ^ 2 :=
    Filter.Eventually.of_forall fun z ↦ real_inner_self_eq_norm_sq (value u z)
  have h2_ae : (fun z ↦ ⟪div u z, div u z⟫_ℝ) =ᵐ[volume] fun z ↦ (div u z) ^ 2 :=
    Filter.Eventually.of_forall fun z ↦ by simp [sq]
  rw [norm_sq_eq, ← real_inner_self_eq_norm_sq (value u), ← real_inner_self_eq_norm_sq (div u),
    L2.inner_def, L2.inner_def, integral_congr_ae h1_ae, integral_congr_ae h2_ae,
    ← integral_add ((L2.integrable_inner (value u) (value u)).congr h1_ae)
      ((L2.integrable_inner (div u) (div u)).congr h2_ae)]

/-- `‖value u‖` is bounded by the $H(\mathrm{div}; \mathbb{T}^d_L)$ graph norm. -/
theorem norm_value_le (u : Space d L) : ‖value u‖ ≤ ‖u‖ := by
  rw [value_coe]; exact WithLp.norm_fst_le _ (u : JetLp d L)

/-- `‖div u‖` is bounded by the $H(\mathrm{div}; \mathbb{T}^d_L)$ graph norm. -/
theorem norm_div_le (u : Space d L) : ‖div u‖ ≤ ‖u‖ := by
  rw [div_coe]; exact WithLp.norm_snd_le _ (u : JetLp d L)

/-- **Weak periodic Green identity** against smooth periodic test functions on $\mathbb{T}^d_L$. -/
theorem integral_inner_periodicGrad_add_div_mul_eq_zero (u : Space d L)
    {φ : RectTorus d L → ℝ} (hφ : IsSmoothPeriodic L φ) :
    ∫ z : RectTorus d L, (⟪value u z, periodicGrad L φ z⟫_ℝ + div u z * φ z) = 0 := by
  have hu : (u : JetLp d L) ∈ closedSubmodule d L := u.property
  rw [mem_closedSubmodule_iff] at hu
  simpa only [greenFunctional_apply, value_coe, div_coe] using hu ⟨φ, hφ⟩

/-- Integration-by-parts form of the weak periodic Green identity on
$H(\mathrm{div}; \mathbb{T}^d_L)$. -/
theorem integral_inner_periodicGrad_eq_neg_integral_div_mul (u : Space d L)
    {φ : RectTorus d L → ℝ} (hφ : IsSmoothPeriodic L φ) :
    ∫ z : RectTorus d L, ⟪value u z, periodicGrad L φ z⟫_ℝ =
      -∫ z : RectTorus d L, div u z * φ z := by
  have hsum := integral_inner_periodicGrad_add_div_mul_eq_zero u hφ
  obtain ⟨_, _, hint1, hint2⟩ := integrable_green_terms (value u) (div u) hφ
  rw [integral_add hint1 hint2] at hsum; exact eq_neg_of_add_eq_zero_left hsum

end Projections

/-! ### Stone-Weierstrass density and uniqueness of weak divergence -/

/-- The $\mathbb{R}$-subalgebra of $C(\mathbb{T}^d_L, \mathbb{R})$ of smooth periodic functions. -/
def smoothPeriodicSubalgebra {d : ℕ} (L : Fin d → ℝ) : Subalgebra ℝ C(RectTorus d L, ℝ) where
  carrier := {f : C(RectTorus d L, ℝ) | IsSmoothPeriodic L f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isSmoothPeriodic_const L 1
  add_mem' hf hg := hf.add hg
  zero_mem' := isSmoothPeriodic_const L 0
  algebraMap_mem' r := isSmoothPeriodic_const L r

@[simp] theorem mem_smoothPeriodicSubalgebra_iff {d : ℕ} {L : Fin d → ℝ}
    (f : C(RectTorus d L, ℝ)) : f ∈ smoothPeriodicSubalgebra L ↔ IsSmoothPeriodic L f := by rfl

private lemma re_circleExp (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma im_circleExp (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma isSmoothPeriodic_coordCos {d : ℕ} (L : Fin d → ℝ) (i : Fin d) :
    IsSmoothPeriodic L (fun z : RectTorus d L ↦ (AddCircle.toCircle (z i) : ℂ).re) := by
  rw [isSmoothPeriodic_iff,
    show ((fun z : RectTorus d L ↦ (AddCircle.toCircle (z i) : ℂ).re) ∘ toRectTorus L) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * Real.pi / L i * x.ofLp i) from
      funext fun x ↦ by
        rw [Function.comp_apply, toRectTorus_apply, AddCircle.toCircle_apply_mk, re_circleExp]]
  exact Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

private lemma isSmoothPeriodic_coordSin {d : ℕ} (L : Fin d → ℝ) (i : Fin d) :
    IsSmoothPeriodic L (fun z : RectTorus d L ↦ (AddCircle.toCircle (z i) : ℂ).im) := by
  rw [isSmoothPeriodic_iff,
    show ((fun z : RectTorus d L ↦ (AddCircle.toCircle (z i) : ℂ).im) ∘ toRectTorus L) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (2 * Real.pi / L i * x.ofLp i) from
      funext fun x ↦ by
        rw [Function.comp_apply, toRectTorus_apply, AddCircle.toCircle_apply_mk, im_circleExp]]
  exact Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)

/-- Smooth periodic functions on $\mathbb{T}^d_L$ separate points when all periods are positive. -/
theorem separatesPoints_smoothPeriodicSubalgebra {d : ℕ} (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    (smoothPeriodicSubalgebra L).SeparatesPoints := by
  intro z w hzw; obtain ⟨i, hi⟩ := Function.ne_iff.mp hzw
  have hcircle : (AddCircle.toCircle (z i) : ℂ) ≠ (AddCircle.toCircle (w i) : ℂ) := fun heq ↦
    hi (AddCircle.injective_toCircle (Fact.out : 0 < L i).ne' (Subtype.ext heq))
  rcases not_and_or.mp (mt Complex.ext_iff.mpr hcircle) with hre | him
  · let fc : C(RectTorus d L, ℝ) :=
      ⟨fun y ↦ (AddCircle.toCircle (y i) : ℂ).re, (isSmoothPeriodic_coordCos L i).continuous⟩
    exact ⟨fc, ⟨fc, isSmoothPeriodic_coordCos L i, rfl⟩, hre⟩
  · let fs : C(RectTorus d L, ℝ) :=
      ⟨fun y ↦ (AddCircle.toCircle (y i) : ℂ).im, (isSmoothPeriodic_coordSin L i).continuous⟩
    exact ⟨fs, ⟨fs, isSmoothPeriodic_coordSin L i, rfl⟩, him⟩

/-- Smooth periodic scalar functions are uniformly dense in $C(\mathbb{T}^d_L, \mathbb{R})$. -/
theorem smoothPeriodicSubalgebra_topologicalClosure_eq_top {d : ℕ} (L : Fin d → ℝ)
    [∀ i, Fact (0 < L i)] : (smoothPeriodicSubalgebra L).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (smoothPeriodicSubalgebra L) (separatesPoints_smoothPeriodicSubalgebra L)

/-- If $u \in H(\mathrm{div}; \mathbb{T}^d_L)$ has zero $L^2$ value, then $\mathrm{div}\,u = 0$. -/
theorem div_eq_zero_of_value_eq_zero {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    {u : Space d L} (hu : value u = 0) : div u = 0 := by
  let μ : Measure (RectTorus d L) := volume
  let toLpC : C(RectTorus d L, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let Λ : C(RectTorus d L, ℝ) →L[ℝ] ℝ := (innerSL ℝ (div u)).comp toLpC
  have hΛ_smooth : ∀ f : C(RectTorus d L, ℝ), f ∈ smoothPeriodicSubalgebra L → Λ f = 0 := by
    intro f hf; rw [mem_smoothPeriodicSubalgebra_iff] at hf
    have hgreen := integral_inner_periodicGrad_add_div_mul_eq_zero u hf
    rw [hu] at hgreen
    have hval_ae :
        (fun z ↦ ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) z, periodicGrad L f z⟫_ℝ +
          div u z * f z) =ᵐ[μ] fun z ↦ div u z * f z := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 μ] with z hz; rw [hz]; simp
    have htoLp_ae : (fun z ↦ ⟪div u z, (toLpC f) z⟫_ℝ) =ᵐ[μ] fun z ↦ div u z * f z := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f] with z hz
      rw [hz]; simp [mul_comm]
    change ⟪div u, toLpC f⟫_ℝ = 0
    rw [L2.inner_def, integral_congr_ae htoLp_ae, ← integral_congr_ae hval_ae, hgreen]
  have hΛ_all : ∀ f : C(RectTorus d L, ℝ), Λ f = 0 := by
    have hcl :=
      closure_minimal (fun f hf ↦ hΛ_smooth f hf) (isClosed_eq Λ.continuous continuous_zero)
    have htop : closure (smoothPeriodicSubalgebra L : Set C(RectTorus d L, ℝ)) = Set.univ := by
      rw [← Subalgebra.topologicalClosure_coe, smoothPeriodicSubalgebra_topologicalClosure_eq_top]
      rfl
    exact fun f ↦ hcl (htop.symm ▸ Set.mem_univ f)
  have hd : DenseRange toLpC :=
    ContinuousMap.toLp_denseRange (α := RectTorus d L) ℝ μ ℝ (p := 2) (by norm_num)
  have hclm : innerSL ℝ (div u) = 0 := ContinuousLinearMap.ext fun g ↦ DenseRange.induction_on hd g
    (isClosed_eq (innerSL ℝ (div u)).continuous continuous_zero) hΛ_all
  simpa using DFunLike.congr_fun hclm (div u)

/-- Equal $L^2$ vector-field components imply equal weak divergences in
$H(\mathrm{div}; \mathbb{T}^d_L)$. -/
theorem div_eq_of_value_eq {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    {u v : Space d L} (h : value u = value v) : div u = div v := by
  apply sub_eq_zero.mp; rw [← div_sub]
  exact div_eq_zero_of_value_eq_zero (by rw [value_sub, h, sub_self])

/-- Elements of $H(\mathrm{div}; \mathbb{T}^d_L)$ are determined by their $L^2$ vector-field
component. -/
@[ext] theorem ext_value {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]
    {u v : Space d L} (h : value u = value v) : u = v :=
  Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext h (div_eq_of_value_eq h)))

/-- The vector-field value projection `PeriodicHDiv.value` is injective. -/
theorem value_injective (d : ℕ) (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    Function.Injective (value (d := d) (L := L)) := fun _ _ ↦ ext_value

/-! ### Classical periodic integration by parts and smooth embedding -/

private lemma integrable_and_integral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ ∧
      ∫ z, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

section ClassicalIBP
variable {d : ℕ} {L : Fin d → ℝ} [∀ i, Fact (0 < L i)]

/-- The torus integral of any directional partial derivative of a $C^1$-periodic scalar function
vanishes by translation invariance of the Haar-Lebesgue measure. -/
theorem integral_partial_eq_zero {ψ : RectTorus d L → ℝ}
    (hψ : ContDiff ℝ 1 (ψ ∘ toRectTorus L)) (i : Fin d) :
    ∫ z : RectTorus d L,
      fderiv ℝ (ψ ∘ toRectTorus L) (Function.surjInv (surjective_toRectTorus L) z)
        (EuclideanSpace.single i 1) = 0 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let g : RectTorus d L → ℝ := fun z ↦
    fderiv ℝ (ψ ∘ toRectTorus L) (Function.surjInv (surjective_toRectTorus L) z) ei
  have hg_cont : Continuous g := by
    rw [(isQuotientMap_toRectTorus L).continuous_iff,
      show g ∘ toRectTorus L = fun x ↦ fderiv ℝ (ψ ∘ toRectTorus L) x ei from
        funext fun x ↦ congr_arg (fun T ↦ T ei) (fderiv_comp_toRectTorus_eq_of_eq L ψ
          (Function.surjInv_eq (surjective_toRectTorus L) (toRectTorus L x)))]
    exact (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ_cont : Continuous ψ := continuous_of_contDiff_comp_toRectTorus hψ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  let F : ℝ → RectTorus d L → ℝ := fun t z ↦ ψ (z + toRectTorus L (t • ei))
  let F' : ℝ → RectTorus d L → ℝ := fun t z ↦ g (z + toRectTorus L (t • ei))
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun _ ↦
      (hψ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    rw [show F 0 = ψ from funext fun z ↦ by simp [F]]
    exact (memLp_of_continuous_rectTorus hψ_cont 1).integrable le_rfl
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    rw [show F' 0 = g from funext fun z ↦ by simp [F']]; exact hg_cont.aestronglyMeasurable
  have hbound : ∀ᵐ z : RectTorus d L ∂volume, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t z‖ ≤ C :=
    Filter.Eventually.of_forall fun _ _ _ ↦ hC _ (Set.mem_univ _)
  have hderiv : ∀ᵐ z : RectTorus d L ∂volume, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s ↦ F s z) (F' t z) t := by
    refine Filter.Eventually.of_forall fun z t _ ↦ ?_
    let xz := Function.surjInv (surjective_toRectTorus L) z
    have hxz : toRectTorus L xz = z := Function.surjInv_eq (surjective_toRectTorus L) z
    have hline : HasDerivAt (fun s : ℝ ↦ xz + s • ei) ei t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const ei).const_add xz
    have hfd := ((hψ.differentiable one_ne_zero).differentiableAt (x := xz + t • ei)).hasFDerivAt
    have heq_torus : toRectTorus L (Function.surjInv (surjective_toRectTorus L)
        (z + toRectTorus L (t • ei))) = toRectTorus L (xz + t • ei) := by
      rw [Function.surjInv_eq (surjective_toRectTorus L), toRectTorus_add, hxz]
    rw [show (fun s : ℝ ↦ F s z) = fun s : ℝ ↦ (ψ ∘ toRectTorus L) (xz + s • ei) from
        funext fun s ↦ by simp [F, Function.comp_apply, toRectTorus_add, hxz],
      show F' t z = fderiv ℝ (ψ ∘ toRectTorus L) (xz + t • ei) ei from
        congr_arg (fun T ↦ T ei) (fderiv_comp_toRectTorus_eq_of_eq L ψ heq_torus)]
    exact hfd.comp_hasDerivAt t hline
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas hF0_int
    hF'0_meas hbound (integrable_const C) hderiv).2
  rw [show (∫ z : RectTorus d L, F' 0 z) = ∫ z : RectTorus d L, g z from
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [F']),
    show (fun t : ℝ ↦ ∫ z : RectTorus d L, F t z) = fun _ : ℝ ↦ ∫ z : RectTorus d L, ψ z from
      funext fun t ↦ integral_add_right_eq_self ψ (toRectTorus L (t • ei))] at hparam
  exact hparam.unique (hasDerivAt_const (0 : ℝ) (∫ z : RectTorus d L, ψ z))

/-- **Classical periodic integration by parts** for $C^1$-periodic vector fields on
$\mathbb{T}^d_L$ against smooth periodic scalar functions. -/
theorem integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero
    {u : RectTorus d L → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 (u ∘ toRectTorus L))
    {φ : RectTorus d L → ℝ} (hφ : IsSmoothPeriodic L φ) :
    ∫ z : RectTorus d L, (⟪u z, periodicGrad L φ z⟫_ℝ + periodicDiv L u z * φ z) = 0 := by
  have hφ1 : ContDiff ℝ 1 (φ ∘ toRectTorus L) :=
    (isSmoothPeriodic_iff.mp hφ).of_le (WithTop.coe_le_coe.mpr le_top)
  let ψ : Fin d → RectTorus d L → ℝ := fun i z ↦ (u z).ofLp i * φ z
  have hψ : ∀ i : Fin d, ContDiff ℝ 1 (ψ i ∘ toRectTorus L) := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hu).mul hφ1
  let dψ : Fin d → RectTorus d L → ℝ := fun i z ↦
    fderiv ℝ (ψ i ∘ toRectTorus L) (Function.surjInv (surjective_toRectTorus L) z)
      (EuclideanSpace.single i 1)
  have hdψ_int : ∀ i : Fin d, Integrable (dψ i) volume := fun i ↦ by
    have hcont : Continuous (dψ i) := by
      rw [(isQuotientMap_toRectTorus L).continuous_iff,
        show dψ i ∘ toRectTorus L = fun x ↦
          fderiv ℝ (ψ i ∘ toRectTorus L) x (EuclideanSpace.single i 1) from
          funext fun x ↦ congr_arg (fun T ↦ T (EuclideanSpace.single i 1))
            (fderiv_comp_toRectTorus_eq_of_eq L (ψ i)
              (Function.surjInv_eq (surjective_toRectTorus L) (toRectTorus L x)))]
      exact ((hψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (memLp_of_continuous_rectTorus hcont 1).integrable le_rfl
  have hpt : ∀ z : RectTorus d L,
      ⟪u z, periodicGrad L φ z⟫_ℝ + periodicDiv L u z * φ z = ∑ i : Fin d, dψ i z := by
    intro z
    let xz := Function.surjInv (surjective_toRectTorus L) z
    have hxz : toRectTorus L xz = z := Function.surjInv_eq (surjective_toRectTorus L) z
    have hu_sum : u z = ∑ i : Fin d, (u z).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hgrad_inner : ⟪u z, periodicGrad L φ z⟫_ℝ = ∑ i : Fin d,
        (u z).ofLp i * fderiv ℝ (φ ∘ toRectTorus L) xz (EuclideanSpace.single i 1) := by
      rw [← hxz, periodicGrad_toRectTorus, inner_gradient_right, conj_trivial, hxz]
      conv_lhs => rw [hu_sum]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hdiv_mul : periodicDiv L u z * φ z = ∑ i : Fin d,
        fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i) xz (EuclideanSpace.single i 1) * φ z := by
      rw [← hxz, periodicDiv_toRectTorus, hxz, Finset.sum_mul]
    rw [hgrad_inner, hdiv_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_fd : HasFDerivAt (fun y ↦ (u (toRectTorus L y)).ofLp i)
        (fderiv ℝ (fun y ↦ (u (toRectTorus L y)).ofLp i) xz) xz :=
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
        hu).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hφ_fd := ((hφ1.differentiable one_ne_zero).differentiableAt (x := xz)).hasFDerivAt
    change _ = fderiv ℝ ((fun y ↦ (u (toRectTorus L y)).ofLp i) * (φ ∘ toRectTorus L)) xz
      (EuclideanSpace.single i 1)
    rw [(hui_fd.mul hφ_fd).fderiv]; simp [hxz, mul_comm]
  rw [funext hpt, (integrable_and_integral_sum Finset.univ fun i _ ↦ hdψ_int i).2]
  exact Finset.sum_eq_zero fun i _ ↦ integral_partial_eq_zero (hψ i) i

/-- Embed a $C^1$-periodic vector field into $H(\mathrm{div}; \mathbb{T}^d_L)$. -/
def ofContDiffPeriodic (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 1 (u ∘ toRectTorus L)) : Space d L :=
  let hu2 := memLp_of_continuous_rectTorus (continuous_of_contDiff_comp_toRectTorus hu) 2
  let hdiv2 := memLp_of_continuous_rectTorus (continuous_periodicDiv_of_contDiff hu) 2
  mk (hu2.toLp u) (hdiv2.toLp (periodicDiv L u)) (fun φ hφ ↦ by
    have hint_ae :
        (fun z ↦ ⟪(hu2.toLp u) z, periodicGrad L φ z⟫_ℝ +
          (hdiv2.toLp (periodicDiv L u)) z * φ z) =ᵐ[volume]
        fun z ↦ ⟪u z, periodicGrad L φ z⟫_ℝ + periodicDiv L u z * φ z := by
      filter_upwards [hu2.coeFn_toLp, hdiv2.coeFn_toLp] with z hz1 hz2; rw [hz1, hz2]
    rw [integral_congr_ae hint_ae]
    exact integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero hu hφ)

/-- `value (ofContDiffPeriodic u hu)` agrees almost everywhere with `u`. -/
theorem value_ofContDiffPeriodic_ae (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 1 (u ∘ toRectTorus L)) :
    (value (ofContDiffPeriodic u hu) : RectTorus d L → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] u :=
  (memLp_of_continuous_rectTorus (continuous_of_contDiff_comp_toRectTorus hu) 2).coeFn_toLp

/-- `div (ofContDiffPeriodic u hu)` agrees almost everywhere with `periodicDiv L u`. -/
theorem div_ofContDiffPeriodic_ae (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 1 (u ∘ toRectTorus L)) :
    (div (ofContDiffPeriodic u hu) : RectTorus d L → ℝ) =ᵐ[volume] periodicDiv L u :=
  (memLp_of_continuous_rectTorus (continuous_periodicDiv_of_contDiff hu) 2).coeFn_toLp

/-- Embed a smooth periodic vector field into $H(\mathrm{div}; \mathbb{T}^d_L)$. -/
def ofSmoothPeriodic (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : IsSmoothPeriodic L u) : Space d L :=
  ofContDiffPeriodic u ((isSmoothPeriodic_iff.mp hu).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Unapplied relation between `ofSmoothPeriodic` and `ofContDiffPeriodic`. -/
theorem ofSmoothPeriodic_def (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : IsSmoothPeriodic L u) : ofSmoothPeriodic u hu =
      ofContDiffPeriodic u
        ((isSmoothPeriodic_iff.mp hu).of_le (WithTop.coe_le_coe.mpr le_top)) := by rfl

/-- `value (ofSmoothPeriodic u hu)` agrees almost everywhere with `u`. -/
theorem value_ofSmoothPeriodic_ae (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : IsSmoothPeriodic L u) :
    (value (ofSmoothPeriodic u hu) : RectTorus d L → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] u := by
  rw [ofSmoothPeriodic_def]; exact value_ofContDiffPeriodic_ae u _

/-- `div (ofSmoothPeriodic u hu)` agrees almost everywhere with `periodicDiv L u`. -/
theorem div_ofSmoothPeriodic_ae (u : RectTorus d L → EuclideanSpace ℝ (Fin d))
    (hu : IsSmoothPeriodic L u) :
    (div (ofSmoothPeriodic u hu) : RectTorus d L → ℝ) =ᵐ[volume] periodicDiv L u := by
  rw [ofSmoothPeriodic_def]; exact div_ofContDiffPeriodic_ae u _

end ClassicalIBP

/-! ### Explicit non-solenoidal mode and nontriviality -/

section NontrivialMode
variable {d : ℕ} [NeZero d]

/-- The fundamental non-solenoidal sinusoidal mode $u(z) = \sin(2\pi z_0 / L_0)\, e_0$ on
$\mathbb{T}^d_L$ for $d \ge 1$. -/
def fundamentalSinMode (L : Fin d → ℝ) (z : RectTorus d L) : EuclideanSpace ℝ (Fin d) :=
  (AddCircle.toCircle (z 0) : ℂ).im • EuclideanSpace.single (0 : Fin d) (1 : ℝ)

/-- Unapplied formula for `PeriodicHDiv.fundamentalSinMode`. -/
theorem fundamentalSinMode_def (L : Fin d → ℝ) : fundamentalSinMode L = fun z : RectTorus d L ↦
    (AddCircle.toCircle (z 0) : ℂ).im • EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by rfl

@[simp] theorem fundamentalSinMode_toRectTorus (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fundamentalSinMode L (toRectTorus L x) =
      Real.sin (2 * Real.pi / L 0 * x.ofLp 0) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
  dsimp only [fundamentalSinMode]
  rw [toRectTorus_apply, AddCircle.toCircle_apply_mk, im_circleExp]

/-- `PeriodicHDiv.fundamentalSinMode` is smooth periodic. -/
theorem isSmoothPeriodic_fundamentalSinMode (L : Fin d → ℝ) :
    IsSmoothPeriodic L (fundamentalSinMode L) := by
  rw [isSmoothPeriodic_iff,
    show fundamentalSinMode L ∘ toRectTorus L = fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sin (2 * Real.pi / L 0 * x.ofLp 0) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) from
      funext (fundamentalSinMode_toRectTorus L)]
  exact (Real.contDiff_sin.comp (contDiff_const.mul
    (EuclideanSpace.proj (0 : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff)).smul
      contDiff_const

/-- Pointwise periodic divergence of `fundamentalSinMode L` on `toRectTorus L x`. -/
theorem periodicDiv_fundamentalSinMode_toRectTorus (L : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodicDiv L (fundamentalSinMode L) (toRectTorus L x) =
      (2 * Real.pi / L 0) * Real.cos (2 * Real.pi / L 0 * x.ofLp 0) := by
  rw [periodicDiv_toRectTorus, Finset.sum_eq_single (0 : Fin d)]
  · rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
        (fundamentalSinMode L (toRectTorus L y)).ofLp 0) =
        fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (2 * Real.pi / L 0 * y.ofLp 0) from
        funext fun y ↦ by simp [fundamentalSinMode_toRectTorus]]
    let ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (2 * Real.pi / L 0) • EuclideanSpace.proj 0
    have hfd : HasFDerivAt (fun y ↦ Real.sin (ℓ y)) _ x :=
      (Real.hasDerivAt_sin (ℓ x)).comp_hasFDerivAt x ℓ.hasFDerivAt
    change fderiv ℝ (fun y ↦ Real.sin (ℓ y)) x (EuclideanSpace.single 0 1) = _
    rw [hfd.fderiv]; simp [ℓ, mul_comm]
  · intro i _ hi
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
        (fundamentalSinMode L (toRectTorus L y)).ofLp i) = fun _ ↦ 0 from
        funext fun y ↦ by simp [fundamentalSinMode_toRectTorus, hi]]; simp
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin d)) h0

/-- `fundamentalSinMode` embedded as an element of $H(\mathrm{div}; \mathbb{T}^d_L)$. -/
def fundamentalModeHDiv (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] : Space d L :=
  ofSmoothPeriodic (fundamentalSinMode L) (isSmoothPeriodic_fundamentalSinMode L)

/-- Definitional formula for `PeriodicHDiv.fundamentalModeHDiv`. -/
theorem fundamentalModeHDiv_def (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] : fundamentalModeHDiv L =
    ofSmoothPeriodic (fundamentalSinMode L) (isSmoothPeriodic_fundamentalSinMode L) := by rfl

/-- `value (fundamentalModeHDiv L)` agrees almost everywhere with `fundamentalSinMode L`. -/
theorem value_fundamentalModeHDiv_ae (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    (value (fundamentalModeHDiv L) : RectTorus d L → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      fundamentalSinMode L :=
  fundamentalModeHDiv_def L ▸ value_ofSmoothPeriodic_ae _ (isSmoothPeriodic_fundamentalSinMode L)

/-- `div (fundamentalModeHDiv L)` agrees almost everywhere with
`periodicDiv L (fundamentalSinMode L)`. -/
theorem div_fundamentalModeHDiv_ae (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    (div (fundamentalModeHDiv L) : RectTorus d L → ℝ) =ᵐ[volume]
      periodicDiv L (fundamentalSinMode L) :=
  fundamentalModeHDiv_def L ▸ div_ofSmoothPeriodic_ae _ (isSmoothPeriodic_fundamentalSinMode L)

/-- The weak divergence of `fundamentalModeHDiv L` is nonzero in $L^2(\mathbb{T}^d_L)$. -/
theorem div_fundamentalModeHDiv_ne_zero (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    div (fundamentalModeHDiv L) ≠ 0 := by
  intro hzero
  have hae0 : (div (fundamentalModeHDiv L) : RectTorus d L → ℝ) =ᵐ[volume] 0 := by
    rw [hzero]; exact Lp.coeFn_zero ℝ 2 (volume : Measure (RectTorus d L))
  have heq : periodicDiv L (fundamentalSinMode L) = 0 :=
    ((isSmoothPeriodic_fundamentalSinMode L).periodicDiv.continuous.ae_eq_iff_eq
      volume continuous_zero).mp ((div_fundamentalModeHDiv_ae L).symm.trans hae0)
  have hval0 := congr_fun heq (toRectTorus L 0)
  rw [periodicDiv_fundamentalSinMode_toRectTorus] at hval0
  simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, mul_one, Pi.zero_apply] at hval0
  exact (div_pos Real.two_pi_pos (Fact.out : 0 < L 0)).ne' hval0

/-- `fundamentalModeHDiv L` is a nonzero element of $H(\mathrm{div}; \mathbb{T}^d_L)$. -/
theorem fundamentalModeHDiv_ne_zero (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    fundamentalModeHDiv L ≠ 0 := fun hzero ↦
  div_fundamentalModeHDiv_ne_zero L (by rw [hzero, div_zero])

end NontrivialMode

/-- Whenever $d \ge 1$ and all periods $L_i$ are strictly positive,
$H(\mathrm{div}; \mathbb{T}^d_L)$ admits a nonzero element with nonzero weak divergence. -/
theorem exists_ne_zero_and_div_ne_zero (d : ℕ) [NeZero d] (L : Fin d → ℝ)
    [∀ i, Fact (0 < L i)] : ∃ u : Space d L, u ≠ 0 ∧ div u ≠ 0 :=
  ⟨fundamentalModeHDiv L, fundamentalModeHDiv_ne_zero L, div_fundamentalModeHDiv_ne_zero L⟩

/-- `PeriodicHDiv.Space d L` is nontrivial whenever $d \ge 1$ and all periods are positive. -/
instance instNontrivial (d : ℕ) [NeZero d] (L : Fin d → ℝ) [∀ i, Fact (0 < L i)] :
    Nontrivial (Space d L) :=
  ⟨⟨fundamentalModeHDiv L, 0, fundamentalModeHDiv_ne_zero L⟩⟩

end PeriodicHDiv

end
