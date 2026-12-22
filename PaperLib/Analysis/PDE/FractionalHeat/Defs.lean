module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-Dimensional Fractional Heat Equation: Kernel, Principal-Value Half-Laplacian, and Solutions

This module establishes the foundational definitions and basic analytical interfaces for the
one-dimensional fractional heat equation `∂_t u + (-Δ)^{1/2} u = 0` driven by the Cauchy
principal-value half-Laplacian on `ℝ`:

1. **Cauchy–Poisson 1D heat kernel**: `cauchyHeatKernel1D`, positivity, spatial symmetry,
   hyperbolic scaling, `L¹` integrability, and unit-mass normalization on `ℝ`.
2. **Truncated and principal-value half-Laplacian**: exterior punctured complement `pvExterior1D`
   and its disjoint ray decomposition (`pvExterior1D_eq_union`, `disjoint_Iio_Ioi_pvExterior1D`),
   truncated singular integral `truncHalfLaplacian1D`, pointwise principal-value predicate
   `HasPVHalfLaplacian1DAt`, value functional `pvHalfLaplacian1D`, and uniform principal-value
   convergence predicate `HasUniformPVHalfLaplacian1DOn`.
3. **Weighted Cauchy tail space**: `MemCauchyTail1D` (`L¹((1 + y²)⁻¹ dy)`), measurability, local
   integrability, vector-space and lattice closure, and boundedness criterion.
4. **Solution classes and Cauchy–Poisson semigroup**: strong (`IsStrongFracHeatSolution1D`,
   `IsGlobalStrongFracHeatSolution1D`), classical (`IsClassicalFracHeatSolution1D`), and smooth
   (`IsSmoothFracHeatSolution1D`) solution classes, their regularity hierarchy and time-translation
   invariance, and the forward Cauchy–Poisson semigroup extension `cauchyPoissonSemigroup1D`.

## Main declarations

* `PaperLib.PDE.cauchyHeatKernel1D`, `PaperLib.PDE.integrable_cauchyHeatKernel1D`,
  `PaperLib.PDE.integral_cauchyHeatKernel1D`
* `PaperLib.PDE.pvExterior1D`, `PaperLib.PDE.pvExterior1D_eq_union`,
  `PaperLib.PDE.disjoint_Iio_Ioi_pvExterior1D`, `PaperLib.PDE.truncHalfLaplacian1D`,
  `PaperLib.PDE.HasPVHalfLaplacian1DAt`, `PaperLib.PDE.pvHalfLaplacian1D`,
  `PaperLib.PDE.HasUniformPVHalfLaplacian1DOn`
* `PaperLib.PDE.MemCauchyTail1D`, `PaperLib.PDE.MemCauchyTail1D.locallyIntegrable`,
  `PaperLib.PDE.MemCauchyTail1D.of_bounded`
* `PaperLib.PDE.IsStrongFracHeatSolution1D`, `PaperLib.PDE.IsGlobalStrongFracHeatSolution1D`,
  `PaperLib.PDE.IsClassicalFracHeatSolution1D`, `PaperLib.PDE.IsSmoothFracHeatSolution1D`,
  `PaperLib.PDE.cauchyPoissonSemigroup1D`

## References

* Mateusz Dembny, Mikołaj Sierżęga, *A sharp Harnack bound for a nonlocal heat equation*,
  arXiv:2303.08186 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. One-dimensional Cauchy–Poisson heat kernel -/

section CauchyHeatKernel

/-- The one-dimensional Cauchy–Poisson heat kernel
`k(x, t) = (π t)⁻¹ (1 + |x|² / t²)⁻¹`, fundamental solution of `∂_t u + (-Δ)^{1/2} u = 0`
for `t > 0`. -/
def cauchyHeatKernel1D (x t : ℝ) : ℝ :=
  (Real.pi * t)⁻¹ * (1 + |x| ^ 2 / t ^ 2)⁻¹

/-- Unfolding identity for `cauchyHeatKernel1D`. -/
theorem cauchyHeatKernel1D_def (x t : ℝ) :
    cauchyHeatKernel1D x t = (Real.pi * t)⁻¹ * (1 + |x| ^ 2 / t ^ 2)⁻¹ := by
  rfl

/-- Equivalent form of `cauchyHeatKernel1D` dropping the absolute value inside `|x|²`. -/
theorem cauchyHeatKernel1D_eq_inv_sq (x t : ℝ) :
    cauchyHeatKernel1D x t = (Real.pi * t)⁻¹ * (1 + x ^ 2 / t ^ 2)⁻¹ := by
  rw [cauchyHeatKernel1D_def, sq_abs]

/-- Rational form `k(x, t) = t / (π (t² + x²))` for `t ≠ 0`. -/
theorem cauchyHeatKernel1D_eq_div {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    cauchyHeatKernel1D x t = t / (Real.pi * (t ^ 2 + x ^ 2)) := by
  have hden : t ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [cauchyHeatKernel1D_eq_inv_sq]
  field_simp

/-- Strict positivity of `cauchyHeatKernel1D` for `t > 0`. -/
theorem cauchyHeatKernel1D_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < cauchyHeatKernel1D x t := by
  rw [cauchyHeatKernel1D_def]
  positivity

/-- Nonnegativity of `cauchyHeatKernel1D` for `t ≥ 0`. -/
theorem cauchyHeatKernel1D_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ cauchyHeatKernel1D x t := by
  rw [cauchyHeatKernel1D_def]
  positivity

/-- Even symmetry `k(-x, t) = k(x, t)` in the spatial argument. -/
@[simp, grind =]
theorem cauchyHeatKernel1D_neg_left (x t : ℝ) :
    cauchyHeatKernel1D (-x) t = cauchyHeatKernel1D x t := by
  simp [cauchyHeatKernel1D_def]

/-- Symmetry of `cauchyHeatKernel1D` in spatial differences `x - y`. -/
theorem cauchyHeatKernel1D_sub_comm (x y t : ℝ) :
    cauchyHeatKernel1D (y - x) t = cauchyHeatKernel1D (x - y) t := by
  rw [← cauchyHeatKernel1D_neg_left (y - x) t, neg_sub]

/-- Value of `cauchyHeatKernel1D` at the spatial origin `x = 0` for `t ≠ 0`. -/
@[simp]
theorem cauchyHeatKernel1D_zero_left {t : ℝ} (ht : t ≠ 0) :
    cauchyHeatKernel1D 0 t = (Real.pi * t)⁻¹ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [cauchyHeatKernel1D_eq_div ht]
  field_simp
  ring

/-- Junk value `cauchyHeatKernel1D x 0 = 0` at `t = 0`. -/
@[simp]
theorem cauchyHeatKernel1D_zero_right (x : ℝ) :
    cauchyHeatKernel1D x 0 = 0 := by
  simp [cauchyHeatKernel1D_def]

/-- Hyperbolic scaling `k(c x, c t) = c⁻¹ k(x, t)` for `c > 0`. -/
theorem cauchyHeatKernel1D_rescale {c : ℝ} (hc : 0 < c) (x t : ℝ) :
    cauchyHeatKernel1D (c * x) (c * t) = c⁻¹ * cauchyHeatKernel1D x t := by
  rw [cauchyHeatKernel1D_def, cauchyHeatKernel1D_def, abs_mul, abs_of_pos hc, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  have hmul : (Real.pi * (c * t))⁻¹ = c⁻¹ * (Real.pi * t)⁻¹ := by
    rw [← mul_assoc, mul_comm Real.pi c, mul_assoc, mul_inv_rev, mul_comm]
  rw [hmul, mul_assoc]

/-- Spatial Lebesgue integrability of `x ↦ cauchyHeatKernel1D x t` for `t > 0`. -/
theorem integrable_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ cauchyHeatKernel1D x t) volume := by
  refine ((integrable_inv_one_add_mul_sq (inv_ne_zero ht.ne')).const_mul
    (Real.pi * t)⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cauchyHeatKernel1D_eq_inv_sq]
  ring

/-- Spatial Lebesgue integrability of the translated kernel `y ↦ cauchyHeatKernel1D (x - y) t`
for `t > 0`. -/
theorem integrable_cauchyHeatKernel1D_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ cauchyHeatKernel1D (x - y) t) volume :=
  (integrable_cauchyHeatKernel1D ht).comp_sub_left x

/-- Unit-mass normalization `∫ x, cauchyHeatKernel1D x t = 1` for `t > 0`. -/
@[simp]
theorem integral_cauchyHeatKernel1D {t : ℝ} (ht : 0 < t) :
    ∫ x, cauchyHeatKernel1D x t = 1 := by
  have heq : (fun x ↦ cauchyHeatKernel1D x t) =
      fun x ↦ (Real.pi * t)⁻¹ * (1 + (t⁻¹ * x) ^ 2)⁻¹ := by
    ext x
    rw [cauchyHeatKernel1D_eq_inv_sq]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht_ne : t ≠ 0 := ht.ne'
  rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv, abs_of_pos ht]
  field_simp

/-- Unit-mass normalization `∫ y, cauchyHeatKernel1D (x - y) t = 1` for `t > 0`. -/
@[simp]
theorem integral_cauchyHeatKernel1D_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y, cauchyHeatKernel1D (x - y) t = 1 := by
  rw [integral_sub_left_eq_self (fun y ↦ cauchyHeatKernel1D y t) volume x,
    integral_cauchyHeatKernel1D ht]

end CauchyHeatKernel

/-! ### 2. Truncated and principal-value half-Laplacian on `ℝ` -/

section PVHalfLaplacian

/-- Exterior punctured region `E_ε(x) = {y : ℝ | ε < |x - y|}` for the one-dimensional Cauchy
principal-value integral. -/
def pvExterior1D (x ε : ℝ) : Set ℝ :=
  {y : ℝ | ε < |x - y|}

/-- Unfolding identity for `pvExterior1D`. -/
theorem pvExterior1D_def (x ε : ℝ) :
    pvExterior1D x ε = {y : ℝ | ε < |x - y|} := by
  rfl

/-- Membership characterization for `pvExterior1D`. -/
@[simp, grind =]
theorem mem_pvExterior1D {x ε y : ℝ} :
    y ∈ pvExterior1D x ε ↔ ε < |x - y| := by
  rfl

/-- The exterior punctured region `pvExterior1D x ε` is open in `ℝ`. -/
theorem isOpen_pvExterior1D (x ε : ℝ) :
    IsOpen (pvExterior1D x ε) :=
  isOpen_lt continuous_const (continuous_const.sub continuous_id).abs

/-- The exterior punctured region `pvExterior1D x ε` is Borel measurable in `ℝ`. -/
theorem measurableSet_pvExterior1D (x ε : ℝ) :
    MeasurableSet (pvExterior1D x ε) :=
  (isOpen_pvExterior1D x ε).measurableSet

/-- Decomposition of `pvExterior1D x ε` into left and right open rays for `ε ≥ 0`. -/
theorem pvExterior1D_eq_union {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    pvExterior1D x ε = Iio (x - ε) ∪ Ioi (x + ε) := by
  ext y
  simp only [mem_pvExterior1D, mem_union, mem_Iio, mem_Ioi]
  constructor
  · intro hy
    rcases lt_or_ge (x - y) 0 with hneg | hnonneg
    · rw [abs_of_neg hneg] at hy
      exact Or.inr (by linarith)
    · rw [abs_of_nonneg hnonneg] at hy
      exact Or.inl (by linarith)
  · rintro (hleft | hright)
    · have hpos : 0 < x - y := by linarith [hε]
      rw [abs_of_pos hpos]
      linarith
    · have hneg : x - y < 0 := by linarith [hε]
      rw [abs_of_neg hneg]
      linarith

/-- Disjointness of the left and right exterior rays `(-∞, x - ε)` and `(x + ε, ∞)` for `ε ≥ 0`. -/
theorem disjoint_Iio_Ioi_pvExterior1D {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    Disjoint (Iio (x - ε)) (Ioi (x + ε)) :=
  Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by linarith [mem_Iio.mp hy₁, mem_Ioi.mp hy₂]

/-- Truncated half-Laplacian singular integral
`I_ε f(x) = π⁻¹ ∫_{y ∈ E_ε(x)} (f x - f y) / |x - y|² dy`. -/
def truncHalfLaplacian1D (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ y in pvExterior1D x ε, (f x - f y) / |x - y| ^ 2

/-- Unfolding identity for `truncHalfLaplacian1D`. -/
theorem truncHalfLaplacian1D_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    truncHalfLaplacian1D ε f x =
      Real.pi⁻¹ * ∫ y in pvExterior1D x ε, (f x - f y) / |x - y| ^ 2 := by
  rfl

/-- `truncHalfLaplacian1D` vanishes identically on constant functions. -/
@[simp]
theorem truncHalfLaplacian1D_const (ε c x : ℝ) :
    truncHalfLaplacian1D ε (fun _ ↦ c) x = 0 := by
  simp [truncHalfLaplacian1D_def]

/-- `truncHalfLaplacian1D` vanishes on the zero function. -/
@[simp, grind =]
theorem truncHalfLaplacian1D_zero (ε x : ℝ) :
    truncHalfLaplacian1D ε 0 x = 0 := by
  simp [truncHalfLaplacian1D_def]

/-- `HasPVHalfLaplacian1DAt f x L` states that `f` admits the Cauchy principal-value
half-Laplacian `L` at `x`: for every `ε > 0`, `y ↦ (f x - f y) / |x - y|²` is integrable on
`pvExterior1D x ε`, and `truncHalfLaplacian1D ε f x → L` as `ε → 0⁺`. -/
def HasPVHalfLaplacian1DAt (f : ℝ → ℝ) (x L : ℝ) : Prop :=
  (∀ ε > 0, IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) ∧
    Tendsto (fun ε ↦ truncHalfLaplacian1D ε f x) (𝓝[>] 0) (𝓝 L)

/-- Unfolding equivalence for `HasPVHalfLaplacian1DAt`. -/
@[grind =]
theorem hasPVHalfLaplacian1DAt_iff {f : ℝ → ℝ} {x L : ℝ} :
    HasPVHalfLaplacian1DAt f x L ↔
      (∀ ε > 0, IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) ∧
        Tendsto (fun ε ↦ truncHalfLaplacian1D ε f x) (𝓝[>] 0) (𝓝 L) := by
  rfl

/-- Exterior integrability extracted from `HasPVHalfLaplacian1DAt`. -/
theorem HasPVHalfLaplacian1DAt.integrableOn {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume :=
  hf.1 ε hε

/-- Principal-value limit `truncHalfLaplacian1D ε f x → L` extracted from
`HasPVHalfLaplacian1DAt`. -/
theorem HasPVHalfLaplacian1DAt.tendsto {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) :
    Tendsto (fun ε ↦ truncHalfLaplacian1D ε f x) (𝓝[>] 0) (𝓝 L) :=
  hf.2

/-- Uniqueness of the Cauchy principal-value half-Laplacian at `x`. -/
theorem HasPVHalfLaplacian1DAt.unique {f : ℝ → ℝ} {x L₁ L₂ : ℝ}
    (h₁ : HasPVHalfLaplacian1DAt f x L₁) (h₂ : HasPVHalfLaplacian1DAt f x L₂) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Every constant function has principal-value half-Laplacian `0` at every point `x : ℝ`. -/
theorem hasPVHalfLaplacian1DAt_const (c x : ℝ) :
    HasPVHalfLaplacian1DAt (fun _ ↦ c) x 0 := by
  refine ⟨fun ε _ ↦ ?_, by simp⟩
  simp

/-- Value of the Cauchy principal-value half-Laplacian `(-Δ)_{PV}^{1/2} f(x)` defined as the
right-hand limit of `truncHalfLaplacian1D ε f x` as `ε → 0⁺`. -/
def pvHalfLaplacian1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ truncHalfLaplacian1D ε f x)

/-- Unfolding identity for `pvHalfLaplacian1D`. -/
theorem pvHalfLaplacian1D_def (f : ℝ → ℝ) (x : ℝ) :
    pvHalfLaplacian1D f x = limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ truncHalfLaplacian1D ε f x) := by
  rfl

/-- Evaluation of `pvHalfLaplacian1D f x` when `HasPVHalfLaplacian1DAt f x L` holds. -/
theorem HasPVHalfLaplacian1DAt.pvHalfLaplacian1D_eq {f : ℝ → ℝ} {x L : ℝ}
    (hf : HasPVHalfLaplacian1DAt f x L) :
    pvHalfLaplacian1D f x = L :=
  hf.tendsto.limUnder_eq

/-- `pvHalfLaplacian1D` vanishes identically on constant functions. -/
@[simp]
theorem pvHalfLaplacian1D_const (c x : ℝ) :
    pvHalfLaplacian1D (fun _ ↦ c) x = 0 :=
  (hasPVHalfLaplacian1DAt_const c x).pvHalfLaplacian1D_eq

/-- `pvHalfLaplacian1D` vanishes on the zero function. -/
@[simp, grind =]
theorem pvHalfLaplacian1D_zero (x : ℝ) :
    pvHalfLaplacian1D 0 x = 0 :=
  pvHalfLaplacian1D_const 0 x

/-- `HasUniformPVHalfLaplacian1DOn f g K` states that the truncated singular integrals
`truncHalfLaplacian1D ε f` are well-defined at every `x ∈ K` and converge uniformly on `K` to `g`
as `ε → 0⁺`. -/
def HasUniformPVHalfLaplacian1DOn (f g : ℝ → ℝ) (K : Set ℝ) : Prop :=
  (∀ x ∈ K, ∀ ε > 0, IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) ∧
    TendstoUniformlyOn (fun ε x ↦ truncHalfLaplacian1D ε f x) g (𝓝[>] 0) K

/-- Unfolding equivalence for `HasUniformPVHalfLaplacian1DOn`. -/
@[grind =]
theorem hasUniformPVHalfLaplacian1DOn_iff {f g : ℝ → ℝ} {K : Set ℝ} :
    HasUniformPVHalfLaplacian1DOn f g K ↔
      (∀ x ∈ K, ∀ ε > 0,
        IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume) ∧
        TendstoUniformlyOn (fun ε x ↦ truncHalfLaplacian1D ε f x) g (𝓝[>] 0) K := by
  rfl

/-- Pointwise exterior integrability on `K` extracted from `HasUniformPVHalfLaplacian1DOn`. -/
theorem HasUniformPVHalfLaplacian1DOn.integrableOn {f g : ℝ → ℝ} {K : Set ℝ}
    (h : HasUniformPVHalfLaplacian1DOn f g K) {x : ℝ} (hx : x ∈ K) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (f x - f y) / |x - y| ^ 2) (pvExterior1D x ε) volume :=
  h.1 x hx ε hε

/-- Uniform convergence `TendstoUniformlyOn` extracted from `HasUniformPVHalfLaplacian1DOn`. -/
theorem HasUniformPVHalfLaplacian1DOn.tendstoUniformlyOn {f g : ℝ → ℝ} {K : Set ℝ}
    (h : HasUniformPVHalfLaplacian1DOn f g K) :
    TendstoUniformlyOn (fun ε x ↦ truncHalfLaplacian1D ε f x) g (𝓝[>] 0) K :=
  h.2

/-- Uniform principal-value convergence on `K` implies `HasPVHalfLaplacian1DAt f x (g x)` at every
point `x ∈ K`. -/
theorem HasUniformPVHalfLaplacian1DOn.hasPVHalfLaplacian1DAt {f g : ℝ → ℝ} {K : Set ℝ}
    (h : HasUniformPVHalfLaplacian1DOn f g K) {x : ℝ} (hx : x ∈ K) :
    HasPVHalfLaplacian1DAt f x (g x) :=
  ⟨fun _ hε ↦ h.integrableOn hx hε, h.tendstoUniformlyOn.tendsto_at hx⟩

/-- Monotonicity of `HasUniformPVHalfLaplacian1DOn` under subset inclusion `K' ⊆ K`. -/
theorem HasUniformPVHalfLaplacian1DOn.mono {f g : ℝ → ℝ} {K K' : Set ℝ}
    (h : HasUniformPVHalfLaplacian1DOn f g K) (hsub : K' ⊆ K) :
    HasUniformPVHalfLaplacian1DOn f g K' :=
  ⟨fun _ hx _ hε ↦ h.integrableOn (hsub hx) hε, h.tendstoUniformlyOn.mono hsub⟩

end PVHalfLaplacian

/-! ### 3. Weighted Cauchy tail space `L¹((1 + y²)⁻¹ dy)` -/

section CauchyTail

/-- `MemCauchyTail1D f` states that `y ↦ f y / (1 + y²)` is Lebesgue integrable on `ℝ`, i.e.
`f ∈ L¹((1 + y²)⁻¹ dy)`. -/
def MemCauchyTail1D (f : ℝ → ℝ) : Prop :=
  Integrable (fun y : ℝ ↦ f y / (1 + y ^ 2)) volume

/-- Unfolding equivalence for `MemCauchyTail1D`. -/
@[grind =]
theorem memCauchyTail1D_iff {f : ℝ → ℝ} :
    MemCauchyTail1D f ↔ Integrable (fun y : ℝ ↦ f y / (1 + y ^ 2)) volume := by
  rfl

/-- Weighted integrability extracted from `MemCauchyTail1D`. -/
theorem MemCauchyTail1D.integrable {f : ℝ → ℝ} (hf : MemCauchyTail1D f) :
    Integrable (fun y : ℝ ↦ f y / (1 + y ^ 2)) volume :=
  hf

/-- Every function in `MemCauchyTail1D` is almost everywhere strongly measurable on `ℝ`. -/
theorem MemCauchyTail1D.aestronglyMeasurable {f : ℝ → ℝ} (hf : MemCauchyTail1D f) :
    AEStronglyMeasurable f volume := by
  have hcont : Continuous (fun y : ℝ ↦ 1 + y ^ 2) := by fun_prop
  exact (hf.integrable.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
    (Eventually.of_forall fun y ↦ div_mul_cancel₀ (f y) (by positivity))

/-- Every function in `MemCauchyTail1D` is locally Lebesgue integrable on `ℝ`. -/
theorem MemCauchyTail1D.locallyIntegrable {f : ℝ → ℝ} (hf : MemCauchyTail1D f) :
    LocallyIntegrable f volume := by
  have hcont : Continuous (fun y : ℝ ↦ 1 + y ^ 2) := by fun_prop
  exact (hf.integrable.locallyIntegrable.mul_continuous hcont).congr
    (Eventually.of_forall fun y ↦ div_mul_cancel₀ (f y) (by positivity))

/-- The zero function belongs to `MemCauchyTail1D`. -/
@[simp]
theorem memCauchyTail1D_zero : MemCauchyTail1D 0 := by
  simp [memCauchyTail1D_iff]

/-- Every constant function belongs to `MemCauchyTail1D`. -/
@[simp]
theorem memCauchyTail1D_const (c : ℝ) : MemCauchyTail1D (fun _ ↦ c) := by
  rw [memCauchyTail1D_iff]
  exact (integrable_inv_one_add_sq.const_mul c).congr
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv c (1 + y ^ 2)).symm)

/-- Closure of `MemCauchyTail1D` under pointwise addition. -/
theorem MemCauchyTail1D.add {f g : ℝ → ℝ} (hf : MemCauchyTail1D f) (hg : MemCauchyTail1D g) :
    MemCauchyTail1D (fun y ↦ f y + g y) := by
  rw [memCauchyTail1D_iff]
  exact (hf.integrable.add hg.integrable).congr
    (Eventually.of_forall fun y ↦ (add_div (f y) (g y) (1 + y ^ 2)).symm)

/-- Closure of `MemCauchyTail1D` under pointwise subtraction. -/
theorem MemCauchyTail1D.sub {f g : ℝ → ℝ} (hf : MemCauchyTail1D f) (hg : MemCauchyTail1D g) :
    MemCauchyTail1D (fun y ↦ f y - g y) := by
  rw [memCauchyTail1D_iff]
  exact (hf.integrable.sub hg.integrable).congr
    (Eventually.of_forall fun y ↦ (sub_div (f y) (g y) (1 + y ^ 2)).symm)

/-- Closure of `MemCauchyTail1D` under pointwise negation. -/
theorem MemCauchyTail1D.neg {f : ℝ → ℝ} (hf : MemCauchyTail1D f) :
    MemCauchyTail1D (fun y ↦ -f y) := by
  rw [memCauchyTail1D_iff]
  exact hf.integrable.neg.congr
    (Eventually.of_forall fun y ↦ (neg_div (1 + y ^ 2) (f y)).symm)

/-- Closure of `MemCauchyTail1D` under scalar multiplication by a real constant. -/
theorem MemCauchyTail1D.const_mul {f : ℝ → ℝ} (hf : MemCauchyTail1D f) (c : ℝ) :
    MemCauchyTail1D (fun y ↦ c * f y) := by
  rw [memCauchyTail1D_iff]
  exact (hf.integrable.const_mul c).congr
    (Eventually.of_forall fun y ↦ (mul_div_assoc c (f y) (1 + y ^ 2)).symm)

/-- Closure of `MemCauchyTail1D` under pointwise absolute value. -/
theorem MemCauchyTail1D.abs {f : ℝ → ℝ} (hf : MemCauchyTail1D f) :
    MemCauchyTail1D (fun y ↦ |f y|) := by
  rw [memCauchyTail1D_iff]
  refine hf.integrable.abs.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2)]

/-- Every measurable globally bounded function belongs to `MemCauchyTail1D`. -/
theorem MemCauchyTail1D.of_bounded {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) : MemCauchyTail1D f := by
  rw [memCauchyTail1D_iff]
  have hinv : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ f y / (1 + y ^ 2)) volume :=
    (hf.mul hinv.aestronglyMeasurable).congr
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (1 + y ^ 2)).symm)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + y ^ 2), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hC y) (by positivity)

end CauchyTail

/-! ### 4. Solution classes, regularity hierarchy, and the Cauchy–Poisson semigroup -/

section SolutionsAndSemigroup

/-- Strong solution of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × [τ, T)`: jointly continuous on
`ℝ × [τ, T)`, time-differentiable with jointly continuous `∂_t u` on `ℝ × (τ, T)`, and admitting
the pointwise Cauchy principal-value half-Laplacian `-∂_t u(x, t)` on `ℝ × (τ, T)`. -/
def IsStrongFracHeatSolution1D (u : ℝ → ℝ → ℝ) (τ T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ Ico τ T) ∧
    ((∀ x, ∀ t ∈ Ioo τ T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo τ T)) ∧
    ∀ x, ∀ t ∈ Ioo τ T, HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t)

/-- Global strong solution of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × [τ, ∞)`: a strong solution on
`ℝ × [τ, T)` for every finite horizon `T > τ`. -/
def IsGlobalStrongFracHeatSolution1D (u : ℝ → ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ T > τ, IsStrongFracHeatSolution1D u τ T

/-- Classical solution of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, T)`: jointly continuous on
`ℝ × (0, T)`, slicewise `C²` in space on `(0, T)`, time-differentiable with jointly continuous
`∂_t u` on `ℝ × (0, T)`, and admitting the pointwise Cauchy principal-value half-Laplacian
`-∂_t u(x, t)` on `ℝ × (0, T)`. -/
def IsClassicalFracHeatSolution1D (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ Ioo 0 T) ∧
    (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t)) ∧
    ((∀ x, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo 0 T)) ∧
    ∀ x, ∀ t ∈ Ioo 0 T, HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t)

/-- Smooth solution of `∂_t u + (-Δ)^{1/2} u = 0` on `ℝ × (0, T)`: jointly `C^∞` on `ℝ × (0, T)`
and admitting the pointwise Cauchy principal-value half-Laplacian `-∂_t u(x, t)` on
`ℝ × (0, T)`. -/
def IsSmoothFracHeatSolution1D (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioo 0 T) ∧
    ∀ x, ∀ t ∈ Ioo 0 T, HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t)

section StrongProjections

variable {u : ℝ → ℝ → ℝ} {τ T : ℝ}

/-- Unfolding equivalence for `IsStrongFracHeatSolution1D`. -/
@[grind =]
theorem isStrongFracHeatSolution1D_iff :
    IsStrongFracHeatSolution1D u τ T ↔
      ContinuousOn (Function.uncurry u) (univ ×ˢ Ico τ T) ∧
        ((∀ x, ∀ t ∈ Ioo τ T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
          ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo τ T)) ∧
        ∀ x, ∀ t ∈ Ioo τ T,
          HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) := by
  rfl

/-- Joint continuity of a strong fractional heat solution on `ℝ × [τ, T)`. -/
theorem IsStrongFracHeatSolution1D.continuousOn (hu : IsStrongFracHeatSolution1D u τ T) :
    ContinuousOn (Function.uncurry u) (univ ×ˢ Ico τ T) :=
  hu.1

/-- Pointwise time differentiability of a strong fractional heat solution on `ℝ × (τ, T)`. -/
theorem IsStrongFracHeatSolution1D.differentiableAt_time
    (hu : IsStrongFracHeatSolution1D u τ T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    DifferentiableAt ℝ (fun s ↦ u x s) t :=
  hu.2.1.1 x t ht

/-- Joint continuity of `∂_t u` on `ℝ × (τ, T)` for a strong fractional heat solution. -/
theorem IsStrongFracHeatSolution1D.continuousOn_deriv_time
    (hu : IsStrongFracHeatSolution1D u τ T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo τ T) :=
  hu.2.1.2

/-- Pointwise principal-value evolution `(-Δ)_{PV}^{1/2} (u(·, t))(x) = -∂_t u(x, t)` on
`ℝ × (τ, T)` for a strong fractional heat solution. -/
theorem IsStrongFracHeatSolution1D.hasPVHalfLaplacian1DAt
    (hu : IsStrongFracHeatSolution1D u τ T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) :=
  hu.2.2 x t ht

/-- Pointwise fractional heat equation `∂_t u + (-Δ)_{PV}^{1/2} u = 0` on `ℝ × (τ, T)` for a
strong fractional heat solution. -/
theorem IsStrongFracHeatSolution1D.fracHeat_eq
    (hu : IsStrongFracHeatSolution1D u τ T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo τ T) :
    deriv (fun s ↦ u x s) t + pvHalfLaplacian1D (fun y ↦ u y t) x = 0 := by
  rw [(hu.hasPVHalfLaplacian1DAt x ht).pvHalfLaplacian1D_eq, add_neg_cancel]

/-- Time-translation invariance of strong fractional heat solutions by `+ δ`. -/
theorem IsStrongFracHeatSolution1D.comp_add_time (δ : ℝ)
    (hu : IsStrongFracHeatSolution1D u (τ + δ) (T + δ)) :
    IsStrongFracHeatSolution1D (fun x t ↦ u x (t + δ)) τ T := by
  have hcont_shift : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + δ)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨(hu.continuousOn.comp hcont_shift.continuousOn fun p hp ↦
      ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun _ _ ↦ rfl,
    ⟨fun x t ht ↦ (hu.differentiableAt_time x ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t
      (differentiableAt_id.add_const δ),
      (hu.continuousOn_deriv_time.comp hcont_shift.continuousOn fun p hp ↦
        ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun p _ ↦
        deriv_comp_add_const (fun s ↦ u p.1 s) δ p.2⟩,
    fun x t ht ↦ ?_⟩
  rw [deriv_comp_add_const (fun s ↦ u x s) δ t]
  exact hu.hasPVHalfLaplacian1DAt x ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Restriction of a strong fractional heat solution to a smaller upper horizon `T' ≤ T`. -/
theorem IsStrongFracHeatSolution1D.mono_right {T' : ℝ}
    (hu : IsStrongFracHeatSolution1D u τ T) (hT : T' ≤ T) :
    IsStrongFracHeatSolution1D u τ T' :=
  ⟨hu.continuousOn.mono (prod_mono Subset.rfl (Ico_subset_Ico_right hT)),
    ⟨fun x _ ht ↦ hu.differentiableAt_time x (Ioo_subset_Ioo_right hT ht),
      hu.continuousOn_deriv_time.mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hT))⟩,
    fun x _ ht ↦ hu.hasPVHalfLaplacian1DAt x (Ioo_subset_Ioo_right hT ht)⟩

end StrongProjections

section GlobalStrongProjections

variable {u : ℝ → ℝ → ℝ} {τ : ℝ}

/-- Unfolding equivalence for `IsGlobalStrongFracHeatSolution1D`. -/
@[grind =]
theorem isGlobalStrongFracHeatSolution1D_iff :
    IsGlobalStrongFracHeatSolution1D u τ ↔ ∀ T > τ, IsStrongFracHeatSolution1D u τ T := by
  rfl

/-- Restriction of a global strong fractional heat solution to a finite horizon `T > τ`. -/
theorem IsGlobalStrongFracHeatSolution1D.isStrongFracHeatSolution1D
    (hu : IsGlobalStrongFracHeatSolution1D u τ) {T : ℝ} (hT : τ < T) :
    IsStrongFracHeatSolution1D u τ T :=
  hu T hT

/-- Joint continuity of a global strong fractional heat solution on `ℝ × [τ, ∞)`. -/
theorem IsGlobalStrongFracHeatSolution1D.continuousOn
    (hu : IsGlobalStrongFracHeatSolution1D u τ) :
    ContinuousOn (Function.uncurry u) (univ ×ˢ Ici τ) := by
  intro p hp
  have hT : τ < p.2 + 1 := by linarith [mem_Ici.mp hp.2]
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Iio (p.2 + 1)) := isOpen_univ.prod isOpen_Iio
  have hnhds : (univ : Set ℝ) ×ˢ Ico τ (p.2 + 1) ∈ 𝓝[univ ×ˢ Ici τ] p :=
    Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ p.1, lt_add_one p.2⟩)))
      fun _ hq ↦ ⟨mem_univ _, hq.1.2, hq.2.2⟩
  exact ((hu.isStrongFracHeatSolution1D hT).continuousOn p
    ⟨mem_univ _, hp.2, lt_add_one p.2⟩).mono_of_mem_nhdsWithin hnhds

/-- Pointwise time differentiability of a global strong fractional heat solution on
`ℝ × (τ, ∞)`. -/
theorem IsGlobalStrongFracHeatSolution1D.differentiableAt_time
    (hu : IsGlobalStrongFracHeatSolution1D u τ) (x : ℝ) {t : ℝ} (ht : τ < t) :
    DifferentiableAt ℝ (fun s ↦ u x s) t :=
  (hu.isStrongFracHeatSolution1D (by linarith : τ < t + 1)).differentiableAt_time x
    ⟨ht, lt_add_one t⟩

/-- Joint continuity of `∂_t u` on `ℝ × (τ, ∞)` for a global strong fractional heat solution. -/
theorem IsGlobalStrongFracHeatSolution1D.continuousOn_deriv_time
    (hu : IsGlobalStrongFracHeatSolution1D u τ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioi τ) := by
  intro p hp
  have hT : τ < p.2 + 1 := by linarith [mem_Ioi.mp hp.2]
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Iio (p.2 + 1)) := isOpen_univ.prod isOpen_Iio
  have hnhds : (univ : Set ℝ) ×ˢ Ioo τ (p.2 + 1) ∈ 𝓝[univ ×ˢ Ioi τ] p :=
    Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_univ p.1, lt_add_one p.2⟩)))
      fun _ hq ↦ ⟨mem_univ _, hq.1.2, hq.2.2⟩
  exact ((hu.isStrongFracHeatSolution1D hT).continuousOn_deriv_time p
    ⟨mem_univ _, hp.2, lt_add_one p.2⟩).mono_of_mem_nhdsWithin hnhds

/-- Pointwise principal-value evolution `(-Δ)_{PV}^{1/2} (u(·, t))(x) = -∂_t u(x, t)` on
`ℝ × (τ, ∞)` for a global strong fractional heat solution. -/
theorem IsGlobalStrongFracHeatSolution1D.hasPVHalfLaplacian1DAt
    (hu : IsGlobalStrongFracHeatSolution1D u τ) (x : ℝ) {t : ℝ} (ht : τ < t) :
    HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) :=
  (hu.isStrongFracHeatSolution1D (by linarith : τ < t + 1)).hasPVHalfLaplacian1DAt x
    ⟨ht, lt_add_one t⟩

/-- Pointwise fractional heat equation `∂_t u + (-Δ)_{PV}^{1/2} u = 0` on `ℝ × (τ, ∞)` for a
global strong fractional heat solution. -/
theorem IsGlobalStrongFracHeatSolution1D.fracHeat_eq
    (hu : IsGlobalStrongFracHeatSolution1D u τ) (x : ℝ) {t : ℝ} (ht : τ < t) :
    deriv (fun s ↦ u x s) t + pvHalfLaplacian1D (fun y ↦ u y t) x = 0 :=
  (hu.isStrongFracHeatSolution1D (by linarith : τ < t + 1)).fracHeat_eq x ⟨ht, lt_add_one t⟩

/-- Time-translation invariance of global strong fractional heat solutions by `+ δ`. -/
theorem IsGlobalStrongFracHeatSolution1D.comp_add_time (δ : ℝ)
    (hu : IsGlobalStrongFracHeatSolution1D u (τ + δ)) :
    IsGlobalStrongFracHeatSolution1D (fun x t ↦ u x (t + δ)) τ :=
  fun T hT ↦ (hu.isStrongFracHeatSolution1D (by linarith : τ + δ < T + δ)).comp_add_time δ

end GlobalStrongProjections

section ClassicalProjections

variable {u : ℝ → ℝ → ℝ} {T : ℝ}

/-- Unfolding equivalence for `IsClassicalFracHeatSolution1D`. -/
@[grind =]
theorem isClassicalFracHeatSolution1D_iff :
    IsClassicalFracHeatSolution1D u T ↔
      ContinuousOn (Function.uncurry u) (univ ×ˢ Ioo 0 T) ∧
        (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ u x t)) ∧
        ((∀ x, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
          ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo 0 T)) ∧
        ∀ x, ∀ t ∈ Ioo 0 T,
          HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) := by
  rfl

/-- Joint continuity of a classical fractional heat solution on `ℝ × (0, T)`. -/
theorem IsClassicalFracHeatSolution1D.continuousOn (hu : IsClassicalFracHeatSolution1D u T) :
    ContinuousOn (Function.uncurry u) (univ ×ˢ Ioo 0 T) :=
  hu.1

/-- Spatial `C²` regularity on each time slice `t ∈ (0, T)` for a classical fractional heat
solution. -/
theorem IsClassicalFracHeatSolution1D.contDiff_space
    (hu : IsClassicalFracHeatSolution1D u T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 2 (fun x ↦ u x t) :=
  hu.2.1 t ht

/-- Pointwise time differentiability of a classical fractional heat solution on `ℝ × (0, T)`. -/
theorem IsClassicalFracHeatSolution1D.differentiableAt_time
    (hu : IsClassicalFracHeatSolution1D u T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    DifferentiableAt ℝ (fun s ↦ u x s) t :=
  hu.2.2.1.1 x t ht

/-- Joint continuity of `∂_t u` on `ℝ × (0, T)` for a classical fractional heat solution. -/
theorem IsClassicalFracHeatSolution1D.continuousOn_deriv_time
    (hu : IsClassicalFracHeatSolution1D u T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo 0 T) :=
  hu.2.2.1.2

/-- Pointwise principal-value evolution `(-Δ)_{PV}^{1/2} (u(·, t))(x) = -∂_t u(x, t)` on
`ℝ × (0, T)` for a classical fractional heat solution. -/
theorem IsClassicalFracHeatSolution1D.hasPVHalfLaplacian1DAt
    (hu : IsClassicalFracHeatSolution1D u T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) :=
  hu.2.2.2 x t ht

/-- Pointwise fractional heat equation `∂_t u + (-Δ)_{PV}^{1/2} u = 0` on `ℝ × (0, T)` for a
classical fractional heat solution. -/
theorem IsClassicalFracHeatSolution1D.fracHeat_eq
    (hu : IsClassicalFracHeatSolution1D u T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ u x s) t + pvHalfLaplacian1D (fun y ↦ u y t) x = 0 := by
  rw [(hu.hasPVHalfLaplacian1DAt x ht).pvHalfLaplacian1D_eq, add_neg_cancel]

/-- Forward time-translation invariance of classical fractional heat solutions by `δ ≥ 0`. -/
theorem IsClassicalFracHeatSolution1D.comp_add_time {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : IsClassicalFracHeatSolution1D u (T + δ)) :
    IsClassicalFracHeatSolution1D (fun x t ↦ u x (t + δ)) T := by
  have hcont_shift : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + δ)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨(hu.continuousOn.comp hcont_shift.continuousOn fun p hp ↦
      ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun _ _ ↦ rfl,
    fun t ht ↦ hu.contDiff_space ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨fun x t ht ↦ (hu.differentiableAt_time x ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t
      (differentiableAt_id.add_const δ),
      (hu.continuousOn_deriv_time.comp hcont_shift.continuousOn fun p hp ↦
        ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun p _ ↦
        deriv_comp_add_const (fun s ↦ u p.1 s) δ p.2⟩,
    fun x t ht ↦ ?_⟩
  rw [deriv_comp_add_const (fun s ↦ u x s) δ t]
  exact hu.hasPVHalfLaplacian1DAt x ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Restriction of a classical fractional heat solution to a smaller upper horizon `T' ≤ T`. -/
theorem IsClassicalFracHeatSolution1D.mono_right {T' : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T) (hT : T' ≤ T) :
    IsClassicalFracHeatSolution1D u T' :=
  ⟨hu.continuousOn.mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hT)),
    fun _ ht ↦ hu.contDiff_space (Ioo_subset_Ioo_right hT ht),
    ⟨fun x _ ht ↦ hu.differentiableAt_time x (Ioo_subset_Ioo_right hT ht),
      hu.continuousOn_deriv_time.mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hT))⟩,
    fun x _ ht ↦ hu.hasPVHalfLaplacian1DAt x (Ioo_subset_Ioo_right hT ht)⟩

/-- Every classical fractional heat solution on `ℝ × (0, T)` restricts to a strong fractional heat
solution on `ℝ × [τ, T)` for every `0 < τ`. -/
theorem IsClassicalFracHeatSolution1D.isStrongFracHeatSolution1D
    (hu : IsClassicalFracHeatSolution1D u T) {τ : ℝ} (hτ : 0 < τ) :
    IsStrongFracHeatSolution1D u τ T := by
  have hsub_Ico : (univ : Set ℝ) ×ˢ Ico τ T ⊆ univ ×ˢ Ioo 0 T :=
    fun _ hp ↦ ⟨mem_univ _, hτ.trans_le hp.2.1, hp.2.2⟩
  have hsub_Ioo : (univ : Set ℝ) ×ˢ Ioo τ T ⊆ univ ×ˢ Ioo 0 T :=
    fun _ hp ↦ ⟨mem_univ _, hτ.trans hp.2.1, hp.2.2⟩
  exact ⟨hu.continuousOn.mono hsub_Ico,
    ⟨fun x _ ht ↦ hu.differentiableAt_time x ⟨hτ.trans ht.1, ht.2⟩,
      hu.continuousOn_deriv_time.mono hsub_Ioo⟩,
    fun x _ ht ↦ hu.hasPVHalfLaplacian1DAt x ⟨hτ.trans ht.1, ht.2⟩⟩

end ClassicalProjections

section SmoothProjections

variable {u : ℝ → ℝ → ℝ} {T : ℝ}

/-- Unfolding equivalence for `IsSmoothFracHeatSolution1D`. -/
@[grind =]
theorem isSmoothFracHeatSolution1D_iff :
    IsSmoothFracHeatSolution1D u T ↔
      ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioo 0 T) ∧
        ∀ x, ∀ t ∈ Ioo 0 T,
          HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) := by
  rfl

/-- Joint `C^∞` regularity of a smooth fractional heat solution on `ℝ × (0, T)`. -/
theorem IsSmoothFracHeatSolution1D.contDiffOn (hu : IsSmoothFracHeatSolution1D u T) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ioo 0 T) :=
  hu.1

/-- Pointwise principal-value evolution `(-Δ)_{PV}^{1/2} (u(·, t))(x) = -∂_t u(x, t)` on
`ℝ × (0, T)` for a smooth fractional heat solution. -/
theorem IsSmoothFracHeatSolution1D.hasPVHalfLaplacian1DAt
    (hu : IsSmoothFracHeatSolution1D u T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasPVHalfLaplacian1DAt (fun y ↦ u y t) x (-deriv (fun s ↦ u x s) t) :=
  hu.2 x t ht

/-- Pointwise fractional heat equation `∂_t u + (-Δ)_{PV}^{1/2} u = 0` on `ℝ × (0, T)` for a
smooth fractional heat solution. -/
theorem IsSmoothFracHeatSolution1D.fracHeat_eq
    (hu : IsSmoothFracHeatSolution1D u T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ u x s) t + pvHalfLaplacian1D (fun y ↦ u y t) x = 0 := by
  rw [(hu.hasPVHalfLaplacian1DAt x ht).pvHalfLaplacian1D_eq, add_neg_cancel]

private lemma contDiffAt_uncurry_of_isSmoothFrac (hu : IsSmoothFracHeatSolution1D u T)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ (Function.uncurry u) (x, t) :=
  hu.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩)

private lemma hasDerivAt_uncurry_snd_frac {x t : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ u x s) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t := by
  have hemb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (((hasDerivAt_const t x).hasFDerivAt.prodMk (hasDerivAt_id' t).hasFDerivAt).hasDerivAt
      ).congr_deriv (by simp)
  exact HasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt hemb

/-- Every smooth fractional heat solution on `ℝ × (0, T)` is a classical fractional heat solution
on `ℝ × (0, T)`. -/
theorem IsSmoothFracHeatSolution1D.isClassicalFracHeatSolution1D
    (hu : IsSmoothFracHeatSolution1D u T) :
    IsClassicalFracHeatSolution1D u T := by
  have hfd_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) (univ ×ˢ Ioo 0 T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
      (hu.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioo) (by simp))
  have hderiv_eq : ∀ x, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ u x s) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t := fun x _ ht ↦
    hasDerivAt_uncurry_snd_frac
      ((contDiffAt_uncurry_of_isSmoothFrac hu x ht).differentiableAt (by simp))
  refine ⟨hu.contDiffOn.continuousOn,
    fun _ ht ↦ contDiff_iff_contDiffAt.mpr fun x ↦
      ((contDiffAt_uncurry_of_isSmoothFrac hu x ht).comp x
        (contDiff_id.prodMk contDiff_const).contDiffAt).of_le (by simp),
    ⟨fun x t ht ↦ (hderiv_eq x t ht).differentiableAt,
      hfd_cont.congr fun p hp ↦ (hderiv_eq p.1 p.2 hp.2).deriv⟩,
    hu.hasPVHalfLaplacian1DAt⟩

/-- Joint continuity of a smooth fractional heat solution on `ℝ × (0, T)`. -/
theorem IsSmoothFracHeatSolution1D.continuousOn (hu : IsSmoothFracHeatSolution1D u T) :
    ContinuousOn (Function.uncurry u) (univ ×ˢ Ioo 0 T) :=
  hu.isClassicalFracHeatSolution1D.continuousOn

/-- Pointwise time differentiability of a smooth fractional heat solution on `ℝ × (0, T)`. -/
theorem IsSmoothFracHeatSolution1D.differentiableAt_time
    (hu : IsSmoothFracHeatSolution1D u T) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    DifferentiableAt ℝ (fun s ↦ u x s) t :=
  hu.isClassicalFracHeatSolution1D.differentiableAt_time x ht

/-- Joint continuity of `∂_t u` on `ℝ × (0, T)` for a smooth fractional heat solution. -/
theorem IsSmoothFracHeatSolution1D.continuousOn_deriv_time
    (hu : IsSmoothFracHeatSolution1D u T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (univ ×ˢ Ioo 0 T) :=
  hu.isClassicalFracHeatSolution1D.continuousOn_deriv_time

/-- Forward time-translation invariance of smooth fractional heat solutions by `δ ≥ 0`. -/
theorem IsSmoothFracHeatSolution1D.comp_add_time {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : IsSmoothFracHeatSolution1D u (T + δ)) :
    IsSmoothFracHeatSolution1D (fun x t ↦ u x (t + δ)) T := by
  have hcd_shift : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, p.2 + δ)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  refine ⟨(hu.contDiffOn.comp hcd_shift.contDiffOn fun p hp ↦
      ⟨mem_univ _, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr fun _ _ ↦ rfl,
    fun x t ht ↦ ?_⟩
  rw [deriv_comp_add_const (fun s ↦ u x s) δ t]
  exact hu.hasPVHalfLaplacian1DAt x ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Restriction of a smooth fractional heat solution to a smaller upper horizon `T' ≤ T`. -/
theorem IsSmoothFracHeatSolution1D.mono_right {T' : ℝ}
    (hu : IsSmoothFracHeatSolution1D u T) (hT : T' ≤ T) :
    IsSmoothFracHeatSolution1D u T' :=
  ⟨hu.contDiffOn.mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right hT)),
    fun x _ ht ↦ hu.hasPVHalfLaplacian1DAt x (Ioo_subset_Ioo_right hT ht)⟩

/-- Every smooth fractional heat solution on `ℝ × (0, T)` restricts to a strong fractional heat
solution on `ℝ × [τ, T)` for every `0 < τ`. -/
theorem IsSmoothFracHeatSolution1D.isStrongFracHeatSolution1D
    (hu : IsSmoothFracHeatSolution1D u T) {τ : ℝ} (hτ : 0 < τ) :
    IsStrongFracHeatSolution1D u τ T :=
  hu.isClassicalFracHeatSolution1D.isStrongFracHeatSolution1D hτ

end SmoothProjections

/-- Forward Cauchy–Poisson semigroup extension `P_τ[ν](x, t)` from initial time `τ : ℝ`:
equal to `∫ y, cauchyHeatKernel1D (x - y) (t - τ) * ν y` for `τ < t` and to `ν x` for `t ≤ τ`. -/
def cauchyPoissonSemigroup1D (τ : ℝ) (ν : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if τ < t then ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * ν y else ν x

/-- Unfolding identity for `cauchyPoissonSemigroup1D`. -/
theorem cauchyPoissonSemigroup1D_def (τ : ℝ) (ν : ℝ → ℝ) (x t : ℝ) :
    cauchyPoissonSemigroup1D τ ν x t =
      if τ < t then ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * ν y else ν x := by
  rfl

/-- Integral representation of `cauchyPoissonSemigroup1D τ ν x t` for `τ < t`. -/
theorem cauchyPoissonSemigroup1D_of_lt {τ t : ℝ} (ht : τ < t) (ν : ℝ → ℝ) (x : ℝ) :
    cauchyPoissonSemigroup1D τ ν x t = ∫ y, cauchyHeatKernel1D (x - y) (t - τ) * ν y := by
  simp [cauchyPoissonSemigroup1D_def, ht]

/-- Initial-trace extension of `cauchyPoissonSemigroup1D τ ν x t` for `t ≤ τ`. -/
theorem cauchyPoissonSemigroup1D_of_le {τ t : ℝ} (ht : t ≤ τ) (ν : ℝ → ℝ) (x : ℝ) :
    cauchyPoissonSemigroup1D τ ν x t = ν x := by
  simp [cauchyPoissonSemigroup1D_def, not_lt.mpr ht]

/-- Initial-time trace `cauchyPoissonSemigroup1D τ ν x τ = ν x` at `t = τ`. -/
@[simp]
theorem cauchyPoissonSemigroup1D_self (τ : ℝ) (ν : ℝ → ℝ) (x : ℝ) :
    cauchyPoissonSemigroup1D τ ν x τ = ν x :=
  cauchyPoissonSemigroup1D_of_le le_rfl ν x

/-- `cauchyPoissonSemigroup1D` sends the zero initial datum to `0`. -/
@[simp]
theorem cauchyPoissonSemigroup1D_zero (τ x t : ℝ) :
    cauchyPoissonSemigroup1D τ 0 x t = 0 := by
  simp [cauchyPoissonSemigroup1D_def]

/-- `cauchyPoissonSemigroup1D` preserves constant profiles `fun _ ↦ c` for all `x, t : ℝ`. -/
theorem cauchyPoissonSemigroup1D_const (τ c x t : ℝ) :
    cauchyPoissonSemigroup1D τ (fun _ ↦ c) x t = c := by
  rw [cauchyPoissonSemigroup1D_def]
  split_ifs with ht
  · rw [integral_mul_const, integral_cauchyHeatKernel1D_sub (sub_pos.mpr ht) x, one_mul]
  · rfl

/-- Time-shift reduction `P_τ[ν](x, t + τ) = P_0[ν](x, t)`. -/
theorem cauchyPoissonSemigroup1D_shift_time (τ : ℝ) (ν : ℝ → ℝ) (x t : ℝ) :
    cauchyPoissonSemigroup1D τ ν x (t + τ) = cauchyPoissonSemigroup1D 0 ν x t := by
  simp [cauchyPoissonSemigroup1D_def]

end SolutionsAndSemigroup

end PaperLib.PDE

end

end
