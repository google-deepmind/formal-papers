module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Support

/-!
# Smooth Unitary Characters, Schwartz--Bruhat Spaces, and Local Fourier Calculus

This module develops smooth nontrivial unitary additive characters, locally constant compactly
supported Schwartz--Bruhat function spaces $C_c^\infty(V, E)$, punctured and zero-integral Schwartz
subspaces, and the local-field Fourier transform on finite-dimensional vector spaces $V = F^d$ over
a nonarchimedean local field $F$, together with its (under standard Lean axioms) linearity,
dilation,
and
volume-preserving affine equivariance laws, character conductors, and compact open fractional
lattices.

Poonen--Tate Fourier--Plancherel duality, $L^2$-density, punctured/zero-integral bijectivity,
alternating involutivity, and unconditional $d = 0$ base-case and hypothesis-sharpness witnesses are
proved in `PaperLib.NumberTheory.LocalField.LocalFourier` (which publicly re-exports this
module).

## Main declarations

* `TauCeti.IsSmoothUnitaryAddChar`, `TauCeti.isSmoothUnitaryAddChar_iff`,
  `TauCeti.IsSmoothUnitaryAddChar.apply_neg`, `TauCeti.IsSmoothUnitaryAddChar.apply_neg_mul`,
  `TauCeti.IsSmoothUnitaryAddChar.apply_ne_zero`, `TauCeti.not_isSmoothUnitaryAddChar_one`,
  `TauCeti.IsSmoothUnitaryAddChar.exists_conductor`: smooth nontrivial unitary additive characters
  and existence of their exact valuation-ball conductor.
* `TauCeti.localSchwartzSubmodule`, `TauCeti.localSchwartz`, `TauCeti.puncturedLocalSchwartz`,
  `TauCeti.zeroIntegralLocalSchwartz`, `TauCeti.localSchwartz_indicator_isCompact_isOpen`,
  `TauCeti.localSchwartz_comp_homeomorph`, `TauCeti.localSchwartz_memLp`,
  `TauCeti.localSchwartz_integrable`: Schwartz--Bruhat spaces $C_c^\infty(V, E)$, $C_c^\infty(V)$,
  $C_c^\infty(V \setminus \{0\})$, and $\mathcal{S}_0(V, \mu)$.
* `TauCeti.localFourierTransform`, `TauCeti.localFourierTransform_zero`,
  `TauCeti.localFourierTransform_add`, `TauCeti.localFourierTransform_smul`,
  `TauCeti.localFourierTransform_dilate`, `TauCeti.localFourierTransform_mulVec_add`: the local
  Fourier transform on $F^d$ and its linearity, dilation, and volume-preserving affine equivariance.
* `TauCeti.valuationBallAddSubgroup`, `TauCeti.localLatticeBox`: compact open fractional valuation
  balls and coordinate lattices $(\varpi^n \mathcal{O}_F)^d$ in $F^d$.
* `TauCeti.localFourierTransform_fin_zero_inversion_plancherel`,
  `TauCeti.localFourierTransform_sharpness_trivial_char`,
  `TauCeti.localFourierTransform_sharpness_degenerate_form`: unconditional $d = 0$ base case and
  sharpness counterexamples for nontriviality of $\psi$ and nondegeneracy of $B$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace TauCeti

/-! ### Smooth Unitary Additive Characters -/

section SmoothUnitaryAddChar

variable {F : Type*} [AddGroup F] [TopologicalSpace F]

/-- A smooth nontrivial unitary additive character $\psi : F \to \mathbb{C}^\times$ on a
topological additive group $F$ (in particular, a nonarchimedean local field): $\psi$ is continuous,
takes values on the unit circle $\|\psi(x)\| = 1$, and is nontrivial ($\exists x \in F,\,
\psi(x) \ne 1$). -/
def IsSmoothUnitaryAddChar (ψ : AddChar F ℂ) : Prop :=
  Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1

theorem isSmoothUnitaryAddChar_def (ψ : AddChar F ℂ) :
    IsSmoothUnitaryAddChar ψ = (Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1) := rfl

@[simp, grind =]
theorem isSmoothUnitaryAddChar_iff {ψ : AddChar F ℂ} :
    IsSmoothUnitaryAddChar ψ ↔ Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1 := Iff.rfl

/-- Every smooth unitary additive character takes nonzero values everywhere. -/
theorem IsSmoothUnitaryAddChar.apply_ne_zero {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (x : F) : ψ x ≠ 0 := fun h0 ↦ by
  have h1 := hψ.2.1 x; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- For a smooth unitary additive character $\psi$, $\psi(-x) = \overline{\psi(x)}$. -/
theorem IsSmoothUnitaryAddChar.apply_neg {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (x : F) : ψ (-x) = star (ψ x) := by
  have hmul : ψ (-x) * ψ x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hstar : star (ψ x) * ψ x = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hψ.2.1 x]; simp
  exact mul_right_cancel₀ (hψ.apply_ne_zero x) (hmul.trans hstar.symm)

/-- For a smooth unitary additive character $\psi$, $\psi(-x) \psi(x) = 1$. -/
theorem IsSmoothUnitaryAddChar.apply_neg_mul {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (x : F) : ψ (-x) * ψ x = 1 := by
  rw [hψ.apply_neg x, RCLike.star_def, Complex.conj_mul', hψ.2.1 x]; simp

/-- The trivial additive character $1$ is never a smooth nontrivial unitary character. -/
theorem not_isSmoothUnitaryAddChar_one : ¬ IsSmoothUnitaryAddChar (1 : AddChar F ℂ) := by
  rintro ⟨_, _, x, hx⟩; exact hx (one_apply x)

end SmoothUnitaryAddChar

/-! ### Schwartz--Bruhat Spaces $C_c^\infty(V, E)$, Punctured and Zero-Integral Subspaces -/

section SchwartzBruhat

/-- The $\mathbb{C}$-submodule $C_c^\infty(V, E)$ of locally constant compactly supported functions
from a topological space $V$ to a complex vector space $E$. -/
def localSchwartzSubmodule (V : Type*) [TopologicalSpace V] (E : Type*) [AddCommGroup E]
    [Module ℂ E] : Submodule ℂ (V → E) where
  carrier := {f : V → E | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c _ hf ↦ ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

theorem localSchwartzSubmodule_def (V : Type*) [TopologicalSpace V] (E : Type*) [AddCommGroup E]
    [Module ℂ E] :
    (localSchwartzSubmodule V E : Set (V → E)) =
      {f : V → E | IsLocallyConstant f ∧ HasCompactSupport f} := rfl

@[simp, grind =]
theorem mem_localSchwartzSubmodule_iff {V : Type*} [TopologicalSpace V] {E : Type*}
    [AddCommGroup E] [Module ℂ E] {f : V → E} :
    f ∈ localSchwartzSubmodule V E ↔ IsLocallyConstant f ∧ HasCompactSupport f := Iff.rfl

/-- The scalar Schwartz--Bruhat space $C_c^\infty(V) = C_c^\infty(V, \mathbb{C})$ of locally
constant compactly supported complex-valued functions on $V$. -/
def localSchwartz (V : Type*) [TopologicalSpace V] : Submodule ℂ (V → ℂ) :=
  localSchwartzSubmodule V ℂ

theorem localSchwartz_def (V : Type*) [TopologicalSpace V] :
    localSchwartz V = localSchwartzSubmodule V ℂ := rfl

@[simp, grind =]
theorem mem_localSchwartz_iff {V : Type*} [TopologicalSpace V] {f : V → ℂ} :
    f ∈ localSchwartz V ↔ IsLocallyConstant f ∧ HasCompactSupport f := Iff.rfl

/-- The indicator function of a compact open set $U \subseteq V$ taking a constant value $c \in E$
belongs to $C_c^\infty(V, E)$. -/
theorem localSchwartz_indicator_isCompact_isOpen {V : Type*} [TopologicalSpace V] [T2Space V]
    {E : Type*} [AddCommGroup E] [Module ℂ E] {U : Set V} (hKc : IsCompact U) (hKo : IsOpen U)
    (c : E) :
    U.indicator (fun _ : V ↦ c) ∈ localSchwartzSubmodule V E := by
  rw [mem_localSchwartzSubmodule_iff]
  refine ⟨IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦
      by_contra fun hxU ↦ hx (Set.indicator_of_notMem hxU _)⟩
  by_cases hc : c = 0
  · rw [show (U.indicator fun _ : V ↦ c) ⁻¹' {U.indicator (fun _ : V ↦ c) x} = univ by
      ext y; simp [hc]]; exact isOpen_univ
  · by_cases hx : x ∈ U
    · rw [show (U.indicator fun _ : V ↦ c) ⁻¹' {U.indicator (fun _ : V ↦ c) x} = U by
        ext y; by_cases hy : y ∈ U <;> simp [hx, hy, Ne.symm hc]]; exact hKo
    · rw [show (U.indicator fun _ : V ↦ c) ⁻¹' {U.indicator (fun _ : V ↦ c) x} = Uᶜ by
        ext y; by_cases hy : y ∈ U <;> simp [hx, hy, hc]]; exact hKc.isClosed.isOpen_compl

/-- Composition with a homeomorphism preserves $C_c^\infty(-, E)$. -/
theorem localSchwartz_comp_homeomorph {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    {E : Type*} [AddCommGroup E] [Module ℂ E] {f : W → E}
    (hf : f ∈ localSchwartzSubmodule W E) (e : V ≃ₜ W) :
    (f ∘ e) ∈ localSchwartzSubmodule V E :=
  ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e⟩

/-- Every scalar Schwartz--Bruhat function $f \in C_c^\infty(V)$ belongs to $L^2(V, \mu)$ for any
measure $\mu$ finite on compact sets. -/
theorem localSchwartz_memLp {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    {f : V → ℂ} (hf : f ∈ localSchwartz V) : MemLp f 2 μ :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

/-- Every scalar Schwartz--Bruhat function $f \in C_c^\infty(V)$ is $\mu$-integrable for any
measure $\mu$ finite on compact sets. -/
theorem localSchwartz_integrable {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    {f : V → ℂ} (hf : f ∈ localSchwartz V) : Integrable f μ :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

/-- The punctured Schwartz--Bruhat subspace $C_c^\infty(V \setminus \{0\}) \subseteq C_c^\infty(V)$
of locally constant compactly supported functions whose topological support avoids $0$. -/
def puncturedLocalSchwartz (V : Type*) [Zero V] [TopologicalSpace V] : Submodule ℂ (V → ℂ) where
  carrier := {f : V → ℂ | f ∈ localSchwartz V ∧ (0 : V) ∉ tsupport f}
  zero_mem' := ⟨zero_mem _, by simp [tsupport_zero]⟩
  add_mem' := fun {f g} hf hg ↦ ⟨add_mem hf.1 hg.1, fun h0 ↦
    (tsupport_add f g h0).elim hf.2 hg.2⟩
  smul_mem' := fun c {f} hf ↦ ⟨(localSchwartz V).smul_mem c hf.1, fun h0 ↦
    hf.2 (tsupport_smul_subset_right (fun _ : V ↦ c) f h0)⟩

theorem puncturedLocalSchwartz_def (V : Type*) [Zero V] [TopologicalSpace V] :
    (puncturedLocalSchwartz V : Set (V → ℂ)) =
      {f : V → ℂ | f ∈ localSchwartz V ∧ (0 : V) ∉ tsupport f} := rfl

@[simp, grind =]
theorem mem_puncturedLocalSchwartz_iff {V : Type*} [Zero V] [TopologicalSpace V] {f : V → ℂ} :
    f ∈ puncturedLocalSchwartz V ↔ f ∈ localSchwartz V ∧ (0 : V) ∉ tsupport f := Iff.rfl

/-- For a locally constant function $f$, $0 \notin \mathrm{tsupport}(f)$ if and only if
$f(0) = 0$. -/
theorem notMem_tsupport_zero_iff_apply_zero {V : Type*} [Zero V] [TopologicalSpace V]
    {f : V → ℂ} (hf : IsLocallyConstant f) : (0 : V) ∉ tsupport f ↔ f 0 = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport, fun h0 ↦ notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [hf.eventually_eq 0] with x hx
  exact hx.trans h0

/-- A Schwartz--Bruhat function lies in `puncturedLocalSchwartz V` iff it vanishes at $0$. -/
theorem mem_puncturedLocalSchwartz_iff_apply_zero {V : Type*} [Zero V] [TopologicalSpace V]
    {f : V → ℂ} (hf : f ∈ localSchwartz V) :
    f ∈ puncturedLocalSchwartz V ↔ f 0 = 0 := by
  rw [mem_puncturedLocalSchwartz_iff, and_iff_right hf, notMem_tsupport_zero_iff_apply_zero hf.1]

/-- The zero-integral Schwartz--Bruhat subspace
$\mathcal{S}_0(V, \mu) = \{f \in C_c^\infty(V) \mid \int_V f \, d\mu = 0\}$. -/
def zeroIntegralLocalSchwartz (V : Type*) [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] (μ : Measure V) [IsFiniteMeasureOnCompacts μ] :
    Submodule ℂ (V → ℂ) where
  carrier := {f : V → ℂ | f ∈ localSchwartz V ∧ ∫ x, f x ∂μ = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun {f g} hf hg ↦ ⟨add_mem hf.1 hg.1, by
    change ∫ x, (f x + g x) ∂μ = 0
    rw [integral_add (localSchwartz_integrable μ hf.1) (localSchwartz_integrable μ hg.1),
      hf.2, hg.2, add_zero]⟩
  smul_mem' := fun c {f} hf ↦ ⟨(localSchwartz V).smul_mem c hf.1, by
    change ∫ x, c • f x ∂μ = 0; rw [integral_smul, hf.2, smul_zero]⟩

theorem zeroIntegralLocalSchwartz_def (V : Type*) [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] (μ : Measure V) [IsFiniteMeasureOnCompacts μ] :
    (zeroIntegralLocalSchwartz V μ : Set (V → ℂ)) =
      {f : V → ℂ | f ∈ localSchwartz V ∧ ∫ x, f x ∂μ = 0} := rfl

@[simp, grind =]
theorem mem_zeroIntegralLocalSchwartz_iff {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ] {f : V → ℂ} :
    f ∈ zeroIntegralLocalSchwartz V μ ↔ f ∈ localSchwartz V ∧ ∫ x, f x ∂μ = 0 := Iff.rfl

end SchwartzBruhat

/-! ### Local Fourier Transform and Change-of-Variables Calculus -/

section LocalFourierTransformBasic

variable {F : Type*} [CommRing F]

/-- The local-field Fourier transform on $F^d$ attached to a bilinear pairing $B$, additive
character $\psi : F \to \mathbb{C}^\times$, and measure $\mu$ on $F^d$:
$$(\mathcal{F}_{B, \psi, \mu} f)(y) = \int_{F^d} f(x)\,\psi(B(x, y))\,d\mu(x).$$ -/
noncomputable def localFourierTransform {d : ℕ} (B : LinearMap.BilinForm F (Fin d → F))
    (ψ : AddChar F ℂ) [MeasurableSpace (Fin d → F)] (μ : Measure (Fin d → F))
    (f : (Fin d → F) → ℂ) (y : Fin d → F) : ℂ :=
  ∫ x, f x * ψ (B x y) ∂μ

/-- Definitional formula for `TauCeti.localFourierTransform`. -/
theorem localFourierTransform_def {d : ℕ} (B : LinearMap.BilinForm F (Fin d → F))
    (ψ : AddChar F ℂ) [MeasurableSpace (Fin d → F)] (μ : Measure (Fin d → F))
    (f : (Fin d → F) → ℂ) (y : Fin d → F) :
    localFourierTransform B ψ μ f y = ∫ x, f x * ψ (B x y) ∂μ := rfl

/-- Evaluating `localFourierTransform` at $y = 0$ yields the total integral $\int_{F^d} f\,d\mu$. -/
@[simp, grind =]
theorem localFourierTransform_zero {d : ℕ} (B : LinearMap.BilinForm F (Fin d → F))
    (ψ : AddChar F ℂ) [MeasurableSpace (Fin d → F)] (μ : Measure (Fin d → F))
    (f : (Fin d → F) → ℂ) :
    localFourierTransform B ψ μ f 0 = ∫ x, f x ∂μ := by
  simp [localFourierTransform]

/-- Complex-scalar homogeneity of `localFourierTransform`. -/
theorem localFourierTransform_smul {d : ℕ} [MeasurableSpace (Fin d → F)]
    (B : LinearMap.BilinForm F (Fin d → F)) (ψ : AddChar F ℂ)
    (μ : Measure (Fin d → F)) (c : ℂ) (f : (Fin d → F) → ℂ) :
    localFourierTransform B ψ μ (c • f) = c • localFourierTransform B ψ μ f := by
  ext y
  simp only [localFourierTransform, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

end LocalFourierTransformBasic

section LocalFourierTransformAdd

variable {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]

private lemma continuous_bilinForm_apply_right {d : ℕ} (B : LinearMap.BilinForm F (Fin d → F))
    (y : Fin d → F) : Continuous (fun x : Fin d → F ↦ B x y) := by
  have hrep : (fun x : Fin d → F ↦ B x y) =
      fun x ↦ ∑ i : Fin d, x i * B (Pi.single i 1) y := by
    ext x
    conv_lhs => rw [show x = ∑ i : Fin d, x i • Pi.single i (1 : F) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [_root_.map_sum, smul_eq_mul]
  rw [hrep]; fun_prop

private lemma integrable_mul_addChar_of_mem_localSchwartz {d : ℕ}
    [MeasurableSpace (Fin d → F)] [OpensMeasurableSpace (Fin d → F)]
    (B : LinearMap.BilinForm F (Fin d → F)) {ψ : AddChar F ℂ} (hψ : Continuous ψ)
    (μ : Measure (Fin d → F)) [IsFiniteMeasureOnCompacts μ]
    {f : (Fin d → F) → ℂ} (hf : f ∈ localSchwartz (Fin d → F)) (y : Fin d → F) :
    Integrable (fun x ↦ f x * ψ (B x y)) μ :=
  (hf.1.continuous.mul
    (hψ.comp (continuous_bilinForm_apply_right B y))).integrable_of_hasCompactSupport
    hf.2.mul_right

/-- Additivity of `localFourierTransform` on $C_c^\infty(F^d)$. -/
theorem localFourierTransform_add {d : ℕ} [MeasurableSpace (Fin d → F)]
    [OpensMeasurableSpace (Fin d → F)]
    (B : LinearMap.BilinForm F (Fin d → F)) {ψ : AddChar F ℂ} (hψ : Continuous ψ)
    (μ : Measure (Fin d → F)) [IsFiniteMeasureOnCompacts μ]
    {f g : (Fin d → F) → ℂ} (hf : f ∈ localSchwartz (Fin d → F))
    (hg : g ∈ localSchwartz (Fin d → F)) :
    localFourierTransform B ψ μ (f + g) =
      localFourierTransform B ψ μ f + localFourierTransform B ψ μ g := by
  ext y
  simp only [localFourierTransform, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_addChar_of_mem_localSchwartz B hψ μ hf y)
    (integrable_mul_addChar_of_mem_localSchwartz B hψ μ hg y)

end LocalFourierTransformAdd

section LocalFourierTransformChangeOfVars

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma map_mulVec_addHaar_local {d : ℕ} [MeasurableSpace (Fin d → F)]
    [BorelSpace (Fin d → F)] (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure]
    (h : GL (Fin d) F) :
    μ.map h.val.mulVec = ((normalizedAbsoluteValue F (h.det : F) : ℝ≥0)⁻¹ : ℝ≥0) • μ := by
  have : ContinuousConstSMul (GL (Fin d) F) (Fin d → F) :=
    ⟨fun g ↦ by
      simpa only [Units.smul_def, Matrix.smul_eq_mulVec] using
        (continuous_const.matrix_mulVec continuous_id : Continuous (fun x : Fin d → F ↦
          g.val.mulVec x))⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hB0 : μ (integerBox F (Fin d)) ≠ 0 :=
    isOpen_integerBox.measure_ne_zero μ ⟨0, mem_integerBox.mpr fun _ ↦ zero_mem _⟩
  have hBtop : μ (integerBox F (Fin d)) ≠ ∞ := isCompact_integerBox.measure_lt_top.ne
  have hint (A : Matrix (Fin d) (Fin d) 𝒪[F]) (hA0 : A.det ≠ 0) :
      ∀ (hAne : (A.map (algebraMap 𝒪[F] F)).det ≠ 0),
        distribHaarChar (Fin d → F) (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hAne) =
          (normalizedAbsoluteValue F (A.det : F) : ℝ≥0) := by
    intro hAne
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hA0 hϖ
    let g : GL (Fin d) F := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hAne
    have habs : normalizedAbsoluteValue F (A.det : F) = ((Nat.card 𝓀[F] : ℚ≥0) ^ m)⁻¹ := by
      obtain ⟨u, hu⟩ := hm
      have hu' := congrArg (fun x : 𝒪[F] ↦ normalizedAbsoluteValue F (x : F)) hu
      simpa [map_mul, map_pow, normalizedAbsoluteValue_coe_unit,
        normalizedAbsoluteValue_irreducible hϖ, inv_pow] using hu'
    have hgB : g • integerBox F (Fin d) =
        (A.map (algebraMap 𝒪[F] F)).mulVec '' integerBox F (Fin d) := by
      rw [← Set.image_smul]; rfl
    have himg : μ (g • integerBox F (Fin d)) =
        ((normalizedAbsoluteValue F (A.det : F) : ℝ≥0) : ℝ≥0∞) * μ (integerBox F (Fin d)) := by
      rw [hgB, Measure.measure_image_mulVec_integerBox μ hϖ hm, habs]
      congr 1
      have hq0 : (Nat.card 𝓀[F] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_natCast, ENNReal.coe_inv (pow_ne_zero m hq0),
        ENNReal.coe_pow, ENNReal.coe_natCast, one_div]
    exact distribHaarChar_eq_of_measure_smul_eq_mul hB0 hBtop himg
  choose k hk using fun p : Fin d × Fin d ↦
    (exists_mem_scaledIntegerBox (K := F) (ι := Fin 1) hϖ (fun _ ↦ h.val p.1 p.2)).imp
      fun k hk ↦ mem_scaledIntegerBox.mp hk 0
  let n : ℕ := Finset.univ.sup k
  have hn (i j : Fin d) : (ϖ : F) ^ n * h.val i j ∈ 𝒪[F] := by
    dsimp only [n]
    rw [← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ (i, j))), pow_add, mul_assoc]
    exact mul_mem (pow_mem ϖ.property _) (hk (i, j))
  let D : Matrix (Fin d) (Fin d) 𝒪[F] := Matrix.diagonal fun _ ↦ ϖ ^ n
  let A : Matrix (Fin d) (Fin d) 𝒪[F] := Matrix.of fun i j ↦ ⟨(ϖ : F) ^ n * h.val i j, hn i j⟩
  have hDdet : D.det = ϖ ^ (d * n) := by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      mul_comm]
  have hD0 : D.det ≠ 0 := by rw [hDdet]; exact pow_ne_zero _ hϖ.ne_zero
  have hDdet_map : (D.map (algebraMap 𝒪[F] F)).det = (D.det : F) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Algebra.algebraMap_ofSubsemiring_apply]
  have hDne : (D.map (algebraMap 𝒪[F] F)).det ≠ 0 := by
    rw [hDdet_map]; exact fun h0 ↦ hD0 (Subtype.ext h0)
  have hAmap : A.map (algebraMap 𝒪[F] F) = D.map (algebraMap 𝒪[F] F) * h.val := by
    ext i j
    simp [A, D, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul,
      Algebra.algebraMap_ofSubsemiring_apply]
  have hAdet_map : (A.map (algebraMap 𝒪[F] F)).det = (A.det : F) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Algebra.algebraMap_ofSubsemiring_apply]
  have hAne : (A.map (algebraMap 𝒪[F] F)).det ≠ 0 := by
    rw [hAmap, Matrix.det_mul]
    exact mul_ne_zero hDne (h.det : Fˣ).ne_zero
  have hA0 : A.det ≠ 0 := fun h0 ↦ hAne (by rw [hAdet_map, h0, ZeroMemClass.coe_zero])
  let gD : GL (Fin d) F := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hDne
  let gA : GL (Fin d) F := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hAne
  have hgA : gA = gD * h := Units.ext (by simp [gA, gD, hAmap])
  have hchar : distribHaarChar (Fin d → F) h = (normalizedAbsoluteValue F (h.det : F) : ℝ≥0) := by
    have hmul : distribHaarChar (Fin d → F) gD * distribHaarChar (Fin d → F) h =
        distribHaarChar (Fin d → F) gD * (normalizedAbsoluteValue F (h.det : F) : ℝ≥0) := by
      rw [← map_mul, ← hgA, hint A hA0 hAne, hint D hD0 hDne, ← NNRat.cast_mul, ← map_mul]
      congr 2
      rw [← hAdet_map, hAmap, Matrix.det_mul, hDdet_map]; rfl
    exact mul_left_cancel₀ distribHaarChar_pos.ne' hmul
  have hcont : Continuous (fun x : Fin d → F ↦ h.val.mulVec x) :=
    continuous_const.matrix_mulVec continuous_id
  ext s hs
  have hpre : h.val.mulVec ⁻¹' s = h⁻¹ • s := by
    ext x; simp only [mem_preimage, mem_smul_set, Units.smul_def, Matrix.smul_eq_mulVec]
    refine ⟨fun hx ↦ ⟨h.val.mulVec x, hx, ?_⟩, fun ⟨y, hy, hx⟩ ↦ hx ▸ ?_⟩
    · rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    · rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  rw [Measure.map_apply hcont.measurable hs, hpre, ← distribHaarChar_mul μ h⁻¹ s, map_inv, hchar,
    _root_.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- **Dilation law for the local Fourier transform:** scaling the argument by $t \in F^\times$
scales the Fourier transform by $|t|_F^{-d}$ and dilates the frequency variable by $t^{-1}$. -/
theorem localFourierTransform_dilate {d : ℕ} [MeasurableSpace (Fin d → F)]
    [BorelSpace (Fin d → F)] (B : LinearMap.BilinForm F (Fin d → F)) (ψ : AddChar F ℂ)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure]
    (f : (Fin d → F) → ℂ) (t : Fˣ) (y : Fin d → F) :
    localFourierTransform B ψ μ (fun x ↦ f ((t : F) • x)) y =
      ((normalizedAbsoluteValue F t : ℝ)⁻¹ ^ d : ℂ) *
        localFourierTransform B ψ μ f (((t⁻¹ : Fˣ) : F) • y) := by
  let e : (Fin d → F) ≃ₜ (Fin d → F) := Homeomorph.smulOfNeZero (t : F) t.ne_zero
  have hB (x : Fin d → F) : B x y = B ((t : F) • x) (((t⁻¹ : Fˣ) : F) • y) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have h1 : localFourierTransform B ψ μ (fun x ↦ f ((t : F) • x)) y =
      ∫ x, f (e.toMeasurableEquiv x) *
        ψ (B (e.toMeasurableEquiv x) (((t⁻¹ : Fˣ) : F) • y)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hB x]; rfl)
  rw [h1, ← integral_map_equiv e.toMeasurableEquiv
    (fun u ↦ f u * ψ (B u (((t⁻¹ : Fˣ) : F) • y)))]
  have hdet_diag : (Matrix.diagonal fun _ : Fin d ↦ (t : F)).det = (t : F) ^ d := by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let g : GL (Fin d) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun _ : Fin d ↦ (t : F))
      (by rw [hdet_diag]; exact pow_ne_zero d t.ne_zero)
  have hsmul_eq : (e.toMeasurableEquiv : (Fin d → F) → (Fin d → F)) = g.val.mulVec := by
    ext x i; simp [e, g, Matrix.mulVec_diagonal]
  have hmap : μ.map e.toMeasurableEquiv =
      ((normalizedAbsoluteValue F t : ℝ≥0) ^ d)⁻¹ • μ := by
    rw [hsmul_eq, map_mulVec_addHaar_local μ g]
    have hgdet : (g.det : F) = (t : F) ^ d := hdet_diag
    rw [hgdet, map_pow, NNRat.cast_pow]
  rw [hmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have hcoeff : (((((normalizedAbsoluteValue F t : ℝ≥0) ^ d)⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      ((normalizedAbsoluteValue F t : ℝ)⁻¹ ^ d : ℂ) := by
    simp only [NNRat.cast_def]; push_cast; rw [inv_pow]
  rw [hcoeff]; rfl

/-- **Volume-preserving affine equivariance for the local Fourier transform:** for
$h \in \mathrm{GL}_d(F)$ with $|\det h|_F = 1$, $b \in F^d$, and any map $h' : F^d \to F^d$
satisfying $B(h^{-1} u, y) = B(u, h' y)$ for all $u, y \in F^d$,
$$\mathcal{F}_{B, \psi, \mu}(x \mapsto f(h x + b))(y)
  = \psi\bigl(-B(h^{-1} b, y)\bigr)\,(\mathcal{F}_{B, \psi, \mu} f)(h' y).$$ -/
theorem localFourierTransform_mulVec_add {d : ℕ} [MeasurableSpace (Fin d → F)]
    [BorelSpace (Fin d → F)] (B : LinearMap.BilinForm F (Fin d → F)) (ψ : AddChar F ℂ)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] (f : (Fin d → F) → ℂ) (h : GL (Fin d) F)
    (hdet : normalizedAbsoluteValue F (h.det : F) = 1)
    (b : Fin d → F) (h' : (Fin d → F) → (Fin d → F))
    (hh' : ∀ u y : Fin d → F, B (h.val⁻¹.mulVec u) y = B u (h' y)) (y : Fin d → F) :
    localFourierTransform B ψ μ (fun x ↦ f (h.val.mulVec x + b)) y =
      ψ (-B (h.val⁻¹.mulVec b) y) * localFourierTransform B ψ μ f (h' y) := by
  have hdet_u : IsUnit h.val.det := isUnit_iff_ne_zero.mpr (h.det : Fˣ).ne_zero
  let e : (Fin d → F) ≃ₜ (Fin d → F) :=
    { toFun := fun x ↦ h.val.mulVec x + b
      invFun := fun u ↦ h.val⁻¹.mulVec (u - b)
      left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u]
      right_inv := fun u ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u]
      continuous_toFun := (continuous_const.matrix_mulVec continuous_id).add continuous_const
      continuous_invFun := continuous_const.matrix_mulVec (continuous_id.sub continuous_const) }
  have he_map : μ.map e = μ := by
    have hm1 : Measurable (fun v : Fin d → F ↦ v + b) :=
      (continuous_id.add continuous_const).measurable
    have hm2 : Measurable (fun x : Fin d → F ↦ h.val.mulVec x) :=
      (continuous_const.matrix_mulVec continuous_id).measurable
    have hmap_h : μ.map h.val.mulVec = μ := by
      rw [map_mulVec_addHaar_local μ h, hdet, NNRat.cast_one, inv_one, one_smul]
    rw [show (e : (Fin d → F) → (Fin d → F)) = (fun v ↦ v + b) ∘ (fun x ↦ h.val.mulVec x) from rfl,
      ← Measure.map_map hm1 hm2, hmap_h, map_add_right_eq_self]
  have h1 : localFourierTransform B ψ μ (fun x ↦ f (h.val.mulVec x + b)) y =
      ∫ x, f (e.toMeasurableEquiv x) * ψ (B (e.symm (e.toMeasurableEquiv x)) y) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      change f (e x) * ψ (B x y) = f (e x) * ψ (B (e.symm (e x)) y)
      rw [e.symm_apply_apply])
  rw [h1, ← integral_map_equiv e.toMeasurableEquiv (fun u ↦ f u * ψ (B (e.symm u) y))]
  change ∫ u, f u * ψ (B (h.val⁻¹.mulVec (u - b)) y) ∂(μ.map e) = _
  rw [he_map]
  have hsplit (u : Fin d → F) : f u * ψ (B (h.val⁻¹.mulVec (u - b)) y) =
      ψ (-B (h.val⁻¹.mulVec b) y) * (f u * ψ (B u (h' y))) := by
    rw [Matrix.mulVec_sub, map_sub, LinearMap.sub_apply, sub_eq_add_neg,
      AddChar.map_add_eq_mul, hh' u y]; ring
  simp_rw [hsplit]; rw [integral_const_mul]; rfl

end LocalFourierTransformChangeOfVars

/-! ### Conductors and Compact Open Fractional Lattices -/

section ConductorAndLattices

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma not_forall_pow_sub_one_norm_lt_half {z : ℂ} (hz : z ≠ 1)
    (h : ∀ n : ℕ, ‖z ^ (2 ^ n) - 1‖ < 1 / 2) : False := by
  have hstep (n : ℕ) : (3 / 2 : ℝ) * ‖z ^ (2 ^ n) - 1‖ ≤ ‖z ^ (2 ^ (n + 1)) - 1‖ := by
    set w := z ^ (2 ^ n)
    have hsq : z ^ (2 ^ (n + 1)) - 1 = (w + 1) * (w - 1) := by
      rw [show z ^ (2 ^ (n + 1)) = w ^ 2 by rw [pow_succ, pow_mul]]; ring
    have htri : (2 : ℝ) ≤ ‖w + 1‖ + ‖w - 1‖ := by
      rw [← norm_sub_rev 1 w]
      calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
        _ = ‖(w + 1) + (1 - w)‖ := by ring_nf
        _ ≤ ‖w + 1‖ + ‖1 - w‖ := norm_add_le _ _
    rw [hsq, norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [h n]) (norm_nonneg _)
  have hind (n : ℕ) : ((3 / 2 : ℝ) ^ n) * ‖z - 1‖ ≤ ‖z ^ (2 ^ n) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc ((3 / 2 : ℝ) ^ (n + 1)) * ‖z - 1‖
        _ = (3 / 2 : ℝ) * (((3 / 2 : ℝ) ^ n) * ‖z - 1‖) := by ring
        _ ≤ (3 / 2 : ℝ) * ‖z ^ (2 ^ n) - 1‖ := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ‖z ^ (2 ^ (n + 1)) - 1‖ := hstep n
  have htend : Tendsto (fun n : ℕ ↦ ((3 / 2 : ℝ) ^ n) * ‖z - 1‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const
      (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (1 / 2 : ℝ)).exists
  linarith [hind n, h n]

private lemma exists_valuationBall_subset_of_mem_nhds_zero {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ n : ℤ, valuationBall F n ⊆ U := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero F).mem_iff.mp hU
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation F) hϖ) γ
  refine ⟨k, fun x hx ↦ hγ ?_⟩
  rw [← image_maximalIdeal_pow_eq_valuationBall k] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact ((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation F) k).le hy).trans_lt hk

/-- Every smooth nontrivial unitary additive character $\psi : F \to \mathbb{C}^\times$ on a
nonarchimedean local field $F$ admits an exact integer conductor $c \in \mathbb{Z}$ such that
$\psi$ is trivial on `valuationBall F c` and nontrivial on `valuationBall F (c - 1)`. -/
theorem IsSmoothUnitaryAddChar.exists_conductor {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ c : ℤ, (∀ x ∈ valuationBall F c, ψ x = 1) ∧
      ∃ x₀ ∈ valuationBall F (c - 1), ψ x₀ ≠ 1 := by
  have hpre : ψ ⁻¹' Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (0 : F) := by
    refine hψ.1.continuousAt.preimage_mem_nhds ?_
    rw [AddChar.map_zero_eq_one]; exact Metric.ball_mem_nhds 1 (by norm_num)
  obtain ⟨m₀, hm₀⟩ := exists_valuationBall_subset_of_mem_nhds_zero hpre
  have hm₀_triv (x : F) (hx : x ∈ valuationBall F m₀) : ψ x = 1 := by
    by_contra hx1
    refine not_forall_pow_sub_one_norm_lt_half hx1 fun k ↦ ?_
    have hkx : ((2 ^ k : ℕ) • x) ∈ valuationBall F m₀ := by
      rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx
      rw [nsmul_eq_mul, mem_valuationBall_iff_normalizedAbsoluteValue_le, map_mul]
      exact (mul_le_of_le_one_left ((normalizedAbsoluteValue F).nonneg x)
        ((mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (natCast_mem 𝒪[F] (2 ^ k)))).trans hx
    have hball : ψ ((2 ^ k : ℕ) • x) ∈ Metric.ball (1 : ℂ) (1 / 2) := hm₀ hkx
    rwa [AddChar.map_nsmul_eq_pow, Metric.mem_ball, dist_eq_norm] at hball
  obtain ⟨x_ne, hx_ne⟩ := hψ.2.2
  have hx_not_zero : x_ne ≠ 0 := fun h0 ↦ hx_ne (h0 ▸ AddChar.map_zero_eq_one ψ)
  set v_ne : ℤ := (normalizedValuation F (Units.mk0 x_ne hx_not_zero)).toAdd
  have hx_mem_v : x_ne ∈ valuationBall F v_ne := by
    rw [mem_valuationBall_iff]; right
    have hc := normalizedValuationWithZero_coe (Units.mk0 x_ne hx_not_zero)
    rw [Units.val_mk0] at hc
    rw [hc, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  let P : ℕ → Prop := fun k ↦ ∃ y ∈ valuationBall F (m₀ - (k : ℤ)), ψ y ≠ 1
  have hP_ex : ∃ k : ℕ, P k :=
    ⟨(m₀ - v_ne).toNat, x_ne, hx_mem_v.imp id
      (WithZero.exp_le_exp.mpr (by omega : m₀ - ((m₀ - v_ne).toNat : ℤ) ≤ v_ne)).trans, hx_ne⟩
  classical
  let k₀ : ℕ := Nat.find hP_ex
  have hk₀_spec : P k₀ := Nat.find_spec hP_ex
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    rcases (show k₀ = 0 by omega) ▸ hk₀_spec with ⟨y, hy, hy_ne⟩
    simp only [Nat.cast_zero, sub_zero] at hy
    exact hy_ne (hm₀_triv y hy)
  have hk₀_prev : ¬ P (k₀ - 1) := Nat.find_min hP_ex (Nat.sub_lt hk₀_pos zero_lt_one)
  refine ⟨m₀ - ((k₀ - 1 : ℕ) : ℤ), fun x hx ↦ by_contra fun hx1 ↦ hk₀_prev ⟨x, hx, hx1⟩, ?_⟩
  rwa [show m₀ - ((k₀ - 1 : ℕ) : ℤ) - 1 = m₀ - (k₀ : ℤ) by omega]

/-- Ultrametric closure of `valuationBall F n` under addition. -/
theorem add_mem_valuationBall {n : ℤ} {x y : F}
    (hx : x ∈ valuationBall F n) (hy : y ∈ valuationBall F n) :
    x + y ∈ valuationBall F n := by
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx hy ⊢
  exact (isNonarchimedean_normalizedAbsoluteValue x y).trans (max_le hx hy)

/-- Closure of `valuationBall F n` under negation. -/
theorem neg_mem_valuationBall {n : ℤ} {x : F} (hx : x ∈ valuationBall F n) :
    -x ∈ valuationBall F n := by
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx ⊢
  rw [neg_eq_neg_one_mul, map_mul]
  exact (mul_le_of_le_one_left ((normalizedAbsoluteValue F).nonneg x)
    ((mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (neg_mem (one_mem 𝒪[F])))).trans hx

/-- Multiplicative grading `valuationBall F m * valuationBall F n ⊆ valuationBall F (m + n)`. -/
theorem mul_mem_valuationBall {m n : ℤ} {x y : F}
    (hx : x ∈ valuationBall F m) (hy : y ∈ valuationBall F n) :
    x * y ∈ valuationBall F (m + n) := by
  have hq : (Nat.card 𝓀[F] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx hy ⊢
  rw [map_mul, neg_add, zpow_add₀ hq]
  exact mul_le_mul hx hy ((normalizedAbsoluteValue F).nonneg y)
    (((normalizedAbsoluteValue F).nonneg x).trans hx)

variable (F) in
/-- The fractional valuation ball $\varpi^n \mathcal{O}_F$ as an additive subgroup of $F$. -/
def valuationBallAddSubgroup (n : ℤ) : AddSubgroup F where
  carrier := valuationBall F n
  zero_mem' := zero_mem_valuationBall n
  add_mem' := add_mem_valuationBall
  neg_mem' := neg_mem_valuationBall

theorem valuationBallAddSubgroup_def (n : ℤ) :
    (valuationBallAddSubgroup F n : Set F) = valuationBall F n := rfl

@[simp, grind =]
theorem mem_valuationBallAddSubgroup_iff {n : ℤ} {x : F} :
    x ∈ valuationBallAddSubgroup F n ↔ x ∈ valuationBall F n := Iff.rfl

variable (F) in
/-- The compact open coordinate lattice $(\varpi^n \mathcal{O}_F)^d$ as an additive subgroup of
$F^d = (\mathrm{Fin}\,d \to F)$. -/
def localLatticeBox (d : ℕ) (n : ℤ) : AddSubgroup (Fin d → F) :=
  AddSubgroup.pi univ fun _ ↦ valuationBallAddSubgroup F n

theorem localLatticeBox_def (d : ℕ) (n : ℤ) :
    localLatticeBox F d n = AddSubgroup.pi univ fun _ ↦ valuationBallAddSubgroup F n := rfl

@[simp, grind =]
theorem mem_localLatticeBox_iff {d : ℕ} {n : ℤ} {x : Fin d → F} :
    x ∈ localLatticeBox F d n ↔ ∀ i : Fin d, x i ∈ valuationBall F n := by
  simp [localLatticeBox, AddSubgroup.mem_pi]

/-- Scaling description `(localLatticeBox F d n : Set (Fin d → F)) = ϖ^n • integerBox F (Fin d)`
for any uniformizer `ϖ` of normalized valuation `1`. -/
theorem coe_localLatticeBox_eq_smul_integerBox {d : ℕ} {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (n : ℤ) :
    (localLatticeBox F d n : Set (Fin d → F)) =
      ((ϖ ^ n : Fˣ) : F) • integerBox F (Fin d) := by
  ext x
  simp only [SetLike.mem_coe, mem_localLatticeBox_iff, valuationBall_eq_smul_integer hϖ n,
    mem_smul_set, mem_integerBox]
  refine ⟨fun hx ↦ ⟨fun i ↦ ((ϖ ^ (-n) : Fˣ) : F) * x i, fun i ↦ ?_, funext fun i ↦ ?_⟩,
    fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ ⟨y i, hy i, rfl⟩⟩
  · dsimp only; rcases hx i with ⟨y, hy, hxy⟩
    rwa [← hxy, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

/-- Every `localLatticeBox F d n` is open in $F^d$. -/
theorem isOpen_localLatticeBox (d : ℕ) (n : ℤ) :
    IsOpen (localLatticeBox F d n : Set (Fin d → F)) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  rw [coe_localLatticeBox_eq_smul_integerBox hϖ n]
  exact isOpen_integerBox.smul₀ ((ϖ ^ n : Fˣ).ne_zero)

/-- Every `localLatticeBox F d n` is compact in $F^d$. -/
theorem isCompact_localLatticeBox (d : ℕ) (n : ℤ) :
    IsCompact (localLatticeBox F d n : Set (Fin d → F)) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  rw [coe_localLatticeBox_eq_smul_integerBox hϖ n]
  exact isCompact_integerBox.image (continuous_const_smul _)

/-- Antitonicity of `localLatticeBox F d` in the valuation exponent `n : ℤ`. -/
theorem localLatticeBox_antitone (d : ℕ) : Antitone (localLatticeBox F d) :=
  fun _ _ hmn _ hx ↦ mem_localLatticeBox_iff.mpr fun i ↦
    (mem_localLatticeBox_iff.mp hx i).imp id (WithZero.exp_le_exp.mpr hmn).trans

/-- Exhaustion of $F^d$ by the fractional lattices `localLatticeBox F d n`. -/
theorem exists_mem_localLatticeBox {d : ℕ} (x : Fin d → F) :
    ∃ n : ℤ, x ∈ localLatticeBox F d n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨k, hk⟩ := exists_mem_scaledIntegerBox hϖ x
  set π : Fˣ := Units.mk0 (ϖ : F) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
  refine ⟨-(k : ℤ), ?_⟩
  rw [← SetLike.mem_coe, coe_localLatticeBox_eq_smul_integerBox
    (normalizedValuation_irreducible hϖ : normalizedValuation F π = .ofAdd 1) (-(k : ℤ)),
    mem_smul_set]
  refine ⟨((π ^ k : Fˣ) : F) • x, mem_integerBox.mpr fun i ↦ ?_, ?_⟩
  · simpa [π] using mem_scaledIntegerBox.mp hk i
  · rw [smul_smul, ← Units.val_mul, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]

/-- The compact open lattices `localLatticeBox F d n` form a neighborhood basis of $0 \in F^d$. -/
theorem exists_localLatticeBox_subset_of_mem_nhds_zero {d : ℕ} {U : Set (Fin d → F)}
    (hU : U ∈ 𝓝 (0 : Fin d → F)) :
    ∃ n : ℤ, (localLatticeBox F d n : Set (Fin d → F)) ⊆ U := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun x _ ↦ Subsingleton.elim x 0 ▸ mem_of_mem_nhds hU⟩
  · rw [nhds_pi, Filter.mem_pi'] at hU
    rcases hU with ⟨I, t, ht, hsub⟩
    choose n hn using fun i : Fin d ↦ exists_valuationBall_subset_of_mem_nhds_zero (ht i)
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne n, fun x hx ↦ hsub fun i _ ↦ hn i ?_⟩
    exact mem_localLatticeBox_iff.mp
      (localLatticeBox_antitone d (Finset.le_sup' n (Finset.mem_univ i)) hx) i

/-- Real Haar volume of `localLatticeBox F d n` for an additive Haar measure normalized to `1` on
`integerBox F (Fin d)`. -/
theorem measureReal_addHaar_localLatticeBox_eq {d : ℕ}
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    {μ₀ : Measure (Fin d → F)} [μ₀.IsAddHaarMeasure]
    (hμ₀_box : μ₀ (integerBox F (Fin d)) = 1) (n : ℤ) :
    μ₀.real (localLatticeBox F d n : Set (Fin d → F)) =
      ((Nat.card 𝓀[F] : ℝ) ^ (-n : ℤ)) ^ d := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  have hdil := localFourierTransform_dilate (0 : LinearMap.BilinForm F (Fin d → F))
    (1 : AddChar F ℂ) μ₀ ((integerBox F (Fin d)).indicator fun _ ↦ (1 : ℂ)) (ϖ ^ (-n)) 0
  simp only [smul_zero, localFourierTransform_zero] at hdil
  have hind_eq : (fun x : Fin d → F ↦
      (integerBox F (Fin d)).indicator (fun _ ↦ (1 : ℂ)) (((ϖ ^ (-n) : Fˣ) : F) • x)) =
      (localLatticeBox F d n : Set (Fin d → F)).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x; rw [coe_localLatticeBox_eq_smul_integerBox hϖ n]
    have hmem : (((ϖ ^ (-n) : Fˣ) : F) • x) ∈ integerBox F (Fin d) ↔
        x ∈ ((ϖ ^ n : Fˣ) : F) • integerBox F (Fin d) := by
      simp only [mem_smul_set]
      exact ⟨fun hx ↦ ⟨((ϖ ^ (-n) : Fˣ) : F) • x, hx, by
          rw [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
            one_smul]⟩,
        fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by
          rwa [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
            one_smul]⟩
    by_cases hx : (((ϖ ^ (-n) : Fˣ) : F) • x) ∈ integerBox F (Fin d)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [hind_eq, integral_indicator_const _ (isOpen_localLatticeBox d n).measurableSet,
    integral_indicator_const _ isOpen_integerBox.measurableSet,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one,
    show μ₀.real (integerBox F (Fin d)) = 1 by rw [Measure.real, hμ₀_box, ENNReal.toReal_one],
    Complex.ofReal_one, mul_one] at hdil
  have hval : (normalizedAbsoluteValue F ((ϖ ^ (-n) : Fˣ) : F) : ℝ)⁻¹ =
      (Nat.card 𝓀[F] : ℝ) ^ (-n : ℤ) := by
    rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
      toAdd_ofAdd, neg_neg]; push_cast; rw [← zpow_neg]
  rw [hval] at hdil; exact_mod_cast hdil

/-- Every compact subset $K \subseteq F^d$ is covered by finitely many pairwise disjoint cosets of
`localLatticeBox F d n`, each meeting $K$. -/
theorem exists_coset_representatives_localLatticeBox {d : ℕ}
    {K : Set (Fin d → F)} (hK : IsCompact K) (n : ℤ) :
    ∃ s : Finset (Fin d → F),
      (∀ a ∈ s, ∃ x ∈ K, x - a ∈ localLatticeBox F d n) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ (localLatticeBox F d n : Set (Fin d → F)))
          (b +ᵥ (localLatticeBox F d n : Set (Fin d → F)))) ∧
      ∀ x ∈ K, ∃ a ∈ s, x ∈ a +ᵥ (localLatticeBox F d n : Set (Fin d → F)) := by
  classical
  let q : (Fin d → F) → (Fin d → F) ⧸ localLatticeBox F d n := QuotientAddGroup.mk
  have hdisc : DiscreteTopology ((Fin d → F) ⧸ localLatticeBox F d n) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' (localLatticeBox F d n : Set (Fin d → F)) =
        {(0 : (Fin d → F) ⧸ localLatticeBox F d n)} := by
      ext y; simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, (localLatticeBox F d n).zero_mem, rfl⟩⟩
    rw [← himg]; exact QuotientAddGroup.isOpenMap_coe _ (isOpen_localLatticeBox d n)
  have hfin_q : (q '' K).Finite := (hK.image continuous_quotient_mk').finite_of_discrete
  have hrep : ∀ c : (Fin d → F) ⧸ localLatticeBox F d n, ∃ a : Fin d → F, q a = c :=
    Quotient.exists_rep
  choose rep hrep_spec using hrep
  refine ⟨hfin_q.toFinset.image rep, fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_, fun x hxK ↦ ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
    rcases hfin_q.mem_toFinset.mp hc with ⟨x, hxK, hqx⟩
    exact ⟨x, hxK, by
      simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq.mp ((hrep_spec c).trans hqx.symm)⟩
  · rw [Set.disjoint_left]; intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
    rcases hxa with ⟨ua, hua, rfl⟩; rcases hxb with ⟨ub, hub, heq⟩
    dsimp only at heq; rw [vadd_eq_add, vadd_eq_add] at heq
    have h1 : -rep ca + rep cb = ua - ub := by
      calc -rep ca + rep cb = (rep cb + ub) - rep ca - ub := by abel
        _ = (rep ca + ua) - rep ca - ub := by rw [heq]
        _ = ua - ub := by abel
    have hq_eq : q (rep ca) = q (rep cb) :=
      QuotientAddGroup.eq.mpr (h1 ▸ (localLatticeBox F d n).sub_mem hua hub)
    rw [hrep_spec ca, hrep_spec cb] at hq_eq; exact hab (congrArg rep hq_eq)
  · have hqx : q x ∈ hfin_q.toFinset := hfin_q.mem_toFinset.mpr ⟨x, hxK, rfl⟩
    refine ⟨rep (q x), Finset.mem_image_of_mem rep hqx, -rep (q x) + x,
      QuotientAddGroup.eq.mp (hrep_spec (q x)), ?_⟩
    dsimp only; rw [vadd_eq_add]; abel

end ConductorAndLattices

/-! ### Unconditional Base Case (under standard Lean axioms) and Hypothesis-Sharpness
  Counterexamples
-/

section StandardAxiomsWitnesses

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Unconditional base case under standard Lean axioms $d = 0$:** on $F^0 = (\mathrm{Fin}\,0 \to
F)$ with counting
measure, `localFourierTransform B ψ Measure.count` is the identity on $C_c^\infty(F^0)$ and
satisfies exact inversion and Plancherel isometry under standard Lean axioms. -/
theorem localFourierTransform_fin_zero_inversion_plancherel
    [MeasurableSpace (Fin 0 → F)] [BorelSpace (Fin 0 → F)]
    (B : LinearMap.BilinForm F (Fin 0 → F)) (ψ : AddChar F ℂ) (f : (Fin 0 → F) → ℂ) :
    localFourierTransform B ψ Measure.count f = f ∧
      localFourierTransform (-B.flip) ψ Measure.count
        (localFourierTransform B ψ Measure.count f) = f ∧
      ∫ y, ‖localFourierTransform B ψ Measure.count f y‖ ^ 2 ∂Measure.count =
        ∫ x, ‖f x‖ ^ 2 ∂Measure.count := by
  have hint (g : (Fin 0 → F) → ℂ) : ∫ x, g x ∂Measure.count = g 0 := by
    have hfin : IsFiniteMeasure (Measure.count : Measure (Fin 0 → F)) := ⟨by simp⟩
    rw [integral_fintype (μ := Measure.count) Integrable.of_finite]
    simp only [Measure.real, Finset.univ_unique, Finset.sum_singleton]
    have hmeas := (isClosed_singleton (x := (default : Fin 0 → F))).measurableSet
    rw [show (Measure.count ({default} : Set (Fin 0 → F))).toReal = 1 by
      simp [Measure.count_apply hmeas], one_smul]
    exact congrArg g (Subsingleton.elim _ _)
  have hid (B' : LinearMap.BilinForm F (Fin 0 → F)) (g : (Fin 0 → F) → ℂ) :
      localFourierTransform B' ψ Measure.count g = g := by
    ext y; rw [Subsingleton.elim y 0, localFourierTransform_zero, hint g]
  exact ⟨hid B f, by rw [hid B f, hid (-B.flip) f], by rw [hid B f]⟩

private lemma exists_notMem_integerBox_fin_one : ∃ a : Fin 1 → F, a ∉ integerBox F (Fin 1) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  refine ⟨fun _ ↦ ((ϖ⁻¹ : Fˣ) : F), fun ha ↦ ?_⟩
  have hle := (mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (mem_integerBox.mp ha 0)
  rw [Units.val_inv_eq_inv_val, map_inv₀, normalizedAbsoluteValue_coe, hϖ] at hle
  simp only [toAdd_ofAdd, zpow_neg_one, inv_inv] at hle
  exact not_lt_of_ge hle (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F]))

/-- **Sharpness (under standard Lean axioms) counterexample (nontriviality of $\psi$):** when $\psi
  =
1$ on $F$,
`localFourierTransform B 1 μ f` is constant, so Fourier inversion fails for
$\mathbf{1}_{\mathcal{O}_F} \in C_c^\infty(F^1)$ under any measures $(\mu, \mu')$. -/
theorem localFourierTransform_sharpness_trivial_char [MeasurableSpace (Fin 1 → F)]
    (B : LinearMap.BilinForm F (Fin 1 → F)) (μ μ' : Measure (Fin 1 → F)) :
    ∃ f ∈ localSchwartz (Fin 1 → F),
      localFourierTransform (-B.flip) (1 : AddChar F ℂ) μ'
        (localFourierTransform B (1 : AddChar F ℂ) μ f) ≠ f := by
  obtain ⟨a, ha_notMem⟩ := exists_notMem_integerBox_fin_one (F := F)
  let f : (Fin 1 → F) → ℂ := (integerBox F (Fin 1)).indicator fun _ ↦ 1
  refine ⟨f, localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1,
    fun heq ↦ ?_⟩
  have h0a : localFourierTransform (-B.flip) (1 : AddChar F ℂ) μ'
      (localFourierTransform B (1 : AddChar F ℂ) μ f) 0 =
      localFourierTransform (-B.flip) (1 : AddChar F ℂ) μ'
      (localFourierTransform B (1 : AddChar F ℂ) μ f) a := by
    simp only [localFourierTransform, one_apply, mul_one]
  rw [heq] at h0a
  have hf0 : f 0 = 1 := Set.indicator_of_mem (mem_integerBox.mpr fun _ ↦ zero_mem _) _
  have hfa : f a = 0 := Set.indicator_of_notMem ha_notMem _
  exact one_ne_zero (hf0 ▸ hfa ▸ h0a)

/-- **Sharpness (under standard Lean axioms) counterexample (nondegeneracy of $B$):** when $B = 0$
  on
$F^1$,
`localFourierTransform 0 ψ μ` is non-injective on $C_c^\infty(F^1)$ for every additive character
$\psi$ and additive Haar measure $\mu$. -/
theorem localFourierTransform_sharpness_degenerate_form
    [MeasurableSpace (Fin 1 → F)] [BorelSpace (Fin 1 → F)]
    (ψ : AddChar F ℂ) (μ : Measure (Fin 1 → F)) [μ.IsAddHaarMeasure] :
    ∃ f g : (Fin 1 → F) → ℂ,
      f ∈ localSchwartz (Fin 1 → F) ∧ g ∈ localSchwartz (Fin 1 → F) ∧ f ≠ g ∧
      localFourierTransform (0 : LinearMap.BilinForm F (Fin 1 → F)) ψ μ f =
        localFourierTransform (0 : LinearMap.BilinForm F (Fin 1 → F)) ψ μ g := by
  obtain ⟨a, ha_notMem⟩ := exists_notMem_integerBox_fin_one (F := F)
  let f : (Fin 1 → F) → ℂ := (integerBox F (Fin 1)).indicator fun _ ↦ 1
  let e : (Fin 1 → F) ≃ₜ (Fin 1 → F) := Homeomorph.addRight (-a)
  have hf_mem : f ∈ localSchwartz (Fin 1 → F) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  have hfg_ne : f ≠ f ∘ e := fun heq ↦ by
    have h0 := congrFun heq a
    have hfa : f a = 0 := Set.indicator_of_notMem ha_notMem _
    have hga : (f ∘ e) a = 1 := by
      change (integerBox F (Fin 1)).indicator (fun _ ↦ (1 : ℂ)) (a + -a) = 1
      rw [add_neg_cancel]; exact Set.indicator_of_mem (mem_integerBox.mpr fun _ ↦ zero_mem _) _
    exact zero_ne_one (hfa ▸ hga ▸ h0)
  refine ⟨f, f ∘ e, hf_mem, localSchwartz_comp_homeomorph hf_mem e, hfg_ne, ?_⟩
  ext y; simp only [localFourierTransform, LinearMap.zero_apply, AddChar.map_zero_eq_one, mul_one]
  exact (integral_add_right_eq_self f (-a)).symm

end StandardAxiomsWitnesses

end TauCeti
