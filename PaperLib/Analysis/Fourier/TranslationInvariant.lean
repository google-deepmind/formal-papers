module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
public import TauCeti.MeasureTheory.Function.Lp.Translation

import TauCeti.Analysis.Fourier.PhaseGroup

/-!
# Translation-Invariant Operators and Fourier Modulation Intertwining

On a finite-dimensional real inner product space $E$ of dimension $d = \dim_{\mathbb{R}} E$ equipped
with Lebesgue measure and complex Hilbert spaces $H, H_1, H_2$, spatial translation by $h \in E$
defines a unitary $\mathbb{C}$-linear isometric equivalence
$$(\tau_h f)(x) = f(x + h)$$
on $L^2(E; H)$ (`PaperLib.MeasureTheory.Lp.translateEquiv`), lifting
`MeasureTheory.Measure.translateLp` from $\mathbb{R}$-linearity to $\mathbb{C}$-linearity. Under
the unitary angular-frequency Bochner–Plancherel transform
`MeasureTheory.Lp.bochnerPlancherelEquiv`, translation by $h$ is intertwined with pointwise
multiplication by the unimodular Fourier modulation symbol
$$e_h(\xi) = e^{i \langle h, \xi \rangle_{\mathbb{R}}} \in L^\infty(E; \mathbb{C}).$$

Consequently, a bounded operator $T : L^2(E; H_1) \to L^2(E; H_2)$ is translation-invariant if and
only if its Fourier conjugate $\mathcal{F}_B \circ T \circ \mathcal{F}_B^{-1}$ commutes with
multiplication by $e_h$ for all $h \in E$. By Fourier inversion on Schwartz functions and Fubini's
theorem (`MeasureTheory.integral_integral_swap`), commutation with all Fourier modulations lifts to
commutation with multiplication by every scalar Schwartz function $\varphi \in \mathcal{S}(E,
\mathbb{C})$. In addition, every bounded $L^2$ Fourier multiplier `Lp.fourierMultiplierCLM`
(`PaperLib.MeasureTheory.Lp.translateLp_fourierMultiplierCLM`,
`PaperLib.MeasureTheory.Lp.isTranslationInvariant_fourierMultiplierCLM`) and its real-part /
directional Hessian Riesz restrictions (`PaperLib.MeasureTheory.Lp.realFourierMultiplierCLM`,
`PaperLib.MeasureTheory.Lp.hessianRealCLM`) are translation-equivariant, yielding immediate $L^2$
translation-difference estimates. We also develop translation invariance for unbounded partial
linear operators `A : Lp H 2 volume →ₗ.[ℂ] Lp H 2 volume` via `LinearPMap.conj`, prove
unconditional stability under taking Hilbert-space adjoints, and exhibit concrete positive and
negative witnesses.

## Main definitions

* `PaperLib.MeasureTheory.Lp.translateEquiv`: unitary $\mathbb{C}$-linear isometric translation
  equivalence on $L^2(E; H)$.
* `PaperLib.MeasureTheory.Lp.IsTranslationInvariant`: translation-invariance predicate for bounded
  operators $L^2(E; H_1) \to L^2(E; H_2)$.
* `PaperLib.LinearPMap.IsTranslationInvariant`: translation-invariance predicate for unbounded
  partial linear maps on $L^2(E; H)$.
* `PaperLib.MeasureTheory.Lp.fourierModSymbol`: the bounded unimodular symbol
  $\xi \mapsto e^{i \langle h, \xi \rangle_{\mathbb{R}}}$ in $L^\infty(E; \mathbb{C})$.
* `PaperLib.MeasureTheory.Lp.realFourierMultiplierCLM`,
  `PaperLib.MeasureTheory.Lp.hessianRealCLM`: real-part $L^2(E; \mathbb{R})$ Fourier multipliers and
  directional Hessian Riesz multipliers.
* `PaperLib.MeasureTheory.Lp.gaussianSymbol`: the bounded Gaussian symbol
  $x \mapsto e^{-\|x\|^2}$ in $L^\infty(E; \mathbb{C})$.

## Main results

* `PaperLib.MeasureTheory.Lp.translateEquiv_zero`,
  `PaperLib.MeasureTheory.Lp.translateEquiv_symm`,
  `PaperLib.MeasureTheory.Lp.translateEquiv_add`,
  `PaperLib.MeasureTheory.Lp.continuous_translateEquiv`,
  `PaperLib.MeasureTheory.Lp.adjoint_translateEquiv`: unitary group action, strong continuity, and
  Hilbert-space adjoint of spatial translation.
* `PaperLib.MeasureTheory.Lp.IsTranslationInvariant.id`,
  `PaperLib.MeasureTheory.Lp.IsTranslationInvariant.comp`,
  `PaperLib.MeasureTheory.Lp.IsTranslationInvariant.add`,
  `PaperLib.MeasureTheory.Lp.IsTranslationInvariant.smul`,
  `PaperLib.MeasureTheory.Lp.IsTranslationInvariant.adjoint`: algebraic and adjoint closure of
  bounded translation-invariant operators.
* `PaperLib.LinearPMap.isTranslationInvariant_iff_unitaryConj_eq`,
  `PaperLib.LinearPMap.IsTranslationInvariant.adjoint`: conjugation characterization and adjoint
  stability of unbounded translation-invariant operators.
* `PaperLib.MeasureTheory.bochnerFourier_comp_add_right`,
  `PaperLib.MeasureTheory.Lp.bochnerPlancherelEquiv_translateEquiv`,
  `PaperLib.MeasureTheory.Lp.isTranslationInvariant_iff_commute_fourierMod`,
  `PaperLib.MeasureTheory.Lp.commute_multiplicationOperator_schwartz_of_commute_fourierMod`:
  Fourier intertwining of translation, characterization of translation-invariant operators via
  Fourier modulations, and upgrade from exponential modulations to arbitrary Schwartz multipliers.
* `PaperLib.MeasureTheory.Lp.translateLp_fourierMultiplierCLM`,
  `PaperLib.MeasureTheory.Lp.isTranslationInvariant_fourierMultiplierCLM`,
  `PaperLib.MeasureTheory.Lp.translateLp_realFourierMultiplierCLM`,
  `PaperLib.MeasureTheory.Lp.norm_translateLp_sub_realFourierMultiplierCLM_le`,
  `PaperLib.MeasureTheory.Lp.translateLp_hessianRealCLM`,
  `PaperLib.MeasureTheory.Lp.norm_translateLp_sub_hessianRealCLM_le`: translation equivariance and
  translation-difference norm bounds for general $L^2$ Fourier multipliers and real Hessian Riesz
  operators on finite-dimensional real inner product spaces.
* `PaperLib.MeasureTheory.Lp.isTranslationInvariant_translateEquiv`,
  `PaperLib.MeasureTheory.Lp.not_isTranslationInvariant_multiplicationOperator_gaussianSymbol`:
  positive witness ($\tau_k$ is translation-invariant) and negative witness (multiplication by
  $x \mapsto e^{-\|x\|^2}$ fails translation invariance whenever $E$ and $H$ are nontrivial).

## References

* L. Hörmander, *Estimates for translation invariant operators in $L^p$ spaces*, Acta Mathematica
  104 (1960), 93–140, DOI: 10.1007/bf02547187.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, DOI: 10.1007/978-1-4939-1194-3.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series 32, Princeton University Press, 1971, DOI: 10.1515/9781400883899.
* Tihol Ivanov Donchev, Brayan M. Shali, Rodolphe Sepulchre, *Linear time-and-space-invariant
  relaxation systems*, arXiv:2504.06009 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open _root_.MeasureTheory Real Set Filter Function
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace PaperLib

/-! ### Unitary Translation Equivalence on `L²(E; H)` -/

namespace MeasureTheory.Lp

open _root_.MeasureTheory.Lp

section TranslateEquiv

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (E H) in
/-- Spatial translation by `h : E` on `L²(E; H)` as a `ℂ`-linear isometric equivalence, lifting
`MeasureTheory.Measure.translateLp volume 2 h`. -/
def translateEquiv (h : E) :
    Lp (α := E) H 2 volume ≃ₗᵢ[ℂ] Lp (α := E) H 2 volume where
  toFun := Measure.translateLp (volume : Measure E) 2 h
  invFun := Measure.translateLp (volume : Measure E) 2 (-h)
  left_inv f := by
    rw [← Measure.translateLp_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    have h1 := (Measure.translateLp (F := H) (volume : Measure E) 2 h).apply_symm_apply f
    rwa [Measure.translateLp_symm] at h1
  map_add' := (Measure.translateLp (volume : Measure E) 2 h).map_add
  map_smul' c f := by
    apply _root_.MeasureTheory.Lp.ext
    have hqmp := (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving
    filter_upwards [Measure.coeFn_translateLp (mu := volume) h (c • f),
      hqmp.ae_eq_comp (_root_.MeasureTheory.Lp.coeFn_smul c f),
      _root_.MeasureTheory.Lp.coeFn_smul c (Measure.translateLp (volume : Measure E) 2 h f),
      Measure.coeFn_translateLp (mu := volume) h f] with x hx1 hx2 hx3 hx4
    simp only [RingHom.id_apply, Function.comp_apply, Pi.smul_apply] at hx1 hx2 hx3 hx4 ⊢
    rw [hx1, hx2, hx3, hx4]
  norm_map' := (Measure.translateLp (volume : Measure E) 2 h).norm_map

/-- Definitional unfolding of the underlying map of `translateEquiv` as `Measure.translateLp`. -/
theorem translateEquiv_def (h : E) :
    (translateEquiv E H h : Lp (α := E) H 2 volume → Lp (α := E) H 2 volume) =
      Measure.translateLp (volume : Measure E) 2 h := by
  unfold translateEquiv; rfl

/-- Applying `translateEquiv E H h` agrees with `Measure.translateLp volume 2 h`. -/
@[simp, grind =]
theorem translateEquiv_apply (h : E) (f : Lp (α := E) H 2 volume) :
    translateEquiv E H h f = Measure.translateLp (volume : Measure E) 2 h f := by
  unfold translateEquiv; rfl

/-- Almost-everywhere evaluation formula for `translateEquiv`: `(translateEquiv E H h f) x =
f (x + h)` almost everywhere. -/
theorem coeFn_translateEquiv (h : E) (f : Lp (α := E) H 2 volume) :
    (⇑(translateEquiv E H h f) : E → H) =ᵐ[volume] ⇑f ∘ (· + h) := by
  rw [translateEquiv_apply]; exact Measure.coeFn_translateLp h f

/-- Translation by `0 : E` is the identity `ℂ`-linear isometric equivalence on `L²(E; H)`. -/
@[simp, grind =]
theorem translateEquiv_zero :
    translateEquiv E H 0 = LinearIsometryEquiv.refl ℂ (Lp (α := E) H 2 volume) := by
  ext1 f; simp

/-- The inverse of `translateEquiv E H h` is `translateEquiv E H (-h)`. -/
@[simp, grind =]
theorem translateEquiv_symm (h : E) :
    (translateEquiv E H h).symm = translateEquiv E H (-h) := by
  apply LinearIsometryEquiv.ext
  intro _; unfold translateEquiv; rfl

/-- Group action law for `translateEquiv`: translating by `h₁ + h₂` equals translating by `h₂`
followed by translating by `h₁`. -/
theorem translateEquiv_add (h₁ h₂ : E) :
    translateEquiv E H (h₁ + h₂) = (translateEquiv E H h₂).trans (translateEquiv E H h₁) := by
  apply LinearIsometryEquiv.ext
  intro f
  simp [Measure.translateLp_add]

/-- Pointwise action form of `translateEquiv_add`. -/
theorem translateEquiv_add_apply (h₁ h₂ : E) (f : Lp (α := E) H 2 volume) :
    translateEquiv E H (h₁ + h₂) f = translateEquiv E H h₁ (translateEquiv E H h₂ f) := by
  rw [translateEquiv_add, LinearIsometryEquiv.trans_apply]

/-- Strong continuity of `translateEquiv` in the shift parameter `h : E` on `L²(E; H)`. -/
theorem continuous_translateEquiv (f : Lp (α := E) H 2 volume) :
    Continuous fun h : E ↦ translateEquiv E H h f := by
  simpa only [translateEquiv_apply] using Measure.continuous_translateLp ENNReal.ofNat_ne_top f

end TranslateEquiv

section AdjointTranslateEquiv

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space adjoint of `translateEquiv E H h` (viewed as a bounded linear operator on
`L²(E; H)`) is `translateEquiv E H (-h)`. -/
theorem adjoint_translateEquiv (h : E) :
    ContinuousLinearMap.adjoint
        (translateEquiv E H h : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume) =
      (translateEquiv E H (-h) : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, translateEquiv_symm]

end AdjointTranslateEquiv

/-! ### Translation-Invariant Bounded Operators -/

section BoundedTranslationInvariant

variable {E H H₁ H₂ H₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section NormedSpace

variable [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
  [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]

/-- A bounded `ℂ`-linear operator `T : L²(E; H₁) →L[ℂ] L²(E; H₂)` is translation-invariant if it
intertwines `PaperLib.MeasureTheory.Lp.translateEquiv` for every spatial shift `h : E`. -/
def IsTranslationInvariant
    (T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) : Prop :=
  ∀ (h : E) (f : Lp (α := E) H₁ 2 volume),
    T (translateEquiv E H₁ h f) = translateEquiv E H₂ h (T f)

/-- Definitional unfolding of `PaperLib.MeasureTheory.Lp.IsTranslationInvariant`. -/
theorem isTranslationInvariant_def
    (T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) :
    IsTranslationInvariant T =
      ∀ (h : E) (f : Lp (α := E) H₁ 2 volume),
        T (translateEquiv E H₁ h f) = translateEquiv E H₂ h (T f) := by
  unfold IsTranslationInvariant; rfl

/-- Characterization of `PaperLib.MeasureTheory.Lp.IsTranslationInvariant`. -/
theorem isTranslationInvariant_iff
    (T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) :
    IsTranslationInvariant T ↔
      ∀ (h : E) (f : Lp (α := E) H₁ 2 volume),
        T (translateEquiv E H₁ h f) = translateEquiv E H₂ h (T f) := by
  unfold IsTranslationInvariant; rfl

/-- The identity bounded operator on `L²(E; H)` is translation-invariant. -/
protected theorem IsTranslationInvariant.id :
    IsTranslationInvariant (ContinuousLinearMap.id ℂ (Lp (α := E) H 2 volume)) := by
  unfold IsTranslationInvariant; exact fun _ _ ↦ rfl

/-- The zero bounded operator `L²(E; H₁) →L[ℂ] L²(E; H₂)` is translation-invariant. -/
protected theorem IsTranslationInvariant.zero :
    IsTranslationInvariant (0 : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) := by
  intro h f
  simp

/-- Composition of translation-invariant bounded operators is translation-invariant. -/
theorem IsTranslationInvariant.comp
    {S : Lp (α := E) H₂ 2 volume →L[ℂ] Lp (α := E) H₃ 2 volume}
    {T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hS : IsTranslationInvariant S) (hT : IsTranslationInvariant T) :
    IsTranslationInvariant (S ∘L T) := by
  intro h f
  rw [ContinuousLinearMap.comp_apply, hT h f, hS h (T f), ContinuousLinearMap.comp_apply]

/-- The sum of two translation-invariant bounded operators is translation-invariant. -/
theorem IsTranslationInvariant.add
    {S T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hS : IsTranslationInvariant S) (hT : IsTranslationInvariant T) :
    IsTranslationInvariant (S + T) := by
  intro h f
  rw [add_apply, hS h f, hT h f, ← map_add, ← add_apply]

/-- Complex scalar multiplication preserves `IsTranslationInvariant`. -/
theorem IsTranslationInvariant.smul (c : ℂ)
    {T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hT : IsTranslationInvariant T) :
    IsTranslationInvariant (c • T) := by
  intro h f
  rw [smul_apply, hT h f, ← map_smul, ← smul_apply]

/-- Negation preserves `IsTranslationInvariant`. -/
theorem IsTranslationInvariant.neg
    {T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hT : IsTranslationInvariant T) :
    IsTranslationInvariant (-T) := by
  intro h f
  rw [neg_apply, hT h f, ← map_neg, ← neg_apply]

/-- Subtraction of translation-invariant bounded operators preserves `IsTranslationInvariant`. -/
theorem IsTranslationInvariant.sub
    {S T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hS : IsTranslationInvariant S) (hT : IsTranslationInvariant T) :
    IsTranslationInvariant (S - T) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

end NormedSpace

section HilbertSpace

variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Taking the Hilbert-space adjoint preserves translation invariance of bounded operators. -/
theorem IsTranslationInvariant.adjoint
    {T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hT : IsTranslationInvariant T) :
    IsTranslationInvariant (ContinuousLinearMap.adjoint T) := by
  intro h g
  have hcomm :
      T ∘L (translateEquiv E H₁ (-h) :
          Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₁ 2 volume) =
        (translateEquiv E H₂ (-h) :
          Lp (α := E) H₂ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) ∘L T :=
    ContinuousLinearMap.ext fun f ↦ hT (-h) f
  have hadj := congrArg ContinuousLinearMap.adjoint hcomm
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_translateEquiv, adjoint_translateEquiv, neg_neg] at hadj
  exact (DFunLike.congr_fun hadj g).symm

end HilbertSpace

end BoundedTranslationInvariant

end MeasureTheory.Lp

/-! ### Translation-Invariant Unbounded Partial Linear Operators -/

namespace LinearPMap

open _root_.LinearPMap

section TranslationInvariant

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An unbounded partial linear operator `A : L²(E; H) →ₗ.[ℂ] L²(E; H)` is translation-invariant
if for every shift `h : E`, `PaperLib.MeasureTheory.Lp.translateEquiv E H h` preserves `A.domain`
(`translateEquiv h f ∈ A.domain ↔ f ∈ A.domain`) and intertwines `A` on `A.domain`. -/
def IsTranslationInvariant
    (A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume) : Prop :=
  ∀ h : E,
    (∀ f : Lp (α := E) H 2 volume,
        PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain ↔ f ∈ A.domain) ∧
      ∀ (f : Lp (α := E) H 2 volume) (hf : f ∈ A.domain)
        (hf' : PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain),
        A ⟨PaperLib.MeasureTheory.Lp.translateEquiv E H h f, hf'⟩ =
          PaperLib.MeasureTheory.Lp.translateEquiv E H h (A ⟨f, hf⟩)

/-- Definitional unfolding of `PaperLib.LinearPMap.IsTranslationInvariant`. -/
theorem isTranslationInvariant_def
    (A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume) :
    IsTranslationInvariant A =
      ∀ h : E,
        (∀ f : Lp (α := E) H 2 volume,
            PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain ↔ f ∈ A.domain) ∧
          ∀ (f : Lp (α := E) H 2 volume) (hf : f ∈ A.domain)
            (hf' : PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain),
            A ⟨PaperLib.MeasureTheory.Lp.translateEquiv E H h f, hf'⟩ =
              PaperLib.MeasureTheory.Lp.translateEquiv E H h (A ⟨f, hf⟩) := by
  unfold IsTranslationInvariant; rfl

/-- Characterization of `PaperLib.LinearPMap.IsTranslationInvariant`. -/
theorem isTranslationInvariant_iff
    (A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume) :
    IsTranslationInvariant A ↔
      ∀ h : E,
        (∀ f : Lp (α := E) H 2 volume,
            PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain ↔ f ∈ A.domain) ∧
          ∀ (f : Lp (α := E) H 2 volume) (hf : f ∈ A.domain)
            (hf' : PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain),
            A ⟨PaperLib.MeasureTheory.Lp.translateEquiv E H h f, hf'⟩ =
              PaperLib.MeasureTheory.Lp.translateEquiv E H h (A ⟨f, hf⟩) := by
  unfold IsTranslationInvariant; rfl

/-- Domain invariance under `PaperLib.MeasureTheory.Lp.translateEquiv` for a translation-invariant
`LinearPMap`. -/
theorem IsTranslationInvariant.mem_domain_iff
    {A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume}
    (hA : IsTranslationInvariant A) (h : E) (f : Lp (α := E) H 2 volume) :
    PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain ↔ f ∈ A.domain := by
  rw [isTranslationInvariant_iff] at hA; exact (hA h).1 f

/-- Forward domain stability under `PaperLib.MeasureTheory.Lp.translateEquiv` for a
translation-invariant `LinearPMap`. -/
theorem IsTranslationInvariant.map_mem_domain
    {A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume}
    (hA : IsTranslationInvariant A) (h : E) {f : Lp (α := E) H 2 volume} (hf : f ∈ A.domain) :
    PaperLib.MeasureTheory.Lp.translateEquiv E H h f ∈ A.domain :=
  (hA.mem_domain_iff h f).mpr hf

/-- Intertwining identity on `A.domain` for a translation-invariant `LinearPMap`. -/
theorem IsTranslationInvariant.apply_translateEquiv
    {A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume}
    (hA : IsTranslationInvariant A) (h : E) {f : Lp (α := E) H 2 volume} (hf : f ∈ A.domain) :
    A ⟨PaperLib.MeasureTheory.Lp.translateEquiv E H h f, hA.map_mem_domain h hf⟩ =
      PaperLib.MeasureTheory.Lp.translateEquiv E H h (A ⟨f, hf⟩) := by
  have hiff := isTranslationInvariant_iff A
  exact ((hiff.mp hA) h).2 f hf (hA.map_mem_domain h hf)

/-- A partial linear map `A` on `L²(E; H)` is translation-invariant if and only if it is fixed by
`LinearPMap.conj` along `PaperLib.MeasureTheory.Lp.translateEquiv E H h` for every shift
`h : E`. -/
theorem isTranslationInvariant_iff_unitaryConj_eq
    (A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume) :
    IsTranslationInvariant A ↔
      ∀ h : E, _root_.LinearPMap.conj A
        (((PaperLib.MeasureTheory.Lp.translateEquiv E H h :
            Lp (α := E) H 2 volume ≃L[ℂ] Lp (α := E) H 2 volume) :
          Lp (α := E) H 2 volume ≃ₗ[ℂ] Lp (α := E) H 2 volume)) = A := by
  constructor
  · intro hA h
    let e : Lp (α := E) H 2 volume ≃ₗ[ℂ] Lp (α := E) H 2 volume :=
      ((PaperLib.MeasureTheory.Lp.translateEquiv E H h :
          Lp (α := E) H 2 volume ≃L[ℂ] Lp (α := E) H 2 volume) :
        Lp (α := E) H 2 volume ≃ₗ[ℂ] Lp (α := E) H 2 volume)
    change A.conj e = A
    rw [_root_.LinearPMap.ext_iff]
    refine ⟨?_, ?_⟩
    · ext g
      rw [mem_conj_domain_iff]
      change (PaperLib.MeasureTheory.Lp.translateEquiv E H h).symm g ∈ A.domain ↔ _
      rw [PaperLib.MeasureTheory.Lp.translateEquiv_symm]
      exact (hA (-h)).1 g
    · intro g hg₁ hg₂
      rw [conj_apply]
      have hsymm : e.symm g = PaperLib.MeasureTheory.Lp.translateEquiv E H (-h) g := by
        change (PaperLib.MeasureTheory.Lp.translateEquiv E H h).symm g = _
        rw [PaperLib.MeasureTheory.Lp.translateEquiv_symm]
      have hg_neg : PaperLib.MeasureTheory.Lp.translateEquiv E H (-h) g ∈ A.domain :=
        hsymm ▸ (mem_conj_domain_iff (e := e) (A := A)).mp hg₁
      have hsub : (⟨e.symm g, (mem_conj_domain_iff (e := e) (A := A)).mp hg₁⟩ : A.domain) =
          ⟨PaperLib.MeasureTheory.Lp.translateEquiv E H (-h) g, hg_neg⟩ :=
        Subtype.ext hsymm
      rw [hsub, (hA (-h)).2 g hg₂ hg_neg]
      change PaperLib.MeasureTheory.Lp.translateEquiv E H h
          (PaperLib.MeasureTheory.Lp.translateEquiv E H (-h) (A ⟨g, hg₂⟩)) = A ⟨g, hg₂⟩
      rw [← PaperLib.MeasureTheory.Lp.translateEquiv_symm, LinearIsometryEquiv.apply_symm_apply]
  · intro hconj h
    let e : Lp (α := E) H 2 volume ≃ₗ[ℂ] Lp (α := E) H 2 volume :=
      ((PaperLib.MeasureTheory.Lp.translateEquiv E H h :
          Lp (α := E) H 2 volume ≃L[ℂ] Lp (α := E) H 2 volume) :
        Lp (α := E) H 2 volume ≃ₗ[ℂ] Lp (α := E) H 2 volume)
    have hconj' : A.conj e = A := hconj h
    refine ⟨fun f ↦ ?_, fun f hf hf' ↦ ?_⟩
    · have hdom : (A.conj e).domain = A.domain := congrArg _root_.LinearPMap.domain hconj'
      nth_rw 1 [← hdom]
      rw [mem_conj_domain_iff]
      change (PaperLib.MeasureTheory.Lp.translateEquiv E H h).symm
          (PaperLib.MeasureTheory.Lp.translateEquiv E H h f) ∈ A.domain ↔ _
      rw [LinearIsometryEquiv.symm_apply_apply]
    · have hval : A ⟨e f, hf'⟩ = A.conj e ⟨e f, map_mem_conj_domain ⟨f, hf⟩⟩ :=
        ((_root_.LinearPMap.ext_iff.mp hconj').2
          (hf := map_mem_conj_domain ⟨f, hf⟩) (hg := hf')).symm
      exact hval.trans (conj_apply_map ⟨f, hf⟩)

/-- Taking the Hilbert-space adjoint preserves translation invariance of unbounded partial linear
operators on `L²(E; H)`. -/
theorem IsTranslationInvariant.adjoint [CompleteSpace H]
    {A : Lp (α := E) H 2 volume →ₗ.[ℂ] Lp (α := E) H 2 volume}
    (hA : IsTranslationInvariant A) :
    IsTranslationInvariant A.adjoint := by
  rw [isTranslationInvariant_iff_unitaryConj_eq] at hA ⊢
  intro h
  rw [← _root_.LinearPMap.adjoint_conj, hA h]

end TranslationInvariant

end LinearPMap

/-! ### Fourier Modulation Symbols and Intertwining of Translation -/

namespace MeasureTheory

section BochnerFourierShift

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Pointwise Fourier shift law: translating the input of `bochnerFourier` by `h` multiplies the
output at frequency `ξ` by `exp (i ⟪h, ξ⟫_ℝ)`. -/
theorem bochnerFourier_comp_add_right (f : E → H) (h ξ : E) :
    bochnerFourier (fun x : E ↦ f (x + h)) ξ =
      Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) • bochnerFourier f ξ := by
  rw [bochnerFourier_def, bochnerFourier_def]
  let g : E → H := fun y ↦ Complex.exp (-(⟪y - h, ξ⟫_ℝ : ℂ) * Complex.I) • f y
  have hshift : (∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x + h)) =
      ∫ y : E, g y := by
    have heq : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • f (x + h)) =
        fun x : E ↦ g (x + h) := by
      ext x
      dsimp only [g]
      rw [add_sub_cancel_right]
    rw [heq, integral_add_right_eq_self g h]
  rw [hshift]
  have hpull : (∫ y : E, g y) =
      Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) •
        ∫ y : E, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • f y := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [g]
    rw [← mul_smul, ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast
    ring
  rw [hpull, smul_comm]

end BochnerFourierShift

namespace Lp

open _root_.MeasureTheory.Lp

section FourierModSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Essential boundedness of the unimodular Fourier modulation `ξ ↦ exp (i ⟪h, ξ⟫_ℝ)`. -/
theorem memLp_fourierMod (h : E) :
    MemLp (fun ξ : E ↦ Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I)) ∞ (volume : Measure E) := by
  have hcont : Continuous fun ξ : E ↦ Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) := by fun_prop
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun ξ ↦ ?_)
  exact (Complex.norm_exp_ofReal_mul_I ⟪h, ξ⟫_ℝ).le

variable (E) in
/-- The unimodular Fourier modulation symbol `ξ ↦ exp (i ⟪h, ξ⟫_ℝ)` in `L^∞(E; ℂ)` associated with
spatial translation by `h : E`. -/
def fourierModSymbol (h : E) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_fourierMod h).toLp (fun ξ : E ↦ Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I))

/-- Definitional unfolding of `fourierModSymbol`. -/
theorem fourierModSymbol_def (h : E) :
    fourierModSymbol E h =
      (memLp_fourierMod h).toLp (fun ξ : E ↦ Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I)) := by
  unfold fourierModSymbol; rfl

/-- Almost-everywhere evaluation formula for `fourierModSymbol`. -/
theorem coeFn_fourierModSymbol (h : E) :
    (⇑(fourierModSymbol E h) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) := by
  rw [fourierModSymbol_def]; exact (memLp_fourierMod h).coeFn_toLp

/-- At `h = 0`, `fourierModSymbol E 0` is the unit `1` of the `L^∞(E; ℂ)` C*-algebra. -/
@[simp, grind =]
theorem fourierModSymbol_zero : fourierModSymbol E (0 : E) = 1 := by
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [coeFn_fourierModSymbol (0 : E),
    _root_.MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := volume)]
    with ξ hξ1 hξ2
  simp [hξ1, hξ2]

/-- Group homomorphism law `e_{h₁ + h₂} = e_{h₁} * e_{h₂}` in `L^∞(E; ℂ)`. -/
theorem fourierModSymbol_add (h₁ h₂ : E) :
    fourierModSymbol E (h₁ + h₂) = fourierModSymbol E h₁ * fourierModSymbol E h₂ := by
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [coeFn_fourierModSymbol (h₁ + h₂),
    _root_.MeasureTheory.Lp.coeFn_mul (fourierModSymbol E h₁) (fourierModSymbol E h₂),
    coeFn_fourierModSymbol h₁, coeFn_fourierModSymbol h₂] with ξ hξ hmul hξ1 hξ2
  rw [hξ, hmul, Pi.mul_apply, hξ1, hξ2, ← Complex.exp_add]
  congr 1; rw [inner_add_left]; push_cast; ring

/-- Involution law `star (fourierModSymbol E h) = fourierModSymbol E (-h)` in `L^∞(E; ℂ)`. -/
@[simp, grind =]
theorem star_fourierModSymbol (h : E) :
    star (fourierModSymbol E h) = fourierModSymbol E (-h) := by
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [_root_.MeasureTheory.Lp.coeFn_star (fourierModSymbol E h),
    coeFn_fourierModSymbol h, coeFn_fourierModSymbol (-h)] with ξ hstar hξ hneg
  rw [hstar, Pi.star_apply, hξ, hneg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [inner_neg_left]

end FourierModSymbol

section FourierIntertwining

variable {E H H₁ H₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Fourier intertwining of translation on Schwartz functions in `L²(E; H)`. -/
private theorem bochnerPlancherelEquiv_translateEquiv_schwartz (h : E) (φ : SchwartzMap E H) :
    bochnerPlancherelEquiv E H (translateEquiv E H h (φ.toLp 2)) =
      multiplicationOperator (fourierModSymbol E h) (bochnerPlancherelEquiv E H (φ.toLp 2)) := by
  have hφ_int : Integrable (φ : E → H) volume := φ.integrable
  have hφ₂ : MemLp (φ : E → H) 2 volume := φ.memLp 2 (by simp) volume
  let φ_h : E → H := fun x ↦ φ (x + h)
  have hφh_int : Integrable φ_h volume := hφ_int.comp_add_right h
  have hφh₂ : MemLp φ_h 2 volume :=
    hφ₂.comp_measurePreserving (measurePreserving_add_right volume h)
  have htoLp : φ.toLp 2 = hφ₂.toLp (φ : E → H) :=
    _root_.MeasureTheory.Lp.ext ((φ.coeFn_toLp (p := 2) (by simp) volume).trans hφ₂.coeFn_toLp.symm)
  have htr_eq : translateEquiv E H h (φ.toLp 2) = hφh₂.toLp φ_h := by
    apply _root_.MeasureTheory.Lp.ext
    have hqmp := (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving
    exact (coeFn_translateEquiv h (φ.toLp 2)).trans
      ((hqmp.ae_eq_comp (φ.coeFn_toLp (p := 2) (by simp) volume)).trans hφh₂.coeFn_toLp.symm)
  rw [htr_eq, htoLp]
  apply _root_.MeasureTheory.Lp.ext
  filter_upwards [hφh_int.coeFn_bochnerPlancherelEquiv_toLp hφh₂,
    multiplicationOperator_ae (fourierModSymbol E h)
      (bochnerPlancherelEquiv E H (hφ₂.toLp (φ : E → H))),
    coeFn_fourierModSymbol h,
    hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ₂] with ξ hξ1 hξ2 hξ3 hξ4
  rw [hξ1, hξ2, hξ3, hξ4]
  exact bochnerFourier_comp_add_right (φ : E → H) h ξ

/-- **Fourier Intertwining of Translation**: the unitary Bochner–Plancherel transform sends spatial
translation `translateEquiv E H h` to pointwise multiplication by `fourierModSymbol E h`. -/
theorem bochnerPlancherelEquiv_translateEquiv (h : E) (f : Lp (α := E) H 2 volume) :
    bochnerPlancherelEquiv E H (translateEquiv E H h f) =
      multiplicationOperator (fourierModSymbol E h) (bochnerPlancherelEquiv E H f) := by
  let P : Lp (α := E) H 2 volume → Prop := fun g ↦
    bochnerPlancherelEquiv E H (translateEquiv E H h g) =
      multiplicationOperator (fourierModSymbol E h) (bochnerPlancherelEquiv E H g)
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq
      ((bochnerPlancherelEquiv E H).continuous.comp (translateEquiv E H h).continuous)
      ((multiplicationOperator (fourierModSymbol E h)).continuous.comp
        (bochnerPlancherelEquiv E H).continuous)
  · intro φ
    exact bochnerPlancherelEquiv_translateEquiv_schwartz h φ

/-- Inverse intertwining formula `(bochnerPlancherelEquiv E H).symm ∘ M_{e_h} = τ_h ∘
(bochnerPlancherelEquiv E H).symm`. -/
theorem bochnerPlancherelEquiv_symm_multiplicationOperator_fourierMod
    (h : E) (g : Lp (α := E) H 2 volume) :
    (bochnerPlancherelEquiv E H).symm (multiplicationOperator (fourierModSymbol E h) g) =
      translateEquiv E H h ((bochnerPlancherelEquiv E H).symm g) := by
  apply (bochnerPlancherelEquiv E H).injective
  rw [LinearIsometryEquiv.apply_symm_apply, bochnerPlancherelEquiv_translateEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Fourier Modulation Characterization of Translation Invariance**: a bounded operator
`T : L²(E; H₁) →L[ℂ] L²(E; H₂)` is translation-invariant if and only if its Bochner–Plancherel
conjugate `bochnerPlancherelEquiv E H₂ ∘L T ∘L (bochnerPlancherelEquiv E H₁).symm` commutes with
`multiplicationOperator (fourierModSymbol E h)` for every `h : E`. -/
theorem isTranslationInvariant_iff_commute_fourierMod
    (T : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) :
    IsTranslationInvariant T ↔
      ∀ h : E,
        ((bochnerPlancherelEquiv E H₂ :
            Lp (α := E) H₂ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) ∘L T ∘L
          ((bochnerPlancherelEquiv E H₁).symm :
            Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₁ 2 volume)) ∘L
          multiplicationOperator (fourierModSymbol E h) =
        multiplicationOperator (fourierModSymbol E h) ∘L
          ((bochnerPlancherelEquiv E H₂ :
              Lp (α := E) H₂ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume) ∘L T ∘L
            ((bochnerPlancherelEquiv E H₁).symm :
              Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₁ 2 volume)) := by
  constructor
  · intro hT h
    apply ContinuousLinearMap.ext
    intro g
    change bochnerPlancherelEquiv E H₂
        (T ((bochnerPlancherelEquiv E H₁).symm
          (multiplicationOperator (fourierModSymbol E h) g))) =
      multiplicationOperator (fourierModSymbol E h)
        (bochnerPlancherelEquiv E H₂ (T ((bochnerPlancherelEquiv E H₁).symm g)))
    rw [bochnerPlancherelEquiv_symm_multiplicationOperator_fourierMod, hT h,
      bochnerPlancherelEquiv_translateEquiv]
  · intro hcomm h f
    apply (bochnerPlancherelEquiv E H₂).injective
    have happ := DFunLike.congr_fun (hcomm h) (bochnerPlancherelEquiv E H₁ f)
    change bochnerPlancherelEquiv E H₂
        (T ((bochnerPlancherelEquiv E H₁).symm
          (multiplicationOperator (fourierModSymbol E h) (bochnerPlancherelEquiv E H₁ f)))) =
      multiplicationOperator (fourierModSymbol E h)
        (bochnerPlancherelEquiv E H₂
          (T ((bochnerPlancherelEquiv E H₁).symm (bochnerPlancherelEquiv E H₁ f)))) at happ
    rw [← bochnerPlancherelEquiv_translateEquiv, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at happ
    rw [bochnerPlancherelEquiv_translateEquiv]
    exact happ

/-- Auxiliary Fourier-inversion weight `h ↦ (2π)^{-d/2} * bochnerFourier φ h` for a scalar Schwartz
function `φ : 𝓢(E, ℂ)`. -/
private def schwartzModWeight (φ : SchwartzMap E ℂ) (h : E) : ℂ :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * bochnerFourier (φ : E → ℂ) h

/-- Continuity of `schwartzModWeight φ`. -/
private theorem continuous_schwartzModWeight (φ : SchwartzMap E ℂ) :
    Continuous (schwartzModWeight φ) := by
  let Fφ : SchwartzMap E ℂ := 𝓕 φ
  have heq : schwartzModWeight φ = fun h : E ↦
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
          (Fφ : E → ℂ) ((2 * Real.pi)⁻¹ • h)) := by
    ext h
    dsimp only [schwartzModWeight, Fφ]
    rw [bochnerFourier_eq_smul_fourier]
    rfl
  rw [heq]
  have hFcont : Continuous (Fφ : E → ℂ) := Fφ.continuous
  fun_prop

/-- Integrability of `schwartzModWeight φ` with respect to Lebesgue measure on `E`. -/
private theorem integrable_schwartzModWeight (φ : SchwartzMap E ℂ) :
    Integrable (schwartzModWeight φ) volume := by
  let Fφ : SchwartzMap E ℂ := 𝓕 φ
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have heq : schwartzModWeight φ = fun h : E ↦
      (c : ℂ) * (c • (Fφ : E → ℂ) ((2 * Real.pi)⁻¹ • h)) := by
    ext h; dsimp only [schwartzModWeight, Fφ, c]; rw [bochnerFourier_eq_smul_fourier]; rfl
  rw [heq]
  exact (((Fφ.integrable (μ := volume)).comp_smul hc).smul c).const_mul (c : ℂ)

/-- Pointwise synthesis of `φ : 𝓢(E, ℂ)` as an integral of unimodular exponentials `exp (i ⟪h, ξ⟫)`
against `schwartzModWeight φ`. -/
private theorem schwartz_eq_integral_schwartzModWeight (φ : SchwartzMap E ℂ) (ξ : E) :
    φ ξ = ∫ h : E, schwartzModWeight φ h * Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hinv := (bochnerFourier_bochnerFourier_neg_schwartz φ ξ).symm
  rw [bochnerFourier_def] at hinv
  have hneg := integral_neg_eq_self
    (fun y : E ↦ Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • bochnerFourier (φ : E → ℂ) (-y))
    (volume : Measure E)
  rw [← hneg] at hinv
  rw [hinv, ← integral_smul c]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only [schwartzModWeight]
  rw [Complex.real_smul, neg_neg, smul_eq_mul]
  have hexp : -(⟪-h, ξ⟫_ℝ : ℂ) * Complex.I = (⟪h, ξ⟫_ℝ : ℂ) * Complex.I := by
    rw [inner_neg_left]; push_cast; ring
  rw [hexp]; ring

omit [CompleteSpace H] in
/-- Integral representation of the `L²` inner product `⟪u, M_φ v⟫_ℂ` in terms of
`⟪u, M_{fourierModSymbol E h} v⟫_ℂ` via Fubini's theorem (`integral_integral_swap`). -/
private theorem inner_multiplicationOperator_schwartz_eq_integral
    (φ : SchwartzMap E ℂ) (u v : Lp (α := E) H 2 volume) :
    ⟪u, multiplicationOperator ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)) v⟫_ℂ =
      ∫ h : E, schwartzModWeight φ h *
        ⟪u, multiplicationOperator (fourierModSymbol E h) v⟫_ℂ := by
  set a_φ : Lp ℂ ∞ (volume : Measure E) :=
    (φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)
  let K : E → ℂ := fun ξ ↦ ⟪u ξ, v ξ⟫_ℂ
  have hK_int : Integrable K volume := L2.integrable_inner u v
  have hw_int : Integrable (schwartzModWeight φ) volume := integrable_schwartzModWeight φ
  have hw_cont : Continuous (schwartzModWeight φ) := continuous_schwartzModWeight φ
  have hLHS : ⟪u, multiplicationOperator a_φ v⟫_ℂ = ∫ ξ : E, φ ξ * K ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [multiplicationOperator_ae a_φ v,
      (φ.memLp ∞ ENNReal.top_ne_zero volume).coeFn_toLp] with ξ hmul hφ
    dsimp only [K]
    rw [hmul, hφ, inner_smul_right]
  let F : E → E → ℂ := fun ξ h ↦
    schwartzModWeight φ h * Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * K ξ
  have hF_int : Integrable (uncurry F) (volume.prod volume) := by
    have hdom : Integrable (fun p : E × E ↦ ‖K p.1‖ * ‖schwartzModWeight φ p.2‖)
        (volume.prod volume) :=
      hK_int.norm.mul_prod hw_int.norm
    have hmeas_w : AEStronglyMeasurable (fun p : E × E ↦ schwartzModWeight φ p.2)
        (volume.prod volume) :=
      (hw_cont.comp continuous_snd).aestronglyMeasurable
    have hmeas_exp : AEStronglyMeasurable
        (fun p : E × E ↦ Complex.exp ((⟪p.2, p.1⟫_ℝ : ℂ) * Complex.I))
        (volume.prod volume) :=
      (by fun_prop : Continuous fun p : E × E ↦
        Complex.exp ((⟪p.2, p.1⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable
    have hmeas_K : AEStronglyMeasurable (fun p : E × E ↦ K p.1) (volume.prod volume) :=
      hK_int.aestronglyMeasurable.comp_fst
    refine hdom.mono' ((hmeas_w.mul hmeas_exp).mul hmeas_K) (.of_forall fun p ↦ ?_)
    dsimp only [uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  rw [hLHS]
  have hexpand : (∫ ξ : E, φ ξ * K ξ) = ∫ ξ : E, ∫ h : E, F ξ h := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    rw [schwartz_eq_integral_schwartzModWeight φ ξ, ← integral_mul_const]
  rw [hexpand, integral_integral_swap hF_int]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only [F]
  have hassoc : (∫ ξ : E, schwartzModWeight φ h * Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * K ξ) =
      schwartzModWeight φ h * ∫ ξ : E, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * K ξ := by
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  rw [hassoc]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multiplicationOperator_ae (fourierModSymbol E h) v, coeFn_fourierModSymbol h]
    with ξ hmul hmod
  dsimp only [K]
  rw [hmul, hmod, inner_smul_right]

/-- **Upgrade from Fourier Modulations to Schwartz Multipliers**: if a bounded operator
`S : L²(E; H₁) →L[ℂ] L²(E; H₂)` commutes with `multiplicationOperator (fourierModSymbol E h)` for
every `h : E`, then `S` commutes with
`multiplicationOperator ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp φ)` for every scalar
Schwartz function `φ : 𝓢(E, ℂ)`. -/
theorem commute_multiplicationOperator_schwartz_of_commute_fourierMod
    {S : Lp (α := E) H₁ 2 volume →L[ℂ] Lp (α := E) H₂ 2 volume}
    (hS : ∀ h : E,
      S ∘L multiplicationOperator (fourierModSymbol E h) =
        multiplicationOperator (fourierModSymbol E h) ∘L S)
    (φ : SchwartzMap E ℂ) :
    S ∘L multiplicationOperator ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)) =
      multiplicationOperator ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)) ∘L S := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply]
  refine ext_inner_left ℂ fun g ↦ ?_
  calc ⟪g, S (multiplicationOperator
        ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)) f)⟫_ℂ
      = ⟪(ContinuousLinearMap.adjoint S) g,
          multiplicationOperator
            ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)) f⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left S _ g).symm
    _ = ∫ h : E, schwartzModWeight φ h *
          ⟪(ContinuousLinearMap.adjoint S) g,
            multiplicationOperator (fourierModSymbol E h) f⟫_ℂ :=
        inner_multiplicationOperator_schwartz_eq_integral φ _ f
    _ = ∫ h : E, schwartzModWeight φ h *
          ⟪g, multiplicationOperator (fourierModSymbol E h) (S f)⟫_ℂ := by
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        dsimp only
        rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
          hS h, ContinuousLinearMap.comp_apply]
    _ = ⟪g, multiplicationOperator
          ((φ.memLp ∞ ENNReal.top_ne_zero volume).toLp (φ : E → ℂ)) (S f)⟫_ℂ :=
        (inner_multiplicationOperator_schwartz_eq_integral φ g (S f)).symm

end FourierIntertwining

/-! ### Translation Equivariance of `L²` Fourier Multipliers and Real Hessian Operators -/

section FourierMultiplierEquivariance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section ComplexMultiplier

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Spatial translation on `L²(E; F)` equals the unitary Fourier phase propagator with linear phase
`ξ ↦ 2π ⟪h, ξ⟫_ℝ`. -/
private lemma translateLp_eq_phasePropagator (h : E)
    (g : Lp (α := E) F 2 (volume : Measure E)) :
    Measure.translateLp (volume : Measure E) 2 h g =
      TauCeti.phasePropagator F
        (ContinuousMap.mk (fun ξ : E ↦ 2 * Real.pi * ⟪h, ξ⟫_ℝ) (by fun_prop)) 1 g := by
  let phase : ContinuousMap E ℝ := ⟨fun ξ : E ↦ 2 * Real.pi * ⟪h, ξ⟫_ℝ, by fun_prop⟩
  refine DenseRange.induction_on (p := fun u : Lp (α := E) F 2 (volume : Measure E) ↦
      Measure.translateLp (volume : Measure E) 2 h u = TauCeti.phasePropagator F phase 1 u)
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) g
    (isClosed_eq (Measure.translateLp (volume : Measure E) 2 h).continuous
      (TauCeti.phasePropagator F phase 1).continuous) ?_
  intro φ
  have htr_temp : (fun x : E ↦ x + h).HasTemperateGrowth :=
    Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const h)
  have htr_up : ∃ (k : ℕ) (C : ℝ), ∀ x : E, ‖x‖ ≤ C * (1 + ‖x + h‖) ^ k :=
    ⟨1, 1 + ‖h‖, fun x ↦ by
      have htri : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
        calc ‖x‖ = ‖(x + h) - h‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
      rw [pow_one]
      calc ‖x‖ ≤ ‖x + h‖ + ‖h‖ := htri
        _ ≤ (1 + ‖h‖) * (1 + ‖x + h‖) := by
            nlinarith [norm_nonneg (x + h), norm_nonneg h]⟩
  let φ_h : SchwartzMap E F := SchwartzMap.compCLM ℂ htr_temp htr_up φ
  have hφ_tr : Measure.translateLp (volume : Measure E) 2 h (φ.toLp 2) = φ_h.toLp 2 := by
    apply _root_.MeasureTheory.Lp.ext
    filter_upwards [Measure.coeFn_translateLp h (φ.toLp 2),
      (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving.ae_eq_comp
        (SchwartzMap.coeFn_toLp φ (p := 2) (by simp)),
      SchwartzMap.coeFn_toLp φ_h (p := 2) (by simp)] with x h1 h2 h3
    rw [h1, h3]
    dsimp only [Function.comp_def, φ_h, SchwartzMap.compCLM_apply] at h2 ⊢
    exact h2
  have hfour : 𝓕 (φ_h.toLp 2) = 𝓕 (TauCeti.phasePropagator F phase 1 (φ.toLp 2)) := by
    rw [SchwartzMap.toLp_fourier_eq]
    have hprop := TauCeti.coeFn_fourier_phasePropagator phase 1 (φ.toLp 2)
    rw [SchwartzMap.toLp_fourier_eq] at hprop
    apply _root_.MeasureTheory.Lp.ext
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 φ_h) (p := 2) (by simp), hprop,
      SchwartzMap.coeFn_toLp (𝓕 φ) (p := 2) (by simp)] with ξ h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have hcomp : VectorFourier.fourierIntegral Real.fourierChar (volume : Measure E)
        (innerₗ E) ((φ : E → F) ∘ fun x ↦ x + h) ξ =
        (Real.fourierChar ((innerₗ E) h ξ) : Circle) •
          VectorFourier.fourierIntegral Real.fourierChar (volume : Measure E)
            (innerₗ E) (φ : E → F) ξ :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ E) (φ : E → F) h) ξ
    have hfeq : 𝓕 (φ_h : E → F) ξ = VectorFourier.fourierIntegral Real.fourierChar
        (volume : Measure E) (innerₗ E) ((φ : E → F) ∘ fun x ↦ x + h) ξ := rfl
    rw [hfeq, hcomp]
    change _ = TauCeti.phaseSymbol phase 1 ξ • 𝓕 (φ : E → F) ξ
    rw [TauCeti.phaseSymbol_apply, Circle.smul_def, Real.fourierChar_apply]
    have hinner : (innerₗ E) h ξ = ⟪h, ξ⟫_ℝ := rfl
    simp only [phase, ContinuousMap.coe_mk, one_mul, hinner,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rfl
  dsimp only [SchwartzMap.toLpCLM_apply]
  rw [hφ_tr]
  exact (_root_.MeasureTheory.Lp.fourierTransformₗᵢ E F).injective hfour

/-- **Translation equivariance of `Lp.fourierMultiplierCLM`**: on any finite-dimensional real inner
product space `E` and complex Hilbert space `F`, every bounded `L^2` Fourier multiplier commutes
with spatial translation `Measure.translateLp volume 2 h`. -/
theorem translateLp_fourierMultiplierCLM (h : E)
    (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E))
    (g : _root_.MeasureTheory.Lp F 2 (volume : Measure E)) :
    Measure.translateLp (volume : Measure E) 2 h (Lp.fourierMultiplierCLM F m g) =
      Lp.fourierMultiplierCLM F m (Measure.translateLp (volume : Measure E) 2 h g) := by
  let phase : ContinuousMap E ℝ := ⟨fun ξ : E ↦ 2 * Real.pi * ⟪h, ξ⟫_ℝ, by fun_prop⟩
  rw [translateLp_eq_phasePropagator h (Lp.fourierMultiplierCLM F m g),
    translateLp_eq_phasePropagator h g]
  have hcomp := TauCeti.phasePropagator_comp_fourierMultiplierCLM (F := F) phase 1 m
  exact congrArg
    (fun T : Lp (α := E) F 2 (volume : Measure E) →L[ℂ] Lp (α := E) F 2 volume ↦ T g) hcomp

/-- Every bounded `L²(E; F)` Fourier multiplier `Lp.fourierMultiplierCLM F m` is
translation-invariant in the sense of `PaperLib.MeasureTheory.Lp.IsTranslationInvariant`. -/
theorem isTranslationInvariant_fourierMultiplierCLM
    (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E)) :
    IsTranslationInvariant (Lp.fourierMultiplierCLM (E := E) F m) := by
  intro h g
  simp only [translateEquiv_apply]
  exact (translateLp_fourierMultiplierCLM h m g).symm

end ComplexMultiplier

section RealMultiplier

/-- Real-part `L²(E; ℝ)` Fourier multiplier induced by an `L^∞(E; ℂ)` symbol `m`. -/
@[expose]
def realFourierMultiplierCLM (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E)) :
    _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E) →L[ℝ]
      _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E) :=
  (Complex.reCLM.compLpL 2 (volume : Measure E)).comp
    (((Lp.fourierMultiplierCLM ℂ m).restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E)))

/-- Definitional unfolding of `realFourierMultiplierCLM`. -/
theorem realFourierMultiplierCLM_def (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E)) :
    realFourierMultiplierCLM m =
      (Complex.reCLM.compLpL 2 (volume : Measure E)).comp
        (((Lp.fourierMultiplierCLM ℂ m).restrictScalars ℝ).comp
          (Complex.ofRealCLM.compLpL 2 (volume : Measure E))) := rfl

/-- Pointwise evaluation formula for `realFourierMultiplierCLM`. -/
theorem realFourierMultiplierCLM_apply (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E))
    (f : _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E)) :
    realFourierMultiplierCLM m f =
      Complex.reCLM.compLpL 2 (volume : Measure E)
        (Lp.fourierMultiplierCLM ℂ m
          (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) := rfl

/-- Translation equivariance of `realFourierMultiplierCLM` on `L²(E; ℝ)`. -/
theorem translateLp_realFourierMultiplierCLM (h : E)
    (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E))
    (f : _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E)) :
    Measure.translateLp (volume : Measure E) 2 h (realFourierMultiplierCLM m f) =
      realFourierMultiplierCLM m (Measure.translateLp (volume : Measure E) 2 h f) := by
  rw [realFourierMultiplierCLM_apply, realFourierMultiplierCLM_apply,
    ← ContinuousLinearMap.compLpL_translateLp Complex.reCLM,
    translateLp_fourierMultiplierCLM,
    ← ContinuousLinearMap.compLpL_translateLp Complex.ofRealCLM]

/-- `L²` translation-difference bound for `realFourierMultiplierCLM`. -/
theorem norm_translateLp_sub_realFourierMultiplierCLM_le (h : E)
    (m : _root_.MeasureTheory.Lp ℂ ∞ (volume : Measure E))
    (f : _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E)) :
    ‖Measure.translateLp (volume : Measure E) 2 h (realFourierMultiplierCLM m f) -
        realFourierMultiplierCLM m f‖ ≤
      ‖realFourierMultiplierCLM m‖ * ‖Measure.translateLp (volume : Measure E) 2 h f - f‖ := by
  rw [translateLp_realFourierMultiplierCLM, ← map_sub]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Directional real `L²(E; ℝ)` Hessian Riesz multiplier `f ↦ Re(T_{m_{v, w}}(f))` on a
finite-dimensional real inner product space `E`. -/
@[expose]
def hessianRealCLM (v w : E) :
    _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E) →L[ℝ]
      _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E) :=
  realFourierMultiplierCLM (TauCeti.hessianSymbolLp v w)

/-- Definitional unfolding of `hessianRealCLM`. -/
theorem hessianRealCLM_def (v w : E) :
    hessianRealCLM v w =
      realFourierMultiplierCLM (TauCeti.hessianSymbolLp v w) := rfl

/-- Pointwise evaluation formula for `hessianRealCLM`. -/
theorem hessianRealCLM_apply (v w : E)
    (f : _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E)) :
    hessianRealCLM v w f =
      Complex.reCLM.compLpL 2 (volume : Measure E)
        (Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w)
          (Complex.ofRealCLM.compLpL 2 (volume : Measure E) f)) := rfl

/-- Translation equivariance of the directional real Hessian Riesz operator `hessianRealCLM` on
`L²(E; ℝ)`. -/
@[simp]
theorem translateLp_hessianRealCLM (h v w : E)
    (f : _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E)) :
    Measure.translateLp (volume : Measure E) 2 h (hessianRealCLM v w f) =
      hessianRealCLM v w (Measure.translateLp (volume : Measure E) 2 h f) :=
  translateLp_realFourierMultiplierCLM h (TauCeti.hessianSymbolLp v w) f

/-- `L²` translation-difference estimate for `hessianRealCLM` on `L²(E; ℝ)`. -/
theorem norm_translateLp_sub_hessianRealCLM_le (h v w : E)
    (f : _root_.MeasureTheory.Lp ℝ 2 (volume : Measure E)) :
    ‖Measure.translateLp (volume : Measure E) 2 h (hessianRealCLM v w f) -
        hessianRealCLM v w f‖ ≤
      ‖hessianRealCLM v w‖ * ‖Measure.translateLp (volume : Measure E) 2 h f - f‖ :=
  norm_translateLp_sub_realFourierMultiplierCLM_le h (TauCeti.hessianSymbolLp v w) f

end RealMultiplier

end FourierMultiplierEquivariance

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **Positive witness**: for every shift `k : E`, the translation operator `translateEquiv E H k`
is itself translation-invariant on `L²(E; H)` because `E` is commutative. -/
theorem isTranslationInvariant_translateEquiv (k : E) :
    IsTranslationInvariant
      (translateEquiv E H k : Lp (α := E) H 2 volume →L[ℂ] Lp (α := E) H 2 volume) := by
  intro h f
  change translateEquiv E H k (translateEquiv E H h f) =
    translateEquiv E H h (translateEquiv E H k f)
  rw [← translateEquiv_add_apply, add_comm k h, translateEquiv_add_apply]

/-- Essential boundedness of the Gaussian symbol `x ↦ exp (-‖x‖²)` on `E`. -/
theorem memLp_gaussianSymbol :
    MemLp (fun x : E ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2))) ∞ (volume : Measure E) := by
  have hcont : Continuous fun x : E ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2)) := by fun_prop
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  have heq : Complex.exp (-((‖x‖ : ℂ) ^ 2)) = (Real.exp (-‖x‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])

variable (E) in
/-- The bounded Gaussian symbol `x ↦ exp (-‖x‖²)` in `L^∞(E; ℂ)`. -/
def gaussianSymbol : Lp ℂ ∞ (volume : Measure E) :=
  memLp_gaussianSymbol.toLp (fun x : E ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2)))

/-- Definitional unfolding of `gaussianSymbol`. -/
theorem gaussianSymbol_def :
    gaussianSymbol E =
      memLp_gaussianSymbol.toLp (fun x : E ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2))) := by
  unfold gaussianSymbol; rfl

/-- Almost-everywhere evaluation formula for `gaussianSymbol`. -/
theorem coeFn_gaussianSymbol :
    (⇑(gaussianSymbol E) : E → ℂ) =ᵐ[volume]
      fun x : E ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2)) := by
  rw [gaussianSymbol_def]; exact memLp_gaussianSymbol.coeFn_toLp

/-- **Negative witness**: on any nontrivial finite-dimensional real inner product space `E` and
nontrivial complex normed space `H`, pointwise multiplication by `x ↦ exp (-‖x‖²)` on `L²(E; H)`
is NOT translation-invariant. -/
theorem not_isTranslationInvariant_multiplicationOperator_gaussianSymbol
    [Nontrivial E] [Nontrivial H] :
    ¬ IsTranslationInvariant
      (multiplicationOperator (E := H) (gaussianSymbol E)) := by
  intro hTI
  obtain ⟨h, hh⟩ := exists_ne (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let R : ℝ := ‖h‖ + 1
  let B : Set E := Metric.ball (0 : E) R
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_fin : (volume : Measure E) B ≠ ∞ := measure_ball_lt_top.ne
  let f : Lp (α := E) H 2 volume := indicatorConstLp 2 hB_meas hB_fin v
  have hqmp := (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving
  have hEq : (⇑(multiplicationOperator (E := H) (gaussianSymbol E) (translateEquiv E H h f)) :
      E → H) =ᵐ[volume]
      ⇑(translateEquiv E H h (multiplicationOperator (E := H) (gaussianSymbol E) f)) := by
    rw [hTI h f]
  have hLHS : (⇑(multiplicationOperator (E := H) (gaussianSymbol E) (translateEquiv E H h f)) :
      E → H) =ᵐ[volume]
      fun x : E ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2)) • B.indicator (fun _ ↦ v) (x + h) := by
    filter_upwards [multiplicationOperator_ae (gaussianSymbol E) (translateEquiv E H h f),
      coeFn_gaussianSymbol (E := E),
      coeFn_translateEquiv h f,
      hqmp.ae_eq_comp (indicatorConstLp_coeFn (μ := volume) (p := 2) (s := B)
        (hs := hB_meas) (hμs := hB_fin) (c := v))] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx3 hx4
    rw [hx1, hx2, hx3, hx4]
  have hRHS : (⇑(translateEquiv E H h
      (multiplicationOperator (E := H) (gaussianSymbol E) f)) : E → H) =ᵐ[volume]
      fun x : E ↦ Complex.exp (-((‖x + h‖ : ℂ) ^ 2)) • B.indicator (fun _ ↦ v) (x + h) := by
    have hMf : (⇑(multiplicationOperator (E := H) (gaussianSymbol E) f) : E → H) =ᵐ[volume]
        fun y : E ↦ Complex.exp (-((‖y‖ : ℂ) ^ 2)) • B.indicator (fun _ ↦ v) y := by
      filter_upwards [multiplicationOperator_ae (gaussianSymbol E) f,
        coeFn_gaussianSymbol (E := E),
        indicatorConstLp_coeFn (μ := volume) (p := 2) (s := B)
          (hs := hB_meas) (hμs := hB_fin) (c := v)] with y hy1 hy2 hy3
      rw [hy1, hy2, hy3]
    filter_upwards [coeFn_translateEquiv h
        (multiplicationOperator (E := H) (gaussianSymbol E) f),
      hqmp.ae_eq_comp hMf] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1 hx2
    rw [hx1, hx2]
  have hae : ∀ᵐ x ∂(volume : Measure E),
      x ∈ Metric.ball (0 : E) (1 / 2 : ℝ) →
        Complex.exp (-((‖x‖ : ℂ) ^ 2)) • v = Complex.exp (-((‖x + h‖ : ℂ) ^ 2)) • v := by
    filter_upwards [hLHS.symm.trans (hEq.trans hRHS)] with x hx hxball
    have hxB : x + h ∈ B := by
      rw [Metric.mem_ball, dist_zero_right] at hxball ⊢
      have htri : ‖x + h‖ ≤ ‖x‖ + ‖h‖ := norm_add_le x h
      dsimp only [R]
      linarith
    simpa only [Set.indicator_of_mem hxB] using hx
  let lhsFun : E → H := fun x ↦ Complex.exp (-((‖x‖ : ℂ) ^ 2)) • v
  let rhsFun : E → H := fun x ↦ Complex.exp (-((‖x + h‖ : ℂ) ^ 2)) • v
  let W : Set E := Metric.ball (0 : E) (1 / 2 : ℝ) ∩ {x : E | lhsFun x ≠ rhsFun x}
  have hW_open : IsOpen W := by
    have hlhs_cont : Continuous lhsFun := by dsimp only [lhsFun]; fun_prop
    have hrhs_cont : Continuous rhsFun := by dsimp only [rhsFun]; fun_prop
    exact Metric.isOpen_ball.inter (isOpen_ne_fun hlhs_cont hrhs_cont)
  have h0_mem : (0 : E) ∈ W := by
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    rw [Set.mem_ofPred_eq]
    dsimp only [lhsFun, rhsFun]
    rw [zero_add]
    intro heq0
    have hsc : Complex.exp (-((‖(0 : E)‖ : ℂ) ^ 2)) = Complex.exp (-((‖h‖ : ℂ) ^ 2)) :=
      smul_left_injective ℂ hv heq0
    have hre : (1 : ℝ) = Real.exp (-‖h‖ ^ 2) := by
      have h1 : Complex.exp (-((‖(0 : E)‖ : ℂ) ^ 2)) = (1 : ℂ) := by simp
      have h2 : Complex.exp (-((‖h‖ : ℂ) ^ 2)) = (Real.exp (-‖h‖ ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1, h2] at hsc
      exact_mod_cast hsc
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hlt : Real.exp (-‖h‖ ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hW_ne_zero : (volume : Measure E) W ≠ 0 :=
    hW_open.measure_ne_zero volume ⟨0, h0_mem⟩
  have hW_zero : (volume : Measure E) W = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro x hx h_imp; exact hx.2 (h_imp hx.1)
  exact hW_ne_zero hW_zero

/-- Scalar `L²(E; ℂ)` specialization of
`not_isTranslationInvariant_multiplicationOperator_gaussianSymbol`, requiring only
`[Nontrivial E]`. -/
theorem not_isTranslationInvariant_multiplicationOperator_gaussianSymbol_complex
    [Nontrivial E] :
    ¬ IsTranslationInvariant
      (multiplicationOperator (E := ℂ) (gaussianSymbol E)) :=
  not_isTranslationInvariant_multiplicationOperator_gaussianSymbol

end Witnesses

end Lp

end MeasureTheory

end PaperLib
