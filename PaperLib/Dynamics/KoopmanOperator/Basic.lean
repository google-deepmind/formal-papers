module

public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.NumberTheory.Real.Irrational

/-!
# Deterministic $L^2$ and Stochastic Koopman Operators

This module develops the operator-theoretic foundations of deterministic and stochastic Koopman
operators:

1. **Deterministic $L^2(\mu)$ Koopman operators**: for any measure-preserving map `f : X → X` on
   `(X, μ)`, the Koopman linear isometry `MeasureTheory.koopmanL2` and bounded linear operator
   `MeasureTheory.koopmanL2CLM` on `Lp ℂ 2 μ`, together with norm preservation, inner-product
   preservation, positive iterate power laws `koopmanL2CLM_pow_apply`, autocorrelation integral
   identities (with conjugate linearity in the first slot), and the equivalence with
   `MeasureTheory.IsKoopmanEigenfunction` and `MeasureTheory.koopmanL2PointSpectrum`.
2. **Unitary Koopman operators for a.e.-invertible maps**: given a second measure-preserving map
   `g : X → X` with `f ∘ g =ᵐ[μ] id`, the isometric equivalence `MeasureTheory.koopmanL2Equiv`,
   unitarity `MeasureTheory.koopmanL2CLM_mem_unitary`, spectral localization
   `MeasureTheory.spectrum_koopmanL2CLM_subset_circle` inside `Metric.sphere (0 : ℂ) 1`, adjoint
   identification `MeasureTheory.adjoint_koopmanL2CLM`, and the unitary integer-power group action
   `MeasureTheory.koopmanL2ZPow`.
3. **Stochastic Koopman operators on bounded continuous observables**: for a probability space
   `(Ω, P)` and a measurable family of continuous self-maps `f : Ω → X → X` on a first-countable
   space `X`, the contractive continuous linear operator `MeasureTheory.stochasticKoopman` on
   `X →ᵇ 𝕜` (`[RCLike 𝕜]`), constant and unit preservation, real positivity and monotonicity, and
   Dirac specialization `MeasureTheory.stochasticKoopman_dirac`.
4. **Concrete witnesses**: the unitary Koopman operator of the irrational circle rotation by
   `√2` on `AddCircle (1 : ℝ)` (unitarity, unit-circle spectrum, Fourier eigenvalue
   `fourier 1 a ≠ 1`, and off-circle spectral exclusion), and the coin-flip swap/identity stochastic
   Koopman operator on `Fin 2` under `MeasureTheory.uniformFinTwoMeasure` (strict contractivity
   averaging `(1, -1)` to `0` while fixing constants).

## Main declarations

- `MeasureTheory.koopmanL2`, `MeasureTheory.koopmanL2CLM`, `MeasureTheory.koopmanL2CLM_pow_apply`,
  `MeasureTheory.inner_koopmanL2CLM_pow_left`, `MeasureTheory.inner_koopmanL2CLM_pow_right`,
  `MeasureTheory.inner_koopmanL2CLM_pow_self_left`,
  `MeasureTheory.inner_koopmanL2CLM_pow_self_right`,
  `MeasureTheory.koopmanL2CLM_smul_iff_isKoopmanEigenfunction`,
  `MeasureTheory.koopmanL2CLM_toLp_of_isKoopmanEigenfunction`,
  `MeasureTheory.mem_koopmanL2PointSpectrum_iff_eigenvalue_koopmanL2CLM`.
- `MeasureTheory.koopmanL2Equiv`, `MeasureTheory.koopmanL2CLM_mem_unitary`,
  `MeasureTheory.spectrum_koopmanL2CLM_subset_circle`, `MeasureTheory.adjoint_koopmanL2CLM`,
  `MeasureTheory.continuousLinearMap_adjoint_koopmanL2CLM`, `MeasureTheory.koopmanL2ZPow`.
- `MeasureTheory.stochasticKoopman`, `MeasureTheory.norm_stochasticKoopman_apply_le`,
  `MeasureTheory.norm_stochasticKoopman_le`, `MeasureTheory.stochasticKoopman_const`,
  `MeasureTheory.stochasticKoopman_one`, `MeasureTheory.stochasticKoopman_mono`,
  `MeasureTheory.stochasticKoopman_nonneg`, `MeasureTheory.stochasticKoopman_dirac`.
- `MeasureTheory.irrationalRotation_koopmanL2CLM_mem_unitary`,
  `MeasureTheory.irrationalRotation_koopmanL2CLM_spectrum_subset`,
  `MeasureTheory.irrationalRotation_koopmanL2CLM_fourier_one`,
  `MeasureTheory.irrationalRotation_koopmanL2CLM_two_not_mem_spectrum`,
  `MeasureTheory.stochasticKoopman_coinFlip_witness`,
  `MeasureTheory.exists_nontrivial_unitary_koopmanL2CLM`.

## References

* Maria Bou-Sakr-El-Tayar, Jason J. Bramburger, Matthew J. Colbrook, *Weighted Birkhoff Averages
  Accelerate Data-Driven Methods*, arXiv:2511.17772 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Deterministic $L^2(\mu)$ Koopman operators -/

section DeterministicKoopman

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **deterministic $L^2(\mu)$ Koopman operator** associated with a measure-preserving map
`f : X → X`, acting on `Lp ℂ 2 μ` by `φ ↦ φ ∘ f` as a `ℂ`-linear isometry. -/
noncomputable def koopmanL2 (f : X → X) (hf : MeasurePreserving f μ μ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ f hf

/-- Definitional unfolding of `MeasureTheory.koopmanL2`. -/
lemma koopmanL2_def (f : X → X) (hf : MeasurePreserving f μ μ) :
    koopmanL2 f hf = Lp.compMeasurePreservingₗᵢ ℂ f hf :=
  rfl

/-- Evaluation of `MeasureTheory.koopmanL2` on an `L²` function reduces to
`MeasureTheory.Lp.compMeasurePreserving`. -/
@[simp, grind =]
lemma koopmanL2_apply (f : X → X) (hf : MeasurePreserving f μ μ) (φ : Lp ℂ 2 μ) :
    koopmanL2 f hf φ = Lp.compMeasurePreserving f hf φ :=
  rfl

/-- Almost-everywhere evaluation of the `L²` Koopman operator: `⇑(koopmanL2 f hf φ) =ᵐ[μ] φ ∘ f`. -/
theorem coeFn_koopmanL2 (f : X → X) (hf : MeasurePreserving f μ μ) (φ : Lp ℂ 2 μ) :
    ⇑(koopmanL2 f hf φ) =ᵐ[μ] ⇑φ ∘ f :=
  Lp.coeFn_compMeasurePreserving φ hf

/-- The deterministic `L²` Koopman operator is norm-preserving: `‖koopmanL2 f hf φ‖ = ‖φ‖`. -/
theorem norm_koopmanL2_apply (f : X → X) (hf : MeasurePreserving f μ μ) (φ : Lp ℂ 2 μ) :
    ‖koopmanL2 f hf φ‖ = ‖φ‖ :=
  (koopmanL2 f hf).norm_map φ

/-- The deterministic `L²` Koopman operator preserves `L²` inner products. -/
theorem inner_koopmanL2_map_map (f : X → X) (hf : MeasurePreserving f μ μ) (φ ψ : Lp ℂ 2 μ) :
    ⟪koopmanL2 f hf φ, koopmanL2 f hf ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  (koopmanL2 f hf).inner_map_map φ ψ

/-- The deterministic $L^2(\mu)$ Koopman operator packaged as a bounded linear operator
`Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`. -/
noncomputable def koopmanL2CLM (f : X → X) (hf : MeasurePreserving f μ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (koopmanL2 f hf).toContinuousLinearMap

/-- Definitional unfolding of `MeasureTheory.koopmanL2CLM`. -/
lemma koopmanL2CLM_def (f : X → X) (hf : MeasurePreserving f μ μ) :
    koopmanL2CLM f hf = (koopmanL2 f hf).toContinuousLinearMap :=
  rfl

/-- Application of `MeasureTheory.koopmanL2CLM` agrees with `MeasureTheory.koopmanL2`. -/
lemma koopmanL2CLM_apply (f : X → X) (hf : MeasurePreserving f μ μ) (φ : Lp ℂ 2 μ) :
    koopmanL2CLM f hf φ = koopmanL2 f hf φ :=
  rfl

/-- Norm preservation for `MeasureTheory.koopmanL2CLM`. -/
@[simp]
theorem norm_koopmanL2CLM_apply (f : X → X) (hf : MeasurePreserving f μ μ) (φ : Lp ℂ 2 μ) :
    ‖koopmanL2CLM f hf φ‖ = ‖φ‖ :=
  norm_koopmanL2_apply f hf φ

/-- The operator norm of `MeasureTheory.koopmanL2CLM f hf` is at most `1`. -/
theorem norm_koopmanL2CLM_le (f : X → X) (hf : MeasurePreserving f μ μ) :
    ‖koopmanL2CLM f hf‖ ≤ 1 :=
  (koopmanL2 f hf).norm_toContinuousLinearMap_le

/-- The identity map induces the identity continuous linear operator on `Lp ℂ 2 μ`. -/
@[simp]
theorem koopmanL2CLM_id :
    koopmanL2CLM (id : X → X) (MeasurePreserving.id μ) = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext φ
  simp [koopmanL2CLM_apply]

/-- Contravariant composition law for `MeasureTheory.koopmanL2CLM`. -/
theorem koopmanL2CLM_comp {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) :
    koopmanL2CLM (f ∘ g) (hf.comp hg) = (koopmanL2CLM g hg).comp (koopmanL2CLM f hf) := by
  ext1 φ
  rw [ContinuousLinearMap.comp_apply, koopmanL2CLM_apply, koopmanL2CLM_apply,
    koopmanL2CLM_apply, koopmanL2_apply, koopmanL2_apply, koopmanL2_apply,
    Lp.compMeasurePreserving_comp_apply φ hf hg]

/-- Positive integer powers of `MeasureTheory.koopmanL2CLM f hf` act as the Koopman operator of
the `n`-fold iterate `f^[n]`. -/
theorem koopmanL2CLM_pow_apply (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ : Lp ℂ 2 μ) :
    (koopmanL2CLM f hf ^ n) φ = koopmanL2 (f^[n]) (hf.iterate n) φ := by
  induction n with
  | zero =>
    simp [koopmanL2_apply]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    simp only [koopmanL2CLM_apply, koopmanL2_apply]
    have hcomp :
        Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving (f^[n]) (hf.iterate n) φ) =
          Lp.compMeasurePreserving ((f^[n]) ∘ f) ((hf.iterate n).comp hf) φ :=
      (Lp.compMeasurePreserving_comp_apply φ (hf.iterate n) hf).symm
    rw [hcomp]
    congr 1

/-- Almost-everywhere evaluation of powers `(koopmanL2CLM f hf ^ n) φ =ᵐ[μ] φ ∘ f^[n]`. -/
theorem coeFn_koopmanL2CLM_pow (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ : Lp ℂ 2 μ) :
    ⇑((koopmanL2CLM f hf ^ n) φ) =ᵐ[μ] ⇑φ ∘ f^[n] := by
  rw [koopmanL2CLM_pow_apply]
  exact coeFn_koopmanL2 (f^[n]) (hf.iterate n) φ

/-- Every nonnegative power of `MeasureTheory.koopmanL2CLM f hf` is norm-preserving. -/
@[simp]
theorem norm_koopmanL2CLM_pow_apply (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ : Lp ℂ 2 μ) :
    ‖(koopmanL2CLM f hf ^ n) φ‖ = ‖φ‖ := by
  rw [koopmanL2CLM_pow_apply, norm_koopmanL2_apply]

/-- Integral representation of the `L²` inner product `⟪(koopmanL2CLM f hf ^ n) φ, ψ⟫_ℂ`,
accounting for Mathlib's conjugate-linearity in the first argument. -/
theorem inner_koopmanL2CLM_pow_left (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ ψ : Lp ℂ 2 μ) :
    ⟪(koopmanL2CLM f hf ^ n) φ, ψ⟫_ℂ =
      ∫ x, star ((φ : X → ℂ) (f^[n] x)) * (ψ : X → ℂ) x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_koopmanL2CLM_pow f hf n φ] with x hx
  rw [hx, Function.comp_apply, RCLike.inner_apply, Complex.star_def, mul_comm]

/-- Integral representation of the `L²` inner product `⟪φ, (koopmanL2CLM f hf ^ n) ψ⟫_ℂ`,
accounting for Mathlib's conjugate-linearity in the first argument. -/
theorem inner_koopmanL2CLM_pow_right (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ ψ : Lp ℂ 2 μ) :
    ⟪φ, (koopmanL2CLM f hf ^ n) ψ⟫_ℂ =
      ∫ x, star ((φ : X → ℂ) x) * (ψ : X → ℂ) (f^[n] x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_koopmanL2CLM_pow f hf n ψ] with x hx
  rw [hx, Function.comp_apply, RCLike.inner_apply, Complex.star_def, mul_comm]

/-- Autocorrelation integral identity `⟪(koopmanL2CLM f hf ^ n) φ, φ⟫_ℂ` in the first slot. -/
theorem inner_koopmanL2CLM_pow_self_left (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ : Lp ℂ 2 μ) :
    ⟪(koopmanL2CLM f hf ^ n) φ, φ⟫_ℂ =
      ∫ x, star ((φ : X → ℂ) (f^[n] x)) * (φ : X → ℂ) x ∂μ :=
  inner_koopmanL2CLM_pow_left f hf n φ φ

/-- Autocorrelation integral identity `⟪φ, (koopmanL2CLM f hf ^ n) φ⟫_ℂ` in the second slot. -/
theorem inner_koopmanL2CLM_pow_self_right (f : X → X) (hf : MeasurePreserving f μ μ) (n : ℕ)
    (φ : Lp ℂ 2 μ) :
    ⟪φ, (koopmanL2CLM f hf ^ n) φ⟫_ℂ =
      ∫ x, star ((φ : X → ℂ) x) * (φ : X → ℂ) (f^[n] x) ∂μ :=
  inner_koopmanL2CLM_pow_right f hf n φ φ

/-- Every nonzero `L²` eigenvector of `MeasureTheory.koopmanL2CLM f hf` defines a measurable
Koopman eigenfunction in the sense of `MeasureTheory.IsKoopmanEigenfunction`. -/
theorem isKoopmanEigenfunction_of_koopmanL2CLM_smul (f : X → X) (hf : MeasurePreserving f μ μ)
    {c : ℂ} {φ : Lp ℂ 2 μ} (hφ0 : φ ≠ 0) (hφ : koopmanL2CLM f hf φ = c • φ) :
    IsKoopmanEigenfunction f μ c φ :=
  hf.isKoopmanEigenfunction_of_koopman_smul hφ0 hφ

/-- A nonzero `L²` element `φ : Lp ℂ 2 μ` is an eigenvector of `koopmanL2CLM f hf` with eigenvalue
`c` if and only if its representative is a measurable Koopman eigenfunction with eigenvalue `c`. -/
theorem koopmanL2CLM_smul_iff_isKoopmanEigenfunction (f : X → X) (hf : MeasurePreserving f μ μ)
    {c : ℂ} {φ : Lp ℂ 2 μ} (hφ0 : φ ≠ 0) :
    koopmanL2CLM f hf φ = c • φ ↔ IsKoopmanEigenfunction f μ c φ := by
  refine ⟨isKoopmanEigenfunction_of_koopmanL2CLM_smul f hf hφ0, fun h ↦ Lp.ext_iff.mpr ?_⟩
  have hcomp : ⇑(koopmanL2CLM f hf φ) =ᵐ[μ] ⇑φ ∘ f := coeFn_koopmanL2 f hf φ
  have hsmul : ⇑(c • φ) =ᵐ[μ] fun x ↦ c * φ x := Lp.coeFn_smul c φ
  exact hcomp.trans (h.comp_ae_eq.trans hsmul.symm)

/-- Any square-integrable measurable Koopman eigenfunction `φ : X → ℂ` yields a nonzero
eigenvector `hφ2.toLp φ` of `MeasureTheory.koopmanL2CLM f hf`. -/
theorem koopmanL2CLM_toLp_of_isKoopmanEigenfunction (f : X → X) (hf : MeasurePreserving f μ μ)
    {c : ℂ} {φ : X → ℂ} (hφ : IsKoopmanEigenfunction f μ c φ) (hφ2 : MemLp φ 2 μ) :
    hφ2.toLp φ ≠ 0 ∧ koopmanL2CLM f hf (hφ2.toLp φ) = c • hφ2.toLp φ := by
  refine ⟨fun h0 ↦ hφ.not_ae_eq_zero ?_, Lp.ext_iff.mpr ?_⟩
  · exact hφ2.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
  · have hcomp := (coeFn_koopmanL2 f hf (hφ2.toLp φ)).trans
      (hf.quasiMeasurePreserving.ae_eq_comp hφ2.coeFn_toLp)
    have hsmul : ⇑(c • hφ2.toLp φ) =ᵐ[μ] fun x ↦ c * φ x :=
      (Lp.coeFn_smul c (hφ2.toLp φ)).trans
        (hφ2.coeFn_toLp.mono fun _ hx ↦ congrArg (c * ·) hx)
    exact hcomp.trans (hφ.comp_ae_eq.trans hsmul.symm)

/-- Membership in `MeasureTheory.koopmanL2PointSpectrum` is equivalent to `Module.End.HasEigenvalue`
for `MeasureTheory.koopmanL2CLM f hf`. -/
theorem mem_koopmanL2PointSpectrum_iff_eigenvalue_koopmanL2CLM (f : X → X)
    (hf : MeasurePreserving f μ μ) {c : ℂ} :
    c ∈ koopmanL2PointSpectrum f μ hf ↔
      Module.End.HasEigenvalue (koopmanL2CLM f hf).toLinearMap c :=
  mem_koopmanL2PointSpectrum_iff_hasEigenvalue hf

/-- Membership in `MeasureTheory.koopmanL2PointSpectrum` expressed directly in terms of
`MeasureTheory.koopmanL2CLM`. -/
theorem mem_koopmanL2PointSpectrum_iff_koopmanL2CLM_smul (f : X → X)
    (hf : MeasurePreserving f μ μ) {c : ℂ} :
    c ∈ koopmanL2PointSpectrum f μ hf ↔ ∃ φ : Lp ℂ 2 μ, φ ≠ 0 ∧ koopmanL2CLM f hf φ = c • φ :=
  mem_koopmanL2PointSpectrum_iff

end DeterministicKoopman

/-! ### 2. Unitary Koopman operators for a.e.-invertible maps -/

section UnitaryKoopman

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **unitary $L^2(\mu)$ Koopman isometric equivalence** induced by a pair of measure-preserving
maps `f, g : X → X` with `f ∘ g =ᵐ[μ] id`. -/
noncomputable def koopmanL2Equiv {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ hf hg hfg

/-- Definitional unfolding of `MeasureTheory.koopmanL2Equiv`. -/
lemma koopmanL2Equiv_def {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanL2Equiv hf hg hfg = Lp.compMeasurePreservingₗᵢEquiv ℂ hf hg hfg :=
  rfl

/-- Application of `MeasureTheory.koopmanL2Equiv` reduces to precomposition by `f`. -/
@[simp, grind =]
lemma koopmanL2Equiv_apply {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanL2Equiv hf hg hfg φ = Lp.compMeasurePreserving f hf φ :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ hf hg hfg φ

/-- Application of the inverse `(koopmanL2Equiv hf hg hfg).symm` reduces to precomposition by
`g`. -/
@[simp, grind =]
lemma koopmanL2Equiv_symm_apply {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    (koopmanL2Equiv hf hg hfg).symm φ = Lp.compMeasurePreserving g hg φ :=
  Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ hf hg hfg φ

/-- Coercing `MeasureTheory.koopmanL2Equiv` to continuous linear maps recovers
`MeasureTheory.koopmanL2CLM f hf`. -/
theorem koopmanL2Equiv_toContinuousLinearMap {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    (koopmanL2Equiv hf hg hfg : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM f hf := by
  ext φ
  simp [koopmanL2CLM_apply]

/-- Coercing `(koopmanL2Equiv hf hg hfg).symm` to continuous linear maps recovers
`MeasureTheory.koopmanL2CLM g hg`. -/
theorem koopmanL2Equiv_symm_toContinuousLinearMap {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    ((koopmanL2Equiv hf hg hfg).symm : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM g hg := by
  ext φ
  simp [koopmanL2CLM_apply]

/-- When `f, g : X → X` are measure-preserving and `f ∘ g =ᵐ[μ] id`, the Koopman operator
`MeasureTheory.koopmanL2CLM f hf` is unitary in `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`. -/
theorem koopmanL2CLM_mem_unitary {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanL2CLM f hf ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  let u := Unitary.linearIsometryEquiv.symm (koopmanL2Equiv hf hg hfg)
  have hu : (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM f hf :=
    (Unitary.coe_symm_linearIsometryEquiv_apply _).trans
      (koopmanL2Equiv_toContinuousLinearMap hf hg hfg)
  exact hu ▸ u.property

/-- The complex spectrum of the Koopman operator of an a.e.-invertible measure-preserving map
is contained in the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem spectrum_koopmanL2CLM_subset_circle {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    spectrum ℂ (koopmanL2CLM f hf) ⊆ Metric.sphere (0 : ℂ) 1 :=
  spectrum.subset_circle_of_unitary (koopmanL2CLM_mem_unitary hf hg hfg)

/-- The `⋆`-adjoint of `MeasureTheory.koopmanL2CLM f hf` is `MeasureTheory.koopmanL2CLM g hg`
whenever `f ∘ g =ᵐ[μ] id`. -/
theorem adjoint_koopmanL2CLM {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    star (koopmanL2CLM f hf) = koopmanL2CLM g hg := by
  rw [← koopmanL2Equiv_toContinuousLinearMap hf hg hfg, LinearIsometryEquiv.star_eq_symm,
    koopmanL2Equiv_symm_toContinuousLinearMap hf hg hfg]

/-- The Hilbert-space adjoint `ContinuousLinearMap.adjoint (koopmanL2CLM f hf)` equals
`MeasureTheory.koopmanL2CLM g hg`. -/
theorem continuousLinearMap_adjoint_koopmanL2CLM {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    ContinuousLinearMap.adjoint (koopmanL2CLM f hf) = koopmanL2CLM g hg :=
  (ContinuousLinearMap.star_eq_adjoint (koopmanL2CLM f hf)).symm.trans
    (adjoint_koopmanL2CLM hf hg hfg)

/-- Inner-product adjoint identity `⟪koopmanL2CLM f hf φ, ψ⟫_ℂ = ⟪φ, koopmanL2CLM g hg ψ⟫_ℂ`. -/
theorem inner_koopmanL2CLM_left_eq_right {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ ψ : Lp ℂ 2 μ) :
    ⟪koopmanL2CLM f hf φ, ψ⟫_ℂ = ⟪φ, koopmanL2CLM g hg ψ⟫_ℂ := by
  rw [← continuousLinearMap_adjoint_koopmanL2CLM hf hg hfg,
    ContinuousLinearMap.adjoint_inner_right]

/-- Right-inverse product identity `koopmanL2CLM f hf * koopmanL2CLM g hg = 1`. -/
theorem koopmanL2CLM_mul_adjoint {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanL2CLM f hf * koopmanL2CLM g hg = 1 := by
  rw [← adjoint_koopmanL2CLM hf hg hfg]
  exact Unitary.mul_star_self_of_mem (koopmanL2CLM_mem_unitary hf hg hfg)

/-- Left-inverse product identity `koopmanL2CLM g hg * koopmanL2CLM f hf = 1`. -/
theorem adjoint_mul_koopmanL2CLM {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanL2CLM g hg * koopmanL2CLM f hf = 1 := by
  rw [← adjoint_koopmanL2CLM hf hg hfg]
  exact Unitary.star_mul_self_of_mem (koopmanL2CLM_mem_unitary hf hg hfg)

/-- Integer powers of the unitary Koopman operator `(⟨koopmanL2CLM f hf, ...⟩ : unitary _) ^ n`. -/
noncomputable def koopmanL2ZPow {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℤ) :
    unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (⟨koopmanL2CLM f hf, koopmanL2CLM_mem_unitary hf hg hfg⟩ :
    unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ^ n

/-- Definitional unfolding of `MeasureTheory.koopmanL2ZPow`. -/
lemma koopmanL2ZPow_def {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℤ) :
    koopmanL2ZPow hf hg hfg n =
      (⟨koopmanL2CLM f hf, koopmanL2CLM_mem_unitary hf hg hfg⟩ :
        unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ^ n :=
  rfl

/-- At exponent `0`, `MeasureTheory.koopmanL2ZPow` equals `1`. -/
@[simp, grind =]
lemma koopmanL2ZPow_zero {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanL2ZPow hf hg hfg 0 = 1 :=
  zpow_zero _

/-- At exponent `1`, `MeasureTheory.koopmanL2ZPow` coerces to `MeasureTheory.koopmanL2CLM f hf`. -/
@[simp]
lemma coe_koopmanL2ZPow_one {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    (koopmanL2ZPow hf hg hfg 1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM f hf := by
  rw [koopmanL2ZPow_def, zpow_one]

/-- At exponent `-1`, `MeasureTheory.koopmanL2ZPow` coerces to `MeasureTheory.koopmanL2CLM g hg`. -/
@[simp]
lemma coe_koopmanL2ZPow_neg_one {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    (koopmanL2ZPow hf hg hfg (-1) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM g hg := by
  rw [koopmanL2ZPow_def, zpow_neg_one, ← Unitary.star_eq_inv, Unitary.coe_star]
  exact adjoint_koopmanL2CLM hf hg hfg

/-- Group homomorphism law `U^{m + n} = U^m U^n` for `MeasureTheory.koopmanL2ZPow`. -/
theorem koopmanL2ZPow_add {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (m n : ℤ) :
    koopmanL2ZPow hf hg hfg (m + n) =
      koopmanL2ZPow hf hg hfg m * koopmanL2ZPow hf hg hfg n :=
  zpow_add _ m n

/-- Nonnegative integer powers of `MeasureTheory.koopmanL2ZPow` agree with
`koopmanL2CLM f hf ^ n`. -/
theorem coe_koopmanL2ZPow_ofNat {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℕ) :
    (koopmanL2ZPow hf hg hfg (n : ℤ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM f hf ^ n := by
  rw [koopmanL2ZPow_def, zpow_natCast]
  rfl

/-- Negative integer powers of `MeasureTheory.koopmanL2ZPow` agree with
`koopmanL2CLM g hg ^ n`. -/
theorem coe_koopmanL2ZPow_neg_ofNat {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℕ) :
    (koopmanL2ZPow hf hg hfg (-(n : ℤ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM g hg ^ n := by
  rw [koopmanL2ZPow_def, zpow_neg, zpow_natCast, ← Unitary.star_eq_inv, Unitary.coe_star,
    SubmonoidClass.coe_pow]
  rw [star_pow, adjoint_koopmanL2CLM hf hg hfg]

/-- Every integer power of the unitary Koopman operator is norm-preserving. -/
theorem norm_koopmanL2ZPow_apply {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℤ) (φ : Lp ℂ 2 μ) :
    ‖(koopmanL2ZPow hf hg hfg n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ‖ = ‖φ‖ :=
  Unitary.norm_map _ φ

/-- Every integer power of the unitary Koopman operator has spectrum contained in the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem spectrum_koopmanL2ZPow_subset_circle {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℤ) :
    spectrum ℂ (koopmanL2ZPow hf hg hfg n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ⊆ Metric.sphere (0 : ℂ) 1 :=
  Unitary.spectrum_subset_circle (koopmanL2ZPow hf hg hfg n)

/-- Every `L²` eigenvalue of `MeasureTheory.koopmanL2CLM f hf` belongs to `spectrum ℂ`. -/
theorem mem_spectrum_of_koopmanL2CLM_eigenvalue (f : X → X) (hf : MeasurePreserving f μ μ)
    {c : ℂ} {φ : Lp ℂ 2 μ} (hφ0 : φ ≠ 0) (hφ : koopmanL2CLM f hf φ = c • φ) :
    c ∈ spectrum ℂ (koopmanL2CLM f hf) := by
  rw [spectrum.mem_iff]
  intro hunit
  rcases hunit with ⟨u, hu⟩
  have hker : (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) c - koopmanL2CLM f hf) φ = 0 := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hφ, sub_self]
  have hu0 : (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ = 0 := hu.symm ▸ hker
  have hphi0 : φ = 0 := by
    calc
      φ = (u.inv * (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) φ := by
        rw [u.inv_val, one_apply_eq_self]
      _ = u.inv ((u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ) := rfl
      _ = 0 := by rw [hu0, map_zero]
  exact hφ0 hphi0

end UnitaryKoopman

/-! ### 3. Stochastic Koopman operator on bounded continuous observables -/

section StochasticKoopmanHelpers

private lemma stronglyMeasurable_bcf_comp {𝕜 X Ω : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω] (f : Ω → X → X)
    (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) (φ : X →ᵇ 𝕜) (x : X) :
    StronglyMeasurable (fun ω ↦ φ (f ω x)) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
  exact φ.continuous.stronglyMeasurable.comp_measurable (hf_meas x)

private lemma integrable_bcf_comp {𝕜 X Ω : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → X → X) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    (φ : X →ᵇ 𝕜) (x : X) :
    Integrable (fun ω ↦ φ (f ω x)) P :=
  Integrable.of_bound (stronglyMeasurable_bcf_comp f hf_meas φ x).aestronglyMeasurable ‖φ‖
    (Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm (f ω x))

private lemma norm_integral_bcf_comp_le {𝕜 X Ω : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X → X} {φ : X →ᵇ 𝕜}
    {x : X} :
    ‖∫ ω, φ (f ω x) ∂P‖ ≤ ‖φ‖ :=
  (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm (f ω x))).trans_eq (by simp)

end StochasticKoopmanHelpers

section StochasticKoopman

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [TopologicalSpace X] [FirstCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]

/-- The **stochastic Koopman operator** on bounded continuous observables `X →ᵇ 𝕜` induced by a
probability measure `P` on `Ω` and a random family of continuous self-maps `f : Ω → X → X` with
measurable evaluation maps `ω ↦ f ω x`, sending `φ` to `x ↦ ∫ ω, φ (f ω x) ∂P`. -/
noncomputable def stochasticKoopman (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) :
    (X →ᵇ 𝕜) →L[𝕜] (X →ᵇ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x ↦ ∫ ω, φ (f ω x) ∂P)
          (by
            have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
            exact continuous_of_dominated
              (fun x ↦ (φ.continuous.stronglyMeasurable.comp_measurable
                (hf_meas x)).aestronglyMeasurable)
              (fun _ ↦ Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm (f ω _))
              (integrable_const ‖φ‖)
              (Eventually.of_forall fun ω ↦ φ.continuous.comp (hf_cont ω)))
          ‖φ‖
          (fun x ↦ (norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm (f ω x))).trans_eq (by simp))
      map_add' := fun φ ψ ↦ by
        have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
        have hint : ∀ (η : X →ᵇ 𝕜) (x : X), Integrable (fun ω ↦ η (f ω x)) P := fun η x ↦
          Integrable.of_bound
            (η.continuous.stronglyMeasurable.comp_measurable (hf_meas x)).aestronglyMeasurable
            ‖η‖ (Eventually.of_forall fun ω ↦ η.norm_coe_le_norm (f ω x))
        ext x
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply]
        exact integral_add (hint φ x) (hint ψ x)
      map_smul' := fun c φ ↦ by
        ext x
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply,
          RingHom.id_apply]
        exact integral_smul c (fun ω ↦ φ (f ω x)) }
    1
    (fun φ ↦ by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg φ)
        (fun x ↦ (norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm (f ω x))).trans_eq (by simp)))

/-- Definitional expansion of `MeasureTheory.stochasticKoopman` as a function `X → 𝕜`. -/
lemma stochasticKoopman_def (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    (φ : X →ᵇ 𝕜) :
    (stochasticKoopman P f hf_cont hf_meas φ : X → 𝕜) = fun x ↦ ∫ ω, φ (f ω x) ∂P :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.stochasticKoopman`:
`stochasticKoopman P f hf_cont hf_meas φ x = ∫ ω, φ (f ω x) ∂P`. -/
@[simp, grind =]
lemma stochasticKoopman_apply (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    (φ : X →ᵇ 𝕜) (x : X) :
    stochasticKoopman P f hf_cont hf_meas φ x = ∫ ω, φ (f ω x) ∂P :=
  rfl

/-- Contractivity of `MeasureTheory.stochasticKoopman` on bounded continuous observables:
`‖stochasticKoopman P f hf_cont hf_meas φ‖ ≤ ‖φ‖`. -/
theorem norm_stochasticKoopman_apply_le (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    (φ : X →ᵇ 𝕜) :
    ‖stochasticKoopman P f hf_cont hf_meas φ‖ ≤ ‖φ‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg φ)).2 fun _ ↦ by
    rw [stochasticKoopman_apply]
    exact norm_integral_bcf_comp_le

/-- The operator norm of `MeasureTheory.stochasticKoopman` is at most `1`. -/
theorem norm_stochasticKoopman_le (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) :
    ‖stochasticKoopman (𝕜 := 𝕜) P f hf_cont hf_meas‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `MeasureTheory.stochasticKoopman` fixes every constant observable. -/
theorem stochasticKoopman_const (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) (c : 𝕜) :
    stochasticKoopman P f hf_cont hf_meas (BoundedContinuousFunction.const X c) =
      BoundedContinuousFunction.const X c := by
  ext x
  simp

/-- `MeasureTheory.stochasticKoopman` fixes the unit constant `1 : X →ᵇ 𝕜`. -/
@[simp]
theorem stochasticKoopman_one (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) :
    stochasticKoopman (𝕜 := 𝕜) P f hf_cont hf_meas 1 = 1 :=
  stochasticKoopman_const P f hf_cont hf_meas 1

/-- Over `ℝ`, `MeasureTheory.stochasticKoopman` is monotone with respect to the pointwise order. -/
theorem stochasticKoopman_mono (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    {φ ψ : X →ᵇ ℝ} (hφψ : φ ≤ ψ) :
    stochasticKoopman P f hf_cont hf_meas φ ≤ stochasticKoopman P f hf_cont hf_meas ψ := by
  intro x
  change (∫ ω, φ (f ω x) ∂P) ≤ ∫ ω, ψ (f ω x) ∂P
  exact integral_mono (integrable_bcf_comp P f hf_meas φ x)
    (integrable_bcf_comp P f hf_meas ψ x) fun ω ↦ hφψ (f ω x)

/-- Over `ℝ`, `MeasureTheory.stochasticKoopman` preserves nonnegativity (`0 ≤ φ → 0 ≤ P_K φ`). -/
theorem stochasticKoopman_nonneg (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    {φ : X →ᵇ ℝ} (hφ : 0 ≤ φ) :
    0 ≤ stochasticKoopman P f hf_cont hf_meas φ := by
  intro x
  change (0 : ℝ) ≤ ∫ ω, φ (f ω x) ∂P
  exact integral_nonneg fun ω ↦ hφ (f ω x)

/-- Deterministic specialization: for a Dirac noise distribution `Measure.dirac ω₀`,
`MeasureTheory.stochasticKoopman` reduces to deterministic pullback by `f ω₀`. -/
theorem stochasticKoopman_dirac (ω₀ : Ω) (f : Ω → X → X) (hf_cont : ∀ ω, Continuous (f ω))
    (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) (φ : X →ᵇ 𝕜) :
    stochasticKoopman (Measure.dirac ω₀) f hf_cont hf_meas φ =
      φ.compContinuous ⟨f ω₀, hf_cont ω₀⟩ := by
  ext x
  rw [stochasticKoopman_apply, integral_dirac' _ ω₀ (stronglyMeasurable_bcf_comp f hf_meas φ x),
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]

/-- Pointwise deterministic specialization of `MeasureTheory.stochasticKoopman` at `Measure.dirac`.
-/
theorem stochasticKoopman_dirac_apply (ω₀ : Ω) (f : Ω → X → X) (hf_cont : ∀ ω, Continuous (f ω))
    (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) (φ : X →ᵇ 𝕜) (x : X) :
    stochasticKoopman (Measure.dirac ω₀) f hf_cont hf_meas φ x = φ (f ω₀ x) := by
  rw [stochasticKoopman_dirac]
  rfl

/-- Iterates of `MeasureTheory.stochasticKoopman` remain contractions on `X →ᵇ 𝕜`. -/
theorem norm_stochasticKoopman_pow_apply_le (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → X → X) (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    (n : ℕ) (φ : X →ᵇ 𝕜) :
    ‖(stochasticKoopman P f hf_cont hf_meas ^ n) φ‖ ≤ ‖φ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_stochasticKoopman_apply_le P f hf_cont hf_meas _).trans ih

/-- Iterates of `MeasureTheory.stochasticKoopman` fix `1 : X →ᵇ 𝕜`. -/
theorem stochasticKoopman_pow_one (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) (n : ℕ) :
    (stochasticKoopman (𝕜 := 𝕜) P f hf_cont hf_meas ^ n) 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, stochasticKoopman_one]

/-- Over `ℝ`, iterates of `MeasureTheory.stochasticKoopman` preserve nonnegativity. -/
theorem stochasticKoopman_pow_nonneg (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X → X)
    (hf_cont : ∀ ω, Continuous (f ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x)) (n : ℕ)
    {φ : X →ᵇ ℝ} (hφ : 0 ≤ φ) :
    0 ≤ (stochasticKoopman P f hf_cont hf_meas ^ n) φ := by
  induction n with
  | zero => simpa using hφ
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact stochasticKoopman_nonneg P f hf_cont hf_meas ih

end StochasticKoopman

/-! ### 4. Concrete witnesses -/

section Witnesses

private lemma addOrderOf_sqrtTwo_unitAddCircle :
    addOrderOf (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq
  rw [div_one] at hq
  exact irrational_sqrt_two ⟨q, hq⟩

private lemma sqrtTwo_unitAddCircle_ne_zero :
    (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))) ≠ 0 := fun h0 ↦ by
  have h := addOrderOf_sqrtTwo_unitAddCircle
  simp [h0] at h

private lemma fourier_one_sqrtTwo_ne_one :
    @AddCircle.fourier 1 1 ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 1 := by
  intro hc1
  exact sqrtTwo_unitAddCircle_ne_zero <|
    AddCircle.injective_toCircle one_ne_zero <| Subtype.ext <| by
      simpa only [AddCircle.fourier_one] using hc1.trans (@AddCircle.fourier_eval_zero 1 1).symm

/-- **Unitarity witness for irrational circle rotation**: the `L²` Koopman operator of rotation by
`√2` on `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` is unitary. -/
theorem irrationalRotation_koopmanL2CLM_mem_unitary :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    koopmanL2CLM (a + ·) (measurePreserving_add_left AddCircle.haarAddCircle a) ∈
      unitary (Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) →L[ℂ]
        Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) := by
  intro a
  exact koopmanL2CLM_mem_unitary
    (measurePreserving_add_left AddCircle.haarAddCircle a)
    (measurePreserving_add_left AddCircle.haarAddCircle (-a))
    (Eventually.of_forall fun x ↦ by simp)

/-- **Unit-circle spectrum witness for irrational circle rotation**: the spectrum of the Koopman
operator of rotation by `√2` on `AddCircle (1 : ℝ)` is contained in `Metric.sphere (0 : ℂ) 1`. -/
theorem irrationalRotation_koopmanL2CLM_spectrum_subset :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    spectrum ℂ
        (koopmanL2CLM (a + ·)
          (measurePreserving_add_left AddCircle.haarAddCircle a)) ⊆
      Metric.sphere (0 : ℂ) 1 := by
  intro a
  exact spectrum.subset_circle_of_unitary irrationalRotation_koopmanL2CLM_mem_unitary

/-- **Fourier eigenvalue witness for irrational circle rotation**: `fourierLp 2 1` is a nonzero
eigenvector of the Koopman operator of rotation by `√2` on `AddCircle (1 : ℝ)` with eigenvalue
`fourier 1 a ≠ 1` lying in `spectrum ℂ`. -/
theorem irrationalRotation_koopmanL2CLM_fourier_one :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    let U := koopmanL2CLM (a + ·)
      (measurePreserving_add_left AddCircle.haarAddCircle a)
    AddCircle.fourierLp (T := 1) 2 1 ≠ 0 ∧
      U (AddCircle.fourierLp (T := 1) 2 1) =
        @AddCircle.fourier 1 1 a • AddCircle.fourierLp (T := 1) 2 1 ∧
      @AddCircle.fourier 1 1 a ≠ 1 ∧
      @AddCircle.fourier 1 1 a ∈ spectrum ℂ U := by
  intro a U
  have hne : AddCircle.fourierLp (T := 1) 2 1 ≠ 0 := by
    intro h0
    have hnorm := (AddCircle.orthonormal_fourier (T := 1)).1 (1 : ℤ)
    simp [h0] at hnorm
  have heig : U (AddCircle.fourierLp (T := 1) 2 1) =
      @AddCircle.fourier 1 1 a • AddCircle.fourierLp (T := 1) 2 1 := by
    simpa [U, koopmanL2CLM_apply, koopmanL2_def] using
      AddCircle.compMeasurePreservingₗᵢ_fourierLp (p := 1) a 1
  exact ⟨hne, heig, fourier_one_sqrtTwo_ne_one,
    mem_spectrum_of_koopmanL2CLM_eigenvalue _ _ hne heig⟩

/-- **Spectral exclusion witness for irrational circle rotation**: `2 ∉ spectrum ℂ U` because
`‖(2 : ℂ)‖ ≠ 1` and `spectrum ℂ U ⊆ Metric.sphere (0 : ℂ) 1`. -/
theorem irrationalRotation_koopmanL2CLM_two_not_mem_spectrum :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    (2 : ℂ) ∉ spectrum ℂ
      (koopmanL2CLM (a + ·)
        (measurePreserving_add_left AddCircle.haarAddCircle a)) := by
  intro a hmem
  have hs := irrationalRotation_koopmanL2CLM_spectrum_subset hmem
  rw [Metric.mem_sphere, dist_zero_right] at hs
  norm_num at hs

/-- **Combined domain-authentic unitary Koopman witness**: on `AddCircle (1 : ℝ)` with
`AddCircle.haarAddCircle`, rotation by `√2` yields a nontrivial infinite-dimensional probability
space whose Koopman operator is unitary with spectrum in `Metric.sphere 0 1`, possesses a
nontrivial eigenvalue `c ≠ 1` in `spectrum ℂ`, and excludes `2`. -/
theorem exists_nontrivial_unitary_koopmanL2CLM :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (f : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      (hf : MeasurePreserving f μ μ) (c : ℂ),
      Nontrivial (AddCircle (1 : ℝ)) ∧ IsProbabilityMeasure μ ∧
        1 < Module.rank ℂ (Lp ℂ 2 μ) ∧
        koopmanL2CLM f hf ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∧
        spectrum ℂ (koopmanL2CLM f hf) ⊆ Metric.sphere (0 : ℂ) 1 ∧
        c ≠ 1 ∧ c ∈ spectrum ℂ (koopmanL2CLM f hf) ∧
        (2 : ℂ) ∉ spectrum ℂ (koopmanL2CLM f hf) := by
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := ⟨⟨0, a, sqrtTwo_unitAddCircle_ne_zero.symm⟩⟩
  have hrank : 1 < Module.rank ℂ (Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :=
    lt_of_lt_of_le Cardinal.one_lt_aleph0
      ((AddCircle.orthonormal_fourier (T := 1)).linearIndependent.aleph0_le_rank)
  obtain ⟨_, _, hne1, hspec⟩ := irrationalRotation_koopmanL2CLM_fourier_one
  exact ⟨@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩, (a + ·),
    measurePreserving_add_left AddCircle.haarAddCircle a,
    @AddCircle.fourier 1 1 a, hnt, inferInstance, hrank,
    irrationalRotation_koopmanL2CLM_mem_unitary,
    irrationalRotation_koopmanL2CLM_spectrum_subset,
    hne1, hspec, irrationalRotation_koopmanL2CLM_two_not_mem_spectrum⟩

/-- Random coin-flip transition family on `Fin 2`: outcome `0` applies the identity `x ↦ x` and
outcome `1` applies the swap `x ↦ 1 - x`. -/
def coinFlipStep (ω x : Fin 2) : Fin 2 :=
  if ω = 0 then x else 1 - x

/-- Definitional unfolding of `MeasureTheory.coinFlipStep`. -/
lemma coinFlipStep_def (ω x : Fin 2) :
    coinFlipStep ω x = if ω = 0 then x else 1 - x :=
  rfl

/-- At coin outcome `0`, `MeasureTheory.coinFlipStep 0` is the identity `x ↦ x`. -/
@[simp, grind =]
lemma coinFlipStep_zero (x : Fin 2) : coinFlipStep 0 x = x :=
  rfl

/-- At coin outcome `1`, `MeasureTheory.coinFlipStep 1` is the swap `x ↦ 1 - x`. -/
@[simp, grind =]
lemma coinFlipStep_one (x : Fin 2) : coinFlipStep 1 x = 1 - x :=
  rfl

/-- The balanced sign observable `(1, -1)` on `Fin 2` as a bounded continuous function
`Fin 2 →ᵇ ℝ`. -/
noncomputable def coinFlipSignObs : Fin 2 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Fin 2 ↦ if x = 0 then (1 : ℝ) else -1, continuous_of_discreteTopology⟩

/-- Definitional unfolding of `MeasureTheory.coinFlipSignObs`. -/
lemma coinFlipSignObs_def :
    coinFlipSignObs = BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Fin 2 ↦ if x = 0 then (1 : ℝ) else -1, continuous_of_discreteTopology⟩ :=
  rfl

/-- Value of `MeasureTheory.coinFlipSignObs` at `0 : Fin 2` is `1`. -/
@[simp, grind =]
lemma coinFlipSignObs_zero : coinFlipSignObs 0 = 1 :=
  rfl

/-- Value of `MeasureTheory.coinFlipSignObs` at `1 : Fin 2` is `-1`. -/
@[simp, grind =]
lemma coinFlipSignObs_one : coinFlipSignObs 1 = -1 :=
  rfl

/-- **Random coin-flip witness for `MeasureTheory.stochasticKoopman`**: under
`MeasureTheory.uniformFinTwoMeasure` on `Fin 2` with `coinFlipStep 0 x = x` and
`coinFlipStep 1 x = 1 - x`, the stochastic Koopman operator averages `coinFlipSignObs = (1, -1)` to
`0` (strictly contracting its norm from `1` to `0`, and failing multiplicativity on `φ ^ 2`), while
fixing all constant observables and reducing to `-coinFlipSignObs` under Dirac noise at `1`. -/
theorem stochasticKoopman_coinFlip_witness :
    let hf_cont : ∀ ω : Fin 2, Continuous (coinFlipStep ω) :=
      fun _ ↦ continuous_of_discreteTopology
    let hf_meas : ∀ x : Fin 2, Measurable (fun ω ↦ coinFlipStep ω x) :=
      fun _ ↦ measurable_of_countable _
    let P := @stochasticKoopman ℝ (Fin 2) (Fin 2) _ _ _ _ _ _
      uniformFinTwoMeasure instIsProbabilityMeasureUniformFinTwoMeasure
      coinFlipStep hf_cont hf_meas
    coinFlipSignObs ≠ 0 ∧
      ‖coinFlipSignObs‖ = 1 ∧
      P coinFlipSignObs = 0 ∧
      ‖P coinFlipSignObs‖ < ‖coinFlipSignObs‖ ∧
      (∀ c : ℝ, P (BoundedContinuousFunction.const (Fin 2) c) =
        BoundedContinuousFunction.const (Fin 2) c) ∧
      P (coinFlipSignObs ^ 2) = 1 ∧
      P (coinFlipSignObs ^ 2) ≠ (P coinFlipSignObs) ^ 2 ∧
      stochasticKoopman (𝕜 := ℝ) (Measure.dirac (1 : Fin 2)) coinFlipStep hf_cont hf_meas
        coinFlipSignObs = -coinFlipSignObs := by
  have : IsProbabilityMeasure uniformFinTwoMeasure := instIsProbabilityMeasureUniformFinTwoMeasure
  intro hf_cont hf_meas P
  have hne : coinFlipSignObs ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 0
    simp at h
  have hnorm : ‖coinFlipSignObs‖ = 1 := by
    refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).2 fun x ↦ ?_) ?_
    · fin_cases x <;> simp
    · simpa using coinFlipSignObs.norm_coe_le_norm 0
  have hzero : P coinFlipSignObs = 0 := by
    ext x
    rw [FunLike.coe_zero, Pi.zero_apply]
    simp only [P, stochasticKoopman_apply, uniformFinTwoMeasure_def, integral_smul_measure,
      integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    fin_cases x <;> norm_num
  have hlt : ‖P coinFlipSignObs‖ < ‖coinFlipSignObs‖ := by
    rw [hzero, norm_zero, hnorm]
    exact zero_lt_one
  have hconst : ∀ c : ℝ, P (BoundedContinuousFunction.const (Fin 2) c) =
      BoundedContinuousFunction.const (Fin 2) c :=
    stochasticKoopman_const uniformFinTwoMeasure coinFlipStep hf_cont hf_meas
  have hsq : P (coinFlipSignObs ^ 2) = 1 := by
    have h1 : coinFlipSignObs ^ 2 = (1 : Fin 2 →ᵇ ℝ) := by
      ext x
      fin_cases x <;> norm_num
    rw [h1, stochasticKoopman_one]
  have hnonmul : P (coinFlipSignObs ^ 2) ≠ (P coinFlipSignObs) ^ 2 := by
    rw [hsq, hzero, zero_pow two_ne_zero]
    exact fun h10 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa using DFunLike.congr_fun h10 (0 : Fin 2))
  have hdirac : stochasticKoopman (𝕜 := ℝ) (Measure.dirac (1 : Fin 2)) coinFlipStep
      hf_cont hf_meas coinFlipSignObs = -coinFlipSignObs := by
    ext x
    rw [stochasticKoopman_dirac_apply, neg_apply]
    fin_cases x <;> norm_num
  exact ⟨hne, hnorm, hzero, hlt, hconst, hsq, hnonmul, hdirac⟩

end Witnesses

end MeasureTheory
