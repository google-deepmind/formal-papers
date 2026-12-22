module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Koopman Point Spectrum, Weak-Mixing Eigenfunction Dichotomy, and Rotation Rigidity

This module develops the spectral theory of the Koopman composition operator associated with a
measure-preserving transformation `T : X → X` on `(X, μ)`:

1. **Koopman eigenfunctions, point spectrum, and discrete spectrum**:
   `MeasureTheory.IsKoopmanEigenfunction`, `MeasureTheory.koopmanPointSpectrum`,
   `MeasureTheory.koopmanL2PointSpectrum` (bridged to `Module.End.HasEigenvalue`), and
   `MeasureTheory.HasDiscreteSpectrum`, together with measurable conjugacy invariance.
2. **Modulus constancy, simplicity, eigenvalue subgroup law, and orthogonality**:
   ergodic unit-circle Koopman eigenfunctions have strictly positive almost-everywhere constant
   modulus and one-dimensional eigenspaces; on finite measure spaces every measurable eigenvalue has
   norm `1`, measurable and `L²` point spectra coincide and form a subgroup of `Circle`, and
   eigenvectors for distinct eigenvalues are orthogonal in `Lp ℂ 2 μ`.
3. **Weak-mixing eigenfunction obstruction**:
   weak mixing forces every Koopman eigenfunction to be almost everywhere constant with eigenvalue
   `1`, collapses the point spectrum to `{1}` on nonzero finite measure spaces, and precludes
   discrete spectrum whenever `1 < Module.rank ℂ (Lp ℂ 2 μ)` or `∃ A, MeasurableSet A ∧ μ A ≠ 0 ∧
   μ Aᶜ ≠ 0`.
4. **Discrete spectrum and spectral rigidity of circle rotations**:
   Fourier characters `fourier n` on `AddCircle p` are Koopman eigenfunctions of `(a + ·)` on
   `AddCircle.haarAddCircle`, every circle rotation has discrete spectrum, ergodic rotations
   (`addOrderOf a = 0`) have point spectrum `{fourier n a | n : ℤ}`, and isospectral rotations with
   `addOrderOf a₁ = 0` satisfy `a₂ = a₁ ∨ a₂ = -a₁` and are conjugate by a
   `haarAddCircle`-preserving homeomorphism.

## Main declarations

- `MeasureTheory.IsKoopmanEigenfunction`, `MeasureTheory.koopmanPointSpectrum`,
  `MeasureTheory.koopmanL2PointSpectrum`, `MeasureTheory.HasDiscreteSpectrum`.
- `MeasureTheory.Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction`,
  `MeasureTheory.MeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction`,
  `MeasureTheory.Ergodic.koopmanPointSpectrum_eq_koopmanL2PointSpectrum`,
  `MeasureTheory.Ergodic.exists_smul_of_isKoopmanEigenfunction`,
  `MeasureTheory.Ergodic.koopmanPointSpectrumSubgroup`,
  `MeasureTheory.MeasurePreserving.inner_eq_zero_of_koopman_smul`.
- `MeasureTheory.IsWeaklyMixing.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction`,
  `MeasureTheory.IsWeaklyMixing.koopmanPointSpectrum_eq_singleton`,
  `MeasureTheory.IsWeaklyMixing.not_hasDiscreteSpectrum_of_one_lt_rank`,
  `MeasureTheory.IsWeaklyMixing.not_hasDiscreteSpectrum_of_exists_measurableSet`.
- `AddCircle.isKoopmanEigenfunction_fourier`, `AddCircle.hasDiscreteSpectrum_add_left`,
  `AddCircle.koopmanPointSpectrum_add_left_eq_range`, `AddCircle.spectral_rigidity_add_left`.
- `MeasureTheory.exists_nontrivial_hasDiscreteSpectrum`,
  `MeasureTheory.exists_nontrivial_not_hasDiscreteSpectrum`,
  `MeasureTheory.exists_nontrivial_isKoopmanEigenfunction_and_not`.

## References

* Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu Yang, *The Adaptive Spectral Koopman Method for
  Dynamical Systems*, arXiv:2202.09501 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Function Set
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace MeasureTheory
/-! ### 1. Koopman eigenfunctions, point spectrum, and discrete spectrum -/
section Defs
variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {c : ℂ} {f g : X → ℂ}
/-- A function `f : X → ℂ` is a measurable **Koopman eigenfunction** of `T : X → X` with eigenvalue
`c : ℂ` with respect to `μ` if `f` is `μ`-almost everywhere strongly measurable, not `μ`-almost
everywhere zero, and satisfies `f ∘ T =ᵐ[μ] fun x ↦ c * f x`. -/
def IsKoopmanEigenfunction (T : X → X) (μ : Measure X) (c : ℂ) (f : X → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧ ¬ (f =ᵐ[μ] 0) ∧ (f ∘ T =ᵐ[μ] fun x ↦ c * f x)

/-- Definitional equality unfolding `MeasureTheory.IsKoopmanEigenfunction`. -/
lemma isKoopmanEigenfunction_def (T : X → X) (μ : Measure X) (c : ℂ) (f : X → ℂ) :
    IsKoopmanEigenfunction T μ c f =
      (AEStronglyMeasurable f μ ∧ ¬ (f =ᵐ[μ] 0) ∧ (f ∘ T =ᵐ[μ] fun x ↦ c * f x)) := by rfl

/-- Logical characterization of `MeasureTheory.IsKoopmanEigenfunction`. -/
@[simp, grind =]
lemma isKoopmanEigenfunction_iff : IsKoopmanEigenfunction T μ c f ↔
    AEStronglyMeasurable f μ ∧ ¬ (f =ᵐ[μ] 0) ∧ (f ∘ T =ᵐ[μ] fun x ↦ c * f x) := by rfl

/-- Every Koopman eigenfunction is `μ`-almost everywhere strongly measurable. -/
lemma IsKoopmanEigenfunction.aestronglyMeasurable (hf : IsKoopmanEigenfunction T μ c f) :
    AEStronglyMeasurable f μ := hf.1

/-- No Koopman eigenfunction is `μ`-almost everywhere equal to zero. -/
lemma IsKoopmanEigenfunction.not_ae_eq_zero (hf : IsKoopmanEigenfunction T μ c f) :
    ¬ (f =ᵐ[μ] 0) := hf.2.1

/-- Almost-everywhere eigenfunction equation `f ∘ T =ᵐ[μ] c • f`. -/
lemma IsKoopmanEigenfunction.comp_ae_eq (hf : IsKoopmanEigenfunction T μ c f) :
    f ∘ T =ᵐ[μ] fun x ↦ c * f x := hf.2.2

/-- Any measure admitting a measurable Koopman eigenfunction is nonzero. -/
theorem IsKoopmanEigenfunction.measure_ne_zero (hf : IsKoopmanEigenfunction T μ c f) : μ ≠ 0 :=
  fun h ↦ hf.not_ae_eq_zero (h ▸ ae_zero (α := X) ▸ eventually_bot)

/-- For a quasi-measure-preserving map `T`, `IsKoopmanEigenfunction` respects `=ᵐ[μ]`. -/
theorem IsKoopmanEigenfunction.congr_ae (hT : QuasiMeasurePreserving T μ μ)
    (hf : IsKoopmanEigenfunction T μ c f) (hfg : f =ᵐ[μ] g) : IsKoopmanEigenfunction T μ c g :=
  ⟨hf.aestronglyMeasurable.congr hfg, fun hg0 ↦ hf.not_ae_eq_zero (hfg.trans hg0),
    (hT.ae_eq_comp hfg).symm.trans (hf.comp_ae_eq.trans (hfg.mono fun _ hx ↦ congrArg (c * ·) hx))⟩

/-- The **measurable Koopman point spectrum** `σ_p(T, μ)` of `T : X → X` with respect to `μ`. -/
def koopmanPointSpectrum (T : X → X) (μ : Measure X := by volume_tac) : Set ℂ :=
  {c : ℂ | ∃ f : X → ℂ, IsKoopmanEigenfunction T μ c f}

/-- Definitional equality unfolding `MeasureTheory.koopmanPointSpectrum`. -/
lemma koopmanPointSpectrum_def (T : X → X) (μ : Measure X) :
    koopmanPointSpectrum T μ = {c : ℂ | ∃ f : X → ℂ, IsKoopmanEigenfunction T μ c f} := by rfl

/-- Membership characterization for `MeasureTheory.koopmanPointSpectrum`. -/
@[simp, grind =]
lemma mem_koopmanPointSpectrum_iff :
    c ∈ koopmanPointSpectrum T μ ↔ ∃ f : X → ℂ, IsKoopmanEigenfunction T μ c f := by rfl

/-- Any eigenvalue witnessed by a Koopman eigenfunction belongs to `koopmanPointSpectrum`. -/
lemma IsKoopmanEigenfunction.mem_koopmanPointSpectrum (hf : IsKoopmanEigenfunction T μ c f) :
    c ∈ koopmanPointSpectrum T μ := ⟨f, hf⟩

/-- The measurable Koopman point spectrum of the zero measure is empty. -/
@[simp]
lemma koopmanPointSpectrum_zero (T : X → X) : koopmanPointSpectrum T (0 : Measure X) = ∅ := by
  ext c; simp only [mem_koopmanPointSpectrum_iff, mem_empty_iff_false, iff_false]
  exact fun ⟨_, hf⟩ ↦ hf.measure_ne_zero rfl

/-- The **`L²` Koopman point spectrum** `σ_p^(2)(T, μ)` of a measure-preserving map `T : X → X`. -/
def koopmanL2PointSpectrum (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) : Set ℂ :=
  {c : ℂ | ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧ Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}

/-- Definitional equality unfolding `MeasureTheory.koopmanL2PointSpectrum`. -/
lemma koopmanL2PointSpectrum_def (T : X → X) (μ : Measure X) (hT : MeasurePreserving T μ μ) :
    koopmanL2PointSpectrum T μ hT =
      {c : ℂ | ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧ Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v} := by rfl

/-- Membership characterization for `MeasureTheory.koopmanL2PointSpectrum`. -/
@[simp, grind =]
lemma mem_koopmanL2PointSpectrum_iff {hT : MeasurePreserving T μ μ} :
    c ∈ koopmanL2PointSpectrum T μ hT ↔
      ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧ Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v := by rfl

/-- Membership in `koopmanL2PointSpectrum` coincides with `Module.End.HasEigenvalue`. -/
theorem mem_koopmanL2PointSpectrum_iff_hasEigenvalue (hT : MeasurePreserving T μ μ) :
    c ∈ koopmanL2PointSpectrum T μ hT ↔
      Module.End.HasEigenvalue
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap c := by
  rw [mem_koopmanL2PointSpectrum_iff]
  exact ⟨fun ⟨v, hv0, hv⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩),
    fun h ↦ let ⟨v, hv⟩ := h.exists_hasEigenvector; ⟨v, hv.right, hv.apply_eq_smul⟩⟩

/-- Every nonzero `L²` eigenvector of `Lp.compMeasurePreservingₗᵢ` is a Koopman eigenfunction. -/
theorem MeasurePreserving.isKoopmanEigenfunction_of_koopman_smul
    (hT : MeasurePreserving T μ μ) {v : Lp ℂ 2 μ} (hv0 : v ≠ 0)
    (hv : Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v) : IsKoopmanEigenfunction T μ c v := by
  refine ⟨Lp.aestronglyMeasurable v,
    fun h0 ↦ hv0 (Lp.ext_iff.mpr (h0.trans (Lp.coeFn_zero _ _ _).symm)), ?_⟩
  have heq : ⇑(Lp.compMeasurePreserving T hT v) =ᵐ[μ] ⇑(c • v) := by
    rw [← Lp.compMeasurePreservingₗᵢ_apply ℂ hT v, hv]
  exact (Lp.coeFn_compMeasurePreserving v hT).symm.trans (heq.trans (Lp.coeFn_smul c v))

/-- On any measure space, `koopmanL2PointSpectrum` is contained in `koopmanPointSpectrum`. -/
theorem MeasurePreserving.koopmanL2PointSpectrum_subset_koopmanPointSpectrum
    (hT : MeasurePreserving T μ μ) : koopmanL2PointSpectrum T μ hT ⊆ koopmanPointSpectrum T μ :=
  fun _ ⟨v, hv0, hv⟩ ↦ ⟨v, hT.isKoopmanEigenfunction_of_koopman_smul hv0 hv⟩

/-- A system `(X, μ, T)` has **discrete spectrum** (or **pure point spectrum**) if `μ` is finite,
`T` preserves `μ`, and the `L²(μ; ℂ)` eigenvectors of `U_T` have dense `ℂ`-linear span. -/
def HasDiscreteSpectrum (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  IsFiniteMeasure μ ∧ ∃ hT : MeasurePreserving T μ μ,
    (Submodule.span ℂ
      {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤

/-- Definitional equality unfolding `MeasureTheory.HasDiscreteSpectrum`. -/
lemma hasDiscreteSpectrum_def (T : X → X) (μ : Measure X) : HasDiscreteSpectrum T μ =
    (IsFiniteMeasure μ ∧ ∃ hT : MeasurePreserving T μ μ, (Submodule.span ℂ
      {v : Lp ℂ 2 μ |
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤) := by rfl

/-- Logical characterization of `MeasureTheory.HasDiscreteSpectrum`. -/
@[simp, grind =]
lemma hasDiscreteSpectrum_iff : HasDiscreteSpectrum T μ ↔
    IsFiniteMeasure μ ∧ ∃ hT : MeasurePreserving T μ μ, (Submodule.span ℂ
      {v : Lp ℂ 2 μ |
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤ := by rfl

/-- Any system with discrete spectrum lives on a finite measure space. -/
lemma HasDiscreteSpectrum.isFiniteMeasure (h : HasDiscreteSpectrum T μ) : IsFiniteMeasure μ := h.1

/-- Any system with discrete spectrum preserves `μ`. -/
lemma HasDiscreteSpectrum.measurePreserving (h : HasDiscreteSpectrum T μ) :
    MeasurePreserving T μ μ := h.2.choose

private lemma span_koopmanEigenvectors_ne_zero_eq (hT : MeasurePreserving T μ μ) :
    Submodule.span ℂ
      {v : Lp ℂ 2 μ | v ≠ 0 ∧ ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v} =
    Submodule.span ℂ
      {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v} := by
  refine le_antisymm (Submodule.span_mono fun _ hv ↦ hv.2) (Submodule.span_le.mpr fun v hv ↦ ?_)
  rcases eq_or_ne v 0 with rfl | hv0
  · exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨hv0, hv⟩

/-- On a finite measure space, `HasDiscreteSpectrum T μ` holds iff `T` preserves `μ` and the `L²`
eigenvectors span a dense subspace of `Lp ℂ 2 μ`. -/
theorem hasDiscreteSpectrum_iff_of_isFiniteMeasure [IsFiniteMeasure μ] :
    HasDiscreteSpectrum T μ ↔ ∃ hT : MeasurePreserving T μ μ, (Submodule.span ℂ
      {v : Lp ℂ 2 μ |
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹IsFiniteMeasure μ›, h⟩⟩

/-- Characterization of `HasDiscreteSpectrum` for a measure-preserving map using nonzero `L²`
eigenvectors. -/
theorem MeasurePreserving.hasDiscreteSpectrum_iff_ne_zero [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) : HasDiscreteSpectrum T μ ↔ (Submodule.span ℂ
      {v : Lp ℂ 2 μ | v ≠ 0 ∧
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤ := by
  rw [hasDiscreteSpectrum_iff_of_isFiniteMeasure, span_koopmanEigenvectors_ne_zero_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT, h⟩⟩

/-- Characterization of `HasDiscreteSpectrum` on a finite measure space using nonzero `L²`
eigenvectors. -/
theorem hasDiscreteSpectrum_iff_of_isFiniteMeasure_ne_zero [IsFiniteMeasure μ] :
    HasDiscreteSpectrum T μ ↔ ∃ hT : MeasurePreserving T μ μ, (Submodule.span ℂ
      {v : Lp ℂ 2 μ | v ≠ 0 ∧
        ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure = ⊤ :=
  ⟨fun h ↦ ⟨h.measurePreserving, (h.measurePreserving.hasDiscreteSpectrum_iff_ne_zero).mp h⟩,
    fun ⟨hT, h⟩ ↦ (hT.hasDiscreteSpectrum_iff_ne_zero).mpr h⟩
end Defs
section Conjugacy
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X → X} {μ : Measure X}
  {ν : Measure Y}
/-- Measurable conjugacy preserves the Koopman point spectrum. -/
theorem MeasurePreserving.koopmanPointSpectrum_conjugate {e : X ≃ᵐ Y}
    (he : MeasurePreserving e μ ν) :
    koopmanPointSpectrum (e ∘ T ∘ e.symm) ν = koopmanPointSpectrum T μ := by
  ext c; constructor
  · rintro ⟨g, hg⟩
    refine ⟨g ∘ e, hg.aestronglyMeasurable.comp_quasiMeasurePreserving he.quasiMeasurePreserving,
      fun h0 ↦ hg.not_ae_eq_zero
        (((he.symm e).quasiMeasurePreserving.ae_eq_comp h0).mono fun _ hy ↦ by simpa using hy), ?_⟩
    have hleft : (g ∘ e) ∘ T = (g ∘ (e ∘ T ∘ e.symm)) ∘ e := by ext x; simp
    exact hleft ▸ he.quasiMeasurePreserving.ae_eq_comp hg.comp_ae_eq
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ e.symm,
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving (he.symm e).quasiMeasurePreserving,
      fun h0 ↦ hf.not_ae_eq_zero
        ((he.quasiMeasurePreserving.ae_eq_comp h0).mono fun _ hx ↦ by simpa using hx), ?_⟩
    have hleft : (f ∘ e.symm) ∘ (e ∘ T ∘ e.symm) = (f ∘ T) ∘ e.symm := by ext y; simp
    exact hleft ▸ (he.symm e).quasiMeasurePreserving.ae_eq_comp hf.comp_ae_eq
end Conjugacy

/-! ### 2. Modulus constancy, simplicity, eigenvalue subgroup law, and orthogonality -/
section Structure
variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
/-- **Modulus constancy.** For an ergodic map `T`, any measurable Koopman eigenfunction `f` with
`‖c‖ = 1` has `‖f x‖ =ᵐ[μ] r` for some `r > 0`. -/
theorem Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction (hT : Ergodic T μ) {c : ℂ} {f : X → ℂ}
    (hc : ‖c‖ = 1) (hf : IsKoopmanEigenfunction T μ c f) :
    ∃ r : ℝ, 0 < r ∧ (fun x ↦ ‖f x‖) =ᵐ[μ] Function.const X r := by
  have hnorm_inv : (fun x ↦ ‖f x‖) ∘ T =ᵐ[μ] fun x ↦ ‖f x‖ := hf.comp_ae_eq.mono fun x hx ↦ by
    dsimp [Function.comp_apply] at hx ⊢; rw [hx, norm_mul, hc, one_mul]
  obtain ⟨r, hr⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hf.aestronglyMeasurable.norm hnorm_inv
  refine ⟨r, ?_, hr⟩; by_contra! hr_le
  exact hf.not_ae_eq_zero (hr.mono fun _ hx ↦
    norm_eq_zero.mp (le_antisymm (hx.trans_le hr_le) (norm_nonneg _)))

private lemma ae_eq_of_le_of_integral_eq {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (huv : u ≤ v) (hint : ∫ x, u x ∂μ = ∫ x, v x ∂μ) : u =ᵐ[μ] v := by
  have h0 : ∫ x, (v - u) x ∂μ = 0 := by rw [Pi.sub_def, integral_sub hv hu, hint, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (huv x)) (hv.sub hu)).mp h0).mono
    fun _ hx ↦ (sub_eq_zero.mp hx).symm

/-- **Unit-circle bound.** Every measurable Koopman eigenfunction of a measure-preserving map on a
finite measure space has eigenvalue of norm `1`. -/
theorem MeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {c : ℂ} {f : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f) :
    ‖c‖ = 1 := by
  have hint_scale : ∀ {a : ℝ}, 0 ≤ a → Integrable (fun x ↦ (1 + a * ‖f x‖)⁻¹) μ := fun {a} ha ↦
    Integrable.of_bound
      (((continuous_const.add (continuous_const.mul continuous_norm)).inv₀
        fun z ↦ (by positivity : (0 : ℝ) < 1 + a * ‖z‖).ne').comp_aestronglyMeasurable
        hf.aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by
        dsimp; rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (f x)]))
  let u : X → ℝ := fun x ↦ (1 + 1 * ‖f x‖)⁻¹
  let v : X → ℝ := fun x ↦ (1 + ‖c‖ * ‖f x‖)⁻¹
  have hu_int : Integrable u μ := hint_scale zero_le_one
  have hv_int : Integrable v μ := hint_scale (norm_nonneg c)
  have hv_ae : u ∘ T =ᵐ[μ] v := hf.comp_ae_eq.mono fun x hx ↦ by
    dsimp [u, v, Function.comp_apply] at hx ⊢; rw [hx, norm_mul, one_mul]
  have hu_map_asm : AEStronglyMeasurable u (Measure.map T μ) := by
    rw [hT.map_eq]; exact hu_int.aestronglyMeasurable
  have hint_eq : ∫ x, v x ∂μ = ∫ x, u x ∂μ := (integral_congr_ae hv_ae.symm).trans
    ((integral_map hT.aemeasurable hu_map_asm).symm.trans (by rw [hT.map_eq]))
  by_contra hc_ne
  have hae : u =ᵐ[μ] v := by
    rcases lt_or_gt_of_ne hc_ne with hc_lt | hc_gt
    · exact ae_eq_of_le_of_integral_eq hu_int hv_int
        (fun x ↦ inv_anti₀ (by positivity) (by nlinarith [norm_nonneg (f x)])) hint_eq.symm
    · exact (ae_eq_of_le_of_integral_eq hv_int hu_int
        (fun x ↦ inv_anti₀ (by positivity) (by nlinarith [norm_nonneg (f x)])) hint_eq).symm
  refine hf.not_ae_eq_zero (hae.mono fun x hx ↦ norm_eq_zero.mp ?_)
  have hlin := inv_injective hx
  by_contra hfx; exact hc_ne (mul_right_cancel₀ hfx (by linarith : ‖c‖ * ‖f x‖ = 1 * ‖f x‖))

/-- Every Koopman eigenvalue of an ergodic map on a finite measure space has norm `1`. -/
theorem Ergodic.norm_eq_one_of_mem_koopmanPointSpectrum [IsFiniteMeasure μ] (hT : Ergodic T μ)
    {c : ℂ} (hc : c ∈ koopmanPointSpectrum T μ) : ‖c‖ = 1 :=
  let ⟨_, hf⟩ := hc; hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf

/-- Every Koopman eigenfunction of an ergodic map on a finite measure space has constant modulus. -/
theorem Ergodic.ae_norm_eq_const_of_isFiniteMeasure [IsFiniteMeasure μ] (hT : Ergodic T μ)
    {c : ℂ} {f : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f) :
    ∃ r : ℝ, 0 < r ∧ (fun x ↦ ‖f x‖) =ᵐ[μ] Function.const X r :=
  Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hT
    (hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf) hf

/-- Every Koopman eigenfunction of an ergodic map on a finite measure space lies in `L^∞`. -/
theorem Ergodic.memLp_top_of_isKoopmanEigenfunction [IsFiniteMeasure μ] (hT : Ergodic T μ)
    {c : ℂ} {f : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f) : MemLp f ⊤ μ :=
  let ⟨r, _, hr⟩ := Ergodic.ae_norm_eq_const_of_isFiniteMeasure hT hf
  memLp_top_of_bound hf.aestronglyMeasurable r (hr.mono fun _ hx ↦ hx.le)

/-- Every Koopman eigenfunction of an ergodic map on a finite measure space lies in `L^2`. -/
theorem Ergodic.memLp_two_of_isKoopmanEigenfunction [IsFiniteMeasure μ] (hT : Ergodic T μ)
    {c : ℂ} {f : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f) : MemLp f 2 μ :=
  (Ergodic.memLp_top_of_isKoopmanEigenfunction hT hf).mono_exponent le_top

/-- **Equality of measurable and `L²` Koopman point spectra** on finite measure spaces. -/
theorem Ergodic.koopmanPointSpectrum_eq_koopmanL2PointSpectrum [IsFiniteMeasure μ]
    (hT : Ergodic T μ) :
    koopmanPointSpectrum T μ = koopmanL2PointSpectrum T μ hT.toMeasurePreserving := by
  refine Subset.antisymm ?_
    hT.toMeasurePreserving.koopmanL2PointSpectrum_subset_koopmanPointSpectrum
  rintro c ⟨f, hf⟩
  have hf2 : MemLp f 2 μ := Ergodic.memLp_two_of_isKoopmanEigenfunction hT hf
  refine ⟨hf2.toLp f, fun h0 ↦ hf.not_ae_eq_zero
    (hf2.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))), Lp.ext_iff.mpr ?_⟩
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  have hcomp := (Lp.coeFn_compMeasurePreserving (hf2.toLp f) hT.toMeasurePreserving).trans
    (hT.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp)
  have hsmul : ⇑(c • hf2.toLp f) =ᵐ[μ] fun x ↦ c * f x :=
    (Lp.coeFn_smul c (hf2.toLp f)).trans (hf2.coeFn_toLp.mono fun _ hx ↦ congrArg (c * ·) hx)
  exact hcomp.trans (hf.comp_ae_eq.trans hsmul.symm)

/-- **Simplicity of Koopman eigenspaces.** For an ergodic map `T` and `‖c‖ = 1`, any two Koopman
eigenfunctions `f, g` for `c` satisfy `g =ᵐ[μ] a • f` with `a ≠ 0`. -/
theorem Ergodic.exists_smul_of_isKoopmanEigenfunction (hT : Ergodic T μ) {c : ℂ} {f g : X → ℂ}
    (hc : ‖c‖ = 1) (hf : IsKoopmanEigenfunction T μ c f) (hg : IsKoopmanEigenfunction T μ c g) :
    ∃ a : ℂ, a ≠ 0 ∧ g =ᵐ[μ] fun x ↦ a * f x := by
  obtain ⟨r, hr_pos, hr⟩ := Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hT hc hf
  let h : X → ℂ := fun x ↦ g x * conj (f x)
  have hh_asm : AEStronglyMeasurable h μ := hg.aestronglyMeasurable.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  have hc_mul : c * conj c = 1 := by rw [Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  have hh_inv : h ∘ T =ᵐ[μ] h := by
    filter_upwards [hf.comp_ae_eq, hg.comp_ae_eq] with x hfx hgx
    dsimp [h, Function.comp_apply] at hfx hgx ⊢
    rw [hfx, hgx, map_mul, show c * g x * (conj c * conj (f x)) = (c * conj c) * h x by ring,
      hc_mul, one_mul]
  obtain ⟨b, hb⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hh_asm hh_inv
  have hr2_ne : ((r : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  let a : ℂ := b * ((r : ℂ) ^ 2)⁻¹
  have hgae : g =ᵐ[μ] fun x ↦ a * f x := by
    filter_upwards [hb, hr] with x hbx hrx
    dsimp [h, Function.const] at hbx hrx
    have hff : conj (f x) * f x = (r : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj', hrx]
    calc
      g x = g x * ((conj (f x) * f x) * ((r : ℂ) ^ 2)⁻¹) := by
        rw [hff, mul_inv_cancel₀ hr2_ne, mul_one]
      _ = (g x * conj (f x)) * ((r : ℂ) ^ 2)⁻¹ * f x := by ring
      _ = a * f x := by rw [hbx]
  exact ⟨a, fun ha0 ↦ hg.not_ae_eq_zero (hgae.trans (Eventually.of_forall fun _ ↦ by simp [ha0])),
    hgae⟩

/-- Simplicity of Koopman eigenspaces on finite measure spaces. -/
theorem Ergodic.exists_smul_of_isKoopmanEigenfunction_of_isFiniteMeasure [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {c : ℂ} {f g : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f)
    (hg : IsKoopmanEigenfunction T μ c g) : ∃ a : ℂ, a ≠ 0 ∧ g =ᵐ[μ] fun x ↦ a * f x :=
  Ergodic.exists_smul_of_isKoopmanEigenfunction hT
    (hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf) hf hg

/-- On any nonzero measure space, the constant function `1` is a Koopman eigenfunction at `1`. -/
theorem isKoopmanEigenfunction_const_one (T : X → X) (hμ : μ ≠ 0) :
    IsKoopmanEigenfunction T μ 1 (fun _ ↦ 1) := by
  refine ⟨aestronglyMeasurable_const, fun h0 ↦ hμ ?_, Eventually.of_forall fun _ ↦ by simp⟩
  have hfalse : ∀ᵐ _ ∂μ, False := h0.mono fun _ hx ↦ one_ne_zero hx
  exact Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)

/-- For any map `T` on a nonzero measure space, `1 ∈ koopmanPointSpectrum T μ`. -/
theorem one_mem_koopmanPointSpectrum (T : X → X) (hμ : μ ≠ 0) :
    (1 : ℂ) ∈ koopmanPointSpectrum T μ := ⟨fun _ ↦ 1, isKoopmanEigenfunction_const_one T hμ⟩

/-- Complex conjugation maps a Koopman eigenfunction for `c` to one for `conj c`. -/
theorem IsKoopmanEigenfunction.conj {c : ℂ} {f : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f) :
    IsKoopmanEigenfunction T μ (conj c) (fun x ↦ conj (f x)) :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable,
    fun h0 ↦ hf.not_ae_eq_zero (h0.mono fun _ hx ↦ (map_eq_zero (starRingEnd ℂ)).mp hx),
    hf.comp_ae_eq.mono fun x hx ↦ by dsimp [Function.comp_apply] at hx ⊢; rw [hx, map_mul]⟩

/-- On a finite measure space, the Koopman point spectrum of an ergodic map is inversion-closed. -/
theorem Ergodic.inv_mem_koopmanPointSpectrum [IsFiniteMeasure μ] (hT : Ergodic T μ) {c : ℂ}
    (hc : c ∈ koopmanPointSpectrum T μ) : c⁻¹ ∈ koopmanPointSpectrum T μ := by
  rcases hc with ⟨f, hf⟩
  have hn : ‖c‖ = 1 := hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf
  have hinv : c⁻¹ = conj c := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn, one_pow, inv_one, Complex.ofReal_one,
      mul_one]
  exact ⟨fun x ↦ conj (f x), hinv ▸ hf.conj⟩

/-- Pointwise product of ergodic Koopman eigenfunctions with unit-circle eigenvalues. -/
theorem Ergodic.isKoopmanEigenfunction_mul_of_norm_eq_one (hT : Ergodic T μ) {c₁ c₂ : ℂ}
    {f₁ f₂ : X → ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hf₁ : IsKoopmanEigenfunction T μ c₁ f₁) (hf₂ : IsKoopmanEigenfunction T μ c₂ f₂) :
    IsKoopmanEigenfunction T μ (c₁ * c₂) (fun x ↦ f₁ x * f₂ x) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hT hc₁ hf₁
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hT hc₂ hf₂
  refine ⟨hf₁.aestronglyMeasurable.mul hf₂.aestronglyMeasurable, fun h0 ↦ hf₁.measure_ne_zero ?_,
    ?_⟩
  · have hfalse : ∀ᵐ _ ∂μ, False := (h0.and (hr₁.and hr₂)).mono fun x ⟨hx0, hrx₁, hrx₂⟩ ↦ by
      dsimp [Function.const] at hx0 hrx₁ hrx₂
      have hmul : r₁ * r₂ = 0 := by rw [← hrx₁, ← hrx₂, ← norm_mul, hx0, norm_zero]
      exact (mul_pos hr₁_pos hr₂_pos).ne' hmul
    exact Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)
  · filter_upwards [hf₁.comp_ae_eq, hf₂.comp_ae_eq] with x hx₁ hx₂
    dsimp [Function.comp_apply] at hx₁ hx₂ ⊢; rw [hx₁, hx₂]; ring

/-- Product of Koopman eigenfunctions of an ergodic map on a finite measure space. -/
theorem Ergodic.isKoopmanEigenfunction_mul [IsFiniteMeasure μ] (hT : Ergodic T μ) {c₁ c₂ : ℂ}
    {f₁ f₂ : X → ℂ} (hf₁ : IsKoopmanEigenfunction T μ c₁ f₁)
    (hf₂ : IsKoopmanEigenfunction T μ c₂ f₂) :
    IsKoopmanEigenfunction T μ (c₁ * c₂) (fun x ↦ f₁ x * f₂ x) :=
  Ergodic.isKoopmanEigenfunction_mul_of_norm_eq_one hT
    (hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf₁)
    (hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf₂) hf₁ hf₂

/-- Multiplicative closure of `koopmanPointSpectrum` for an ergodic map on a finite measure space.
-/
theorem Ergodic.mul_mem_koopmanPointSpectrum [IsFiniteMeasure μ] (hT : Ergodic T μ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ∈ koopmanPointSpectrum T μ) (hc₂ : c₂ ∈ koopmanPointSpectrum T μ) :
    c₁ * c₂ ∈ koopmanPointSpectrum T μ :=
  let ⟨f₁, hf₁⟩ := hc₁; let ⟨f₂, hf₂⟩ := hc₂
  ⟨fun x ↦ f₁ x * f₂ x, Ergodic.isKoopmanEigenfunction_mul hT hf₁ hf₂⟩

/-- **Eigenvalue subgroup of `Circle`** for an ergodic map on a nonzero finite measure space. -/
def Ergodic.koopmanPointSpectrumSubgroup [IsFiniteMeasure μ] (hT : Ergodic T μ) (hμ : μ ≠ 0) :
    Subgroup Circle where
  carrier := {u : Circle | (u : ℂ) ∈ koopmanPointSpectrum T μ}
  one_mem' := by simpa using one_mem_koopmanPointSpectrum T hμ
  mul_mem' {u₁ u₂} hu₁ hu₂ := by
    simpa [Circle.coe_mul] using Ergodic.mul_mem_koopmanPointSpectrum hT hu₁ hu₂
  inv_mem' {u} hu := by simpa [Circle.coe_inv] using Ergodic.inv_mem_koopmanPointSpectrum hT hu

/-- Underlying carrier set of `MeasureTheory.Ergodic.koopmanPointSpectrumSubgroup`. -/
lemma Ergodic.koopmanPointSpectrumSubgroup_def [IsFiniteMeasure μ] (hT : Ergodic T μ) (hμ : μ ≠ 0) :
    (Ergodic.koopmanPointSpectrumSubgroup hT hμ : Set Circle) =
      {u : Circle | (u : ℂ) ∈ koopmanPointSpectrum T μ} := by rfl

/-- Membership characterization for `MeasureTheory.Ergodic.koopmanPointSpectrumSubgroup`. -/
@[simp, grind =]
lemma Ergodic.mem_koopmanPointSpectrumSubgroup_iff [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hμ : μ ≠ 0) {u : Circle} :
    u ∈ Ergodic.koopmanPointSpectrumSubgroup hT hμ ↔ (u : ℂ) ∈ koopmanPointSpectrum T μ := by rfl

/-- Coercing `Ergodic.koopmanPointSpectrumSubgroup hT hμ` to `ℂ` recovers `koopmanPointSpectrum`. -/
theorem Ergodic.image_coe_koopmanPointSpectrumSubgroup [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hμ : μ ≠ 0) : ((↑) : Circle → ℂ) '' (Ergodic.koopmanPointSpectrumSubgroup hT hμ : Set Circle) =
      koopmanPointSpectrum T μ := by
  ext c; exact ⟨fun ⟨_, hu, hcu⟩ ↦ hcu ▸ hu, fun hc ↦
    ⟨⟨c, mem_sphere_zero_iff_norm.mpr (Ergodic.norm_eq_one_of_mem_koopmanPointSpectrum hT hc)⟩,
      hc, rfl⟩⟩

/-- **Orthogonality of `L²` eigenvectors.** On any measure space, if `U_T u = c₁ • u` and
`U_T v = c₂ • v` with `conj c₁ * c₂ ≠ 1`, then `⟪u, v⟫_ℂ = 0`. -/
theorem MeasurePreserving.inner_eq_zero_of_koopman_smul (hT : MeasurePreserving T μ μ)
    {u v : Lp ℂ 2 μ} {c₁ c₂ : ℂ} (hu : Lp.compMeasurePreservingₗᵢ ℂ T hT u = c₁ • u)
    (hv : Lp.compMeasurePreservingₗᵢ ℂ T hT v = c₂ • v) (hc : conj c₁ * c₂ ≠ 1) : ⟪u, v⟫_ℂ = 0 := by
  have hiso := (Lp.compMeasurePreservingₗᵢ ℂ T hT).inner_map_map u v
  rw [hu, hv, inner_smul_left, inner_smul_right, ← mul_assoc] at hiso
  have hsub : (1 - conj c₁ * c₂) * ⟪u, v⟫_ℂ = 0 := by rw [sub_mul, one_mul, hiso, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc.symm)

/-- Specialization of `L²` Koopman eigenvector orthogonality when `‖c₁‖ = 1` and `c₁ ≠ c₂`. -/
theorem MeasurePreserving.inner_eq_zero_of_koopman_smul_of_norm_eq_one
    (hT : MeasurePreserving T μ μ) {u v : Lp ℂ 2 μ} {c₁ c₂ : ℂ}
    (hu : Lp.compMeasurePreservingₗᵢ ℂ T hT u = c₁ • u)
    (hv : Lp.compMeasurePreservingₗᵢ ℂ T hT v = c₂ • v) (hc₁ : ‖c₁‖ = 1) (hne : c₁ ≠ c₂) :
    ⟪u, v⟫_ℂ = 0 := by
  refine hT.inner_eq_zero_of_koopman_smul hu hv fun hmul ↦ hne ?_
  have hc₁_conj : c₁ * conj c₁ = 1 := by rw [Complex.mul_conj', hc₁, Complex.ofReal_one, one_pow]
  calc
    c₁ = c₁ * (conj c₁ * c₂) := by rw [hmul, mul_one]
    _ = (c₁ * conj c₁) * c₂ := (mul_assoc _ _ _).symm
    _ = c₂ := by rw [hc₁_conj, one_mul]
end Structure

/-! ### 3. Weak-mixing eigenfunction obstruction -/
section WeakMixing
variable {X : Type u} [MeasurableSpace X] {T : X → X} {μ : Measure X}
/-- **Weak-mixing eigenfunction rigidity.** Every measurable Koopman eigenfunction of a weakly
mixing transformation has eigenvalue `1` and is `μ`-almost everywhere constant. -/
theorem IsWeaklyMixing.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction
    (hwm : IsWeaklyMixing T μ) {c : ℂ} {f : X → ℂ} (hf : IsKoopmanEigenfunction T μ c f) :
    c = 1 ∧ ∃ a : ℂ, a ≠ 0 ∧ f =ᵐ[μ] Function.const X a := by
  have : IsFiniteMeasure μ := hwm.isFiniteMeasure
  have hT : Ergodic T μ := hwm.ergodic
  have hTT : Ergodic (Prod.map T T) (μ.prod μ) :=
    hwm.measurePreserving.isWeaklyMixing_iff_ergodic_prod_self.mp hwm
  have hc : ‖c‖ = 1 := hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf
  have hc_conj : c * conj c = 1 := by rw [Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  obtain ⟨r, hr_pos, hr⟩ := Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hT hc hf
  let F : X × X → ℂ := fun p ↦ f p.1 * conj (f p.2)
  have hF_asm : AEStronglyMeasurable F (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        hf.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hF_inv : F ∘ Prod.map T T =ᵐ[μ.prod μ] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.comp_ae_eq,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hf.comp_ae_eq] with p hp₁ hp₂
    dsimp [F, Function.comp_apply] at hp₁ hp₂ ⊢
    rw [hp₁, hp₂, map_mul, show c * f p.1 * (conj c * conj (f p.2)) = (c * conj c) * F p by ring,
      hc_conj, one_mul]
  obtain ⟨b, hb⟩ := hTT.ae_eq_const_of_ae_eq_comp_ae hF_asm hF_inv
  have hae_ae : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, f x * conj (f y) = b :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hb)
  have hy_ne : ∀ᵐ y ∂μ, f y ≠ 0 :=
    hr.mono fun y hy hfy ↦ hr_pos.ne' (by simpa [hfy] using hy.symm)
  have : NeZero μ := ⟨hf.measure_ne_zero⟩
  obtain ⟨y₀, hy₀_ne, hy₀_eq⟩ := (hy_ne.and hae_ae).exists
  have hconj_ne : conj (f y₀) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hy₀_ne
  let a : ℂ := b / conj (f y₀)
  have hfae : f =ᵐ[μ] Function.const X a := hy₀_eq.mono fun _ hx ↦ eq_div_of_mul_eq hconj_ne hx
  have ha_ne : a ≠ 0 := fun ha0 ↦
    hf.not_ae_eq_zero (hfae.trans (Eventually.of_forall fun _ ↦ ha0))
  have hca : Function.const X a =ᵐ[μ] Function.const X (c * a) :=
    (hwm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hfae).symm.trans
      (hf.comp_ae_eq.trans (hfae.mono fun _ hx ↦ congrArg (c * ·) hx))
  obtain ⟨_, hx_eq⟩ := hca.exists
  exact ⟨mul_right_cancel₀ ha_ne (hx_eq.symm.trans (one_mul a).symm), a, ha_ne, hfae⟩

/-- **Trivial point spectrum of weakly mixing systems.** On a nonzero finite measure space, every
weakly mixing transformation has measurable point spectrum `{1}`. -/
theorem IsWeaklyMixing.koopmanPointSpectrum_eq_singleton (hwm : IsWeaklyMixing T μ) (hμ : μ ≠ 0) :
    koopmanPointSpectrum T μ = {1} :=
  Subset.antisymm
    (fun _ ⟨_, hf⟩ ↦ mem_singleton_iff.mpr
      (hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction hf).1)
    (singleton_subset_iff.mpr (one_mem_koopmanPointSpectrum T hμ))

/-- On a nonzero finite measure space, every weakly mixing transformation has `L²` point spectrum
`{1}`. -/
theorem IsWeaklyMixing.koopmanL2PointSpectrum_eq_singleton (hwm : IsWeaklyMixing T μ)
    (hμ : μ ≠ 0) :
    koopmanL2PointSpectrum T μ hwm.measurePreserving = {1} := by
  have : IsFiniteMeasure μ := hwm.isFiniteMeasure
  exact (Ergodic.koopmanPointSpectrum_eq_koopmanL2PointSpectrum hwm.ergodic).symm.trans
    (hwm.koopmanPointSpectrum_eq_singleton hμ)

/-- **Weak mixing precludes discrete spectrum when `dim_ℂ L²(μ; ℂ) > 1`.** Formulated via
`1 < Module.rank ℂ (Lp ℂ 2 μ)` so infinite-dimensional `L²` spaces avoid `Module.finrank = 0`
truncation. -/
theorem IsWeaklyMixing.not_hasDiscreteSpectrum_of_one_lt_rank (hwm : IsWeaklyMixing T μ)
    (hrank : 1 < Module.rank ℂ (Lp ℂ 2 μ)) : ¬ HasDiscreteSpectrum T μ := by
  have : IsFiniteMeasure μ := hwm.isFiniteMeasure
  intro hds
  have hT := hwm.measurePreserving
  have hdense := (hasDiscreteSpectrum_iff_of_isFiniteMeasure.mp hds).choose_spec
  let u₀ : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
  have hu₀_coe : (⇑u₀ : X → ℂ) =ᵐ[μ] Function.const X 1 :=
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ Set.univ) (c := (1 : ℂ))).trans
      (Eventually.of_forall fun _ ↦ by simp)
  let S : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ {u₀}
  have hsub : Submodule.span ℂ
      {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v} ≤ S := by
    refine Submodule.span_le.mpr fun v ⟨c, hv⟩ ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv0
    · exact S.zero_mem
    · obtain ⟨_, a, _, hae⟩ := hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction
        (hT.isKoopmanEigenfunction_of_koopman_smul hv0 hv)
      have hv_eq : v = a • u₀ := Lp.ext_iff.mpr <|
        hae.trans ((Lp.coeFn_smul a u₀).trans (hu₀_coe.mono fun _ hx ↦ by simp [hx])).symm
      exact hv_eq ▸ Submodule.smul_mem S a (Submodule.subset_span (mem_singleton u₀))
  have hclosed : IsClosed (S : Set (Lp ℂ 2 μ)) := Submodule.isClosed_of_finiteDimensional S
  have hS_top : S = ⊤ := top_unique fun w _ ↦ by
    have hw_cl : w ∈ (Submodule.span ℂ
        {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure :=
      hdense.symm ▸ Submodule.mem_top
    have hw_Scl : (w : Lp ℂ 2 μ) ∈ (S.topologicalClosure : Set (Lp ℂ 2 μ)) :=
      Submodule.topologicalClosure_mono hsub hw_cl
    rwa [Submodule.topologicalClosure_coe, hclosed.closure_eq] at hw_Scl
  have hle : Module.rank ℂ (Lp ℂ 2 μ) ≤ 1 := rank_le_one u₀ fun w ↦ by
    have hwS : w ∈ S := by rw [hS_top]; trivial
    exact Submodule.mem_span_singleton.mp hwS
  exact hrank.not_ge hle

/-- If a finite measure space `(X, μ)` admits a measurable set `A` with `μ A ≠ 0` and `μ Aᶜ ≠ 0`,
then `1 < Module.rank ℂ (Lp ℂ 2 μ)`. -/
theorem one_lt_rank_Lp_two_of_exists_measurableSet [IsFiniteMeasure μ]
    (hA : ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) :
    1 < Module.rank ℂ (Lp ℂ 2 μ) := by
  rcases hA with ⟨A, hAm, hμA, hμAc⟩
  let e₀ : Lp ℂ 2 μ := indicatorConstLp 2 hAm (measure_ne_top μ A) (1 : ℂ)
  let e₁ : Lp ℂ 2 μ := indicatorConstLp 2 hAm.compl (measure_ne_top μ Aᶜ) (1 : ℂ)
  let v : ULift.{u} Bool → Lp ℂ 2 μ := fun b ↦ if b.down then e₀ else e₁
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c ⟨true⟩ • e₀ + c ⟨false⟩ • e₁ = 0 := by
      have hcard : (Finset.univ : Finset (ULift.{u} Bool)) = {⟨true⟩, ⟨false⟩} := by
        ext ⟨b⟩; cases b <;> simp
      rw [hcard, Finset.sum_pair (by decide)] at hc; simpa [v] using hc
    have hae0 := (Lp.ext_iff.mp hsum).trans (Lp.coeFn_zero _ _ _)
    have he₀ := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hAm)
      (hμs := measure_ne_top μ A) (c := (1 : ℂ))
    have he₁ := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Aᶜ) (hs := hAm.compl)
      (hμs := measure_ne_top μ Aᶜ) (c := (1 : ℂ))
    have hcomb : ∀ᵐ x ∂μ, c ⟨true⟩ * A.indicator (fun _ ↦ (1 : ℂ)) x +
        c ⟨false⟩ * Aᶜ.indicator (fun _ ↦ (1 : ℂ)) x = 0 := by
      filter_upwards [hae0, Lp.coeFn_add (c ⟨true⟩ • e₀) (c ⟨false⟩ • e₁),
        Lp.coeFn_smul (c ⟨true⟩) e₀, Lp.coeFn_smul (c ⟨false⟩) e₁, he₀, he₁] with
        x hx0 hadd hsm₀ hsm₁ hx₀ hx₁
      have h1 : (c ⟨true⟩ • e₀ + c ⟨false⟩ • e₁) x = 0 := hx0
      rw [hadd] at h1; dsimp at h1; rw [hsm₀, hsm₁] at h1; dsimp at h1; rwa [hx₀, hx₁] at h1
    rintro ⟨b⟩; cases b
    · by_contra hc_false
      exact hμAc (ae_iff.mp (hcomb.mono fun x hx ↦ by by_contra hxA; simp [hxA, hc_false] at hx))
    · by_contra hc_true
      have hae : ∀ᵐ x ∂μ, x ∉ A := hcomb.mono fun x hx hxA ↦ by
        have hxAc : x ∉ Aᶜ := not_not_intro hxA; simp [hxA, hxAc, hc_true] at hx
      have h0 := ae_iff.mp hae
      simp only [Classical.not_not, Set.ofPred_mem_eq] at h0; exact hμA h0
  have hcard : (2 : Cardinal.{u}) ≤ Module.rank ℂ (Lp ℂ 2 μ) := by
    simpa [Cardinal.mk_uLift] using hli.cardinal_le_rank
  exact lt_of_lt_of_le (by norm_num) hcard

/-- **Weak mixing precludes discrete spectrum on non-atomic / multi-event spaces.** If `(X, μ)`
admits a measurable event `A` with `μ A ≠ 0` and `μ Aᶜ ≠ 0`, then no weakly mixing transformation
on `(X, μ)` has discrete spectrum. -/
theorem IsWeaklyMixing.not_hasDiscreteSpectrum_of_exists_measurableSet (hwm : IsWeaklyMixing T μ)
    (hA : ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) : ¬ HasDiscreteSpectrum T μ := by
  have : IsFiniteMeasure μ := hwm.isFiniteMeasure
  exact hwm.not_hasDiscreteSpectrum_of_one_lt_rank (one_lt_rank_Lp_two_of_exists_measurableSet hA)
end WeakMixing
end MeasureTheory

/-! ### 4. Discrete spectrum and spectral rigidity of circle rotations -/
namespace AddCircle
section Rotations
open MeasureTheory
private lemma fourier_add_pt {p : ℝ} (n : ℤ) (a x : AddCircle p) :
    fourier n (a + x) = fourier n a * fourier n x := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

variable {p : ℝ} [hp : Fact (0 < p)]

/-- Every Fourier character `fourier n` (`n : ℤ`) on `AddCircle p` is a measurable Koopman
eigenfunction of `(a + ·)` with eigenvalue `fourier n a` for `AddCircle.haarAddCircle`. -/
theorem isKoopmanEigenfunction_fourier (a : AddCircle p) (n : ℤ) :
    IsKoopmanEigenfunction (a + ·) haarAddCircle (fourier n a) (fourier n) := by
  refine ⟨(fourier n).continuous.aestronglyMeasurable, fun h0 ↦ ?_,
    Eventually.of_forall fun x ↦ fourier_add_pt n a x⟩
  have hfalse : ∀ᵐ _ ∂(@haarAddCircle p hp), False := h0.mono fun x hx ↦ by
    dsimp at hx; exact Circle.coe_ne_zero _ hx
  exact IsProbabilityMeasure.ne_zero (@haarAddCircle p hp)
    (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse))

/-- The `L²` Fourier character `fourierLp 2 n` is an eigenvector of the Koopman linear isometry of
`(a + ·)` on `Lp ℂ 2 haarAddCircle` with eigenvalue `fourier n a`. -/
theorem compMeasurePreservingₗᵢ_fourierLp (a : AddCircle p) (n : ℤ) :
    Lp.compMeasurePreservingₗᵢ ℂ (a + ·) (measurePreserving_add_left haarAddCircle a)
      (fourierLp 2 n) = fourier n a • fourierLp 2 n := by
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  let φ : C(AddCircle p, AddCircle p) := ⟨(a + ·), continuous_const.add continuous_id⟩
  have hcomp : (fourier n).comp φ = fourier n a • fourier n := by ext x; exact fourier_add_pt n a x
  exact (Lp.compMeasurePreserving_toLp ℂ (fourier n) φ
    (measurePreserving_add_left haarAddCircle a)).trans (hcomp ▸ map_smul _ _ _)

/-- **Every circle rotation has discrete spectrum** with respect to `AddCircle.haarAddCircle`. -/
theorem hasDiscreteSpectrum_add_left (a : AddCircle p) :
    HasDiscreteSpectrum (a + ·) (@haarAddCircle p hp) := by
  refine ⟨inferInstance, measurePreserving_add_left haarAddCircle a, top_unique ?_⟩
  rw [← span_fourierLp_closure_eq_top (T := p) (p := 2) ENNReal.ofNat_ne_top]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨n, hn⟩ ↦
    hn ▸ ⟨fourier n a, compMeasurePreservingₗᵢ_fourierLp a n⟩)

private lemma ergodic_add_left_haarAddCircle_iff {a : AddCircle p} :
    Ergodic (a + ·) (@haarAddCircle p hp) ↔ addOrderOf a = 0 := by
  rw [← AddCircle.ergodic_add_left]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp.out).ne'
  refine ⟨fun h ↦ volume_eq_smul_haarAddCircle (T := p) ▸ h.smul_measure (ENNReal.ofReal p),
    fun h ↦ ?_⟩
  have hhaar : (@haarAddCircle p hp) = (ENNReal.ofReal p)⁻¹ • (volume : Measure (AddCircle p)) := by
    rw [volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel hp_ne0 ENNReal.ofReal_ne_top, one_smul]
  exact hhaar ▸ h.smul_measure (ENNReal.ofReal p)⁻¹

/-- **Point spectrum of an ergodic circle rotation.** When `addOrderOf a = 0`, the Koopman point
spectrum of `(a + ·)` with respect to `AddCircle.haarAddCircle` is `{fourier n a | n : ℤ}`. -/
theorem koopmanPointSpectrum_add_left_eq_range {a : AddCircle p} (ha : addOrderOf a = 0) :
    koopmanPointSpectrum (a + ·) (@haarAddCircle p hp) = Set.range (fun n : ℤ ↦ fourier n a) := by
  refine Subset.antisymm ?_ (fun _ ⟨n, hn⟩ ↦ hn ▸
    (isKoopmanEigenfunction_fourier a n).mem_koopmanPointSpectrum)
  intro c hc
  have herg : Ergodic (a + ·) (@haarAddCircle p hp) := ergodic_add_left_haarAddCircle_iff.mpr ha
  have hc_norm : ‖c‖ = 1 := Ergodic.norm_eq_one_of_mem_koopmanPointSpectrum herg hc
  rw [Ergodic.koopmanPointSpectrum_eq_koopmanL2PointSpectrum herg] at hc
  rcases hc with ⟨v, hv0, hv⟩
  by_contra hc_notMem
  have horth : ∀ n : ℤ, ⟪fourierBasis n, v⟫_ℂ = 0 := fun n ↦ by
    rw [coe_fourierBasis]
    have hne : fourier n a ≠ c := fun heq ↦ hc_notMem ⟨n, heq⟩
    have hvn := herg.toMeasurePreserving.inner_eq_zero_of_koopman_smul_of_norm_eq_one
      hv (compMeasurePreservingₗᵢ_fourierLp a n) hc_norm hne.symm
    simpa using congrArg conj hvn
  refine hv0 (fourierBasis.repr.injective ?_)
  ext n; simpa [fourierBasis.repr_apply_apply] using horth n

private lemma fourier_one_injective : Function.Injective (@fourier p 1) := fun _ _ hxy ↦
  AddCircle.injective_toCircle hp.out.ne' (Subtype.ext (by simpa only [fourier_one] using hxy))

private lemma infinite_range_fourier_of_addOrderOf_eq_zero {a : AddCircle p}
    (ha : addOrderOf a = 0) : (Set.range (fun n : ℤ ↦ fourier n a)).Infinite := by
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  have h1 : fourier 1 (m • a) = fourier 1 (n • a) := by simpa [fourier_apply] using hmn
  have hsmul : (m - n) • a = 0 := by rw [sub_zsmul, fourier_one_injective h1]; abel
  by_contra hne
  exact (addOrderOf_eq_zero_iff.mp ha)
    (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m - n, sub_ne_zero.mpr hne, hsmul⟩)

private lemma pow_eq_one_of_mem_koopmanPointSpectrum_add_left_of_nsmul_eq_zero
    {a : AddCircle p} {q : ℕ} (hq0 : q • a = 0) {c : ℂ}
    (hc : c ∈ koopmanPointSpectrum (a + ·) (@haarAddCircle p hp)) : c ^ q = 1 := by
  rcases hc with ⟨f, hf⟩
  have hmp := measurePreserving_add_left (@haarAddCircle p hp) a
  have hiter_ae : ∀ k : ℕ, f ∘ (a + ·)^[k] =ᵐ[haarAddCircle] fun x ↦ c ^ k * f x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ, ← Function.comp_assoc]
      exact (hmp.quasiMeasurePreserving.ae_eq_comp ih).trans (hf.comp_ae_eq.mono fun x hx ↦ by
        dsimp [Function.comp_apply] at hx ⊢; rw [hx, pow_succ]; ring)
  have hiter_pt : ∀ (k : ℕ) (x : AddCircle p), (a + ·)^[k] x = k • a + x := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ', Function.comp_apply, ih, succ_nsmul', add_assoc]
  have hid : (a + ·)^[q] = (id : AddCircle p → AddCircle p) := by
    ext x; rw [hiter_pt, hq0, zero_add, id_eq]
  have hself : f =ᵐ[haarAddCircle] fun x ↦ c ^ q * f x := by simpa [hid] using hiter_ae q
  by_contra hcq
  refine hf.not_ae_eq_zero (hself.mono fun x hx ↦ ?_)
  have hsub : (1 - c ^ q) * f x = 0 := by linear_combination hx
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hcq))

/-- **Spectral determination of circle rotation angles up to sign.** If `addOrderOf a₁ = 0` and
`(a₁ + ·)` and `(a₂ + ·)` have the same Koopman point spectrum on `AddCircle.haarAddCircle`, then
`a₂ = a₁ ∨ a₂ = -a₁`. -/
theorem eq_or_eq_neg_of_koopmanPointSpectrum_eq {a₁ a₂ : AddCircle p} (ha₁ : addOrderOf a₁ = 0)
    (hspec : koopmanPointSpectrum (a₁ + ·) (@haarAddCircle p hp) =
      koopmanPointSpectrum (a₂ + ·) (@haarAddCircle p hp)) :
    a₂ = a₁ ∨ a₂ = -a₁ := by
  have hinf₁ : (koopmanPointSpectrum (a₁ + ·) (@haarAddCircle p hp)).Infinite :=
    koopmanPointSpectrum_add_left_eq_range ha₁ ▸ infinite_range_fourier_of_addOrderOf_eq_zero ha₁
  have ha₂ : addOrderOf a₂ = 0 := by
    by_contra ha₂_ne
    let q : ℕ := addOrderOf a₂
    have hfin : {z : ℂ | z ^ q = 1}.Finite := by
      let P : Polynomial ℂ := Polynomial.X ^ q - 1
      have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero ha₂_ne) 1
      refine P.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      exact sub_eq_zero.mpr hz
    exact hinf₁ (hspec ▸ hfin.subset fun _ hc ↦
      pow_eq_one_of_mem_koopmanPointSpectrum_add_left_of_nsmul_eq_zero
        (addOrderOf_nsmul_eq_zero a₂) hc)
  have hrange : Set.range (fun n : ℤ ↦ fourier n a₁) = Set.range (fun n : ℤ ↦ fourier n a₂) := by
    rw [← koopmanPointSpectrum_add_left_eq_range ha₁,
      ← koopmanPointSpectrum_add_left_eq_range ha₂, hspec]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, fourier m a₁ = fourier 1 a₂ := by
    rw [← mem_range, hrange]; exact ⟨1, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, fourier k a₂ = fourier 1 a₁ := by
    rw [← mem_range, ← hrange]; exact ⟨1, rfl⟩
  have ha₂_eq : a₂ = m • a₁ := fourier_one_injective (by simpa [fourier_apply] using hm.symm)
  have ha₁_eq : a₁ = k • a₂ := fourier_one_injective (by simpa [fourier_apply] using hk.symm)
  have hkm_smul : (k * m - 1) • a₁ = 0 := by
    rw [sub_zsmul, one_zsmul, mul_zsmul, ← ha₂_eq, ← ha₁_eq]; abel
  have hkm_one : k * m = 1 := by
    by_contra hne
    exact (addOrderOf_eq_zero_iff.mp ha₁)
      (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k * m - 1, sub_ne_zero.mpr hne, hkm_smul⟩)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkm_one with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl (by simpa using ha₂_eq)
  · exact Or.inr (by simpa using ha₂_eq)

/-- Complete characterization of Koopman point-spectrum equality for an ergodic circle rotation
(`addOrderOf a₁ = 0`). -/
theorem koopmanPointSpectrum_add_left_eq_iff {a₁ a₂ : AddCircle p} (ha₁ : addOrderOf a₁ = 0) :
    koopmanPointSpectrum (a₁ + ·) (@haarAddCircle p hp) =
        koopmanPointSpectrum (a₂ + ·) (@haarAddCircle p hp) ↔
      a₂ = a₁ ∨ a₂ = -a₁ := by
  refine ⟨eq_or_eq_neg_of_koopmanPointSpectrum_eq ha₁, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · have ha₂ : addOrderOf (-a₁) = 0 := by rwa [addOrderOf_neg]
    rw [koopmanPointSpectrum_add_left_eq_range ha₁, koopmanPointSpectrum_add_left_eq_range ha₂]
    ext c
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by simpa [fourier_apply] using hn⟩,
      fun ⟨n, hn⟩ ↦ ⟨-n, by simpa [fourier_apply] using hn⟩⟩

/-- **Homeomorphic Haar conjugacy.** Isospectral circle rotations with `addOrderOf a₁ = 0` are
conjugate by a `haarAddCircle`-preserving homeomorphism of `AddCircle p`. -/
theorem exists_homeomorph_semiconj_of_koopmanPointSpectrum_eq
    {a₁ a₂ : AddCircle p} (ha₁ : addOrderOf a₁ = 0)
    (hspec : koopmanPointSpectrum (a₁ + ·) (@haarAddCircle p hp) =
      koopmanPointSpectrum (a₂ + ·) (@haarAddCircle p hp)) :
    ∃ h : AddCircle p ≃ₜ AddCircle p,
      MeasurePreserving h (@haarAddCircle p hp) (@haarAddCircle p hp) ∧
        Function.Semiconj h (a₁ + ·) (a₂ + ·) := by
  rcases eq_or_eq_neg_of_koopmanPointSpectrum_eq ha₁ hspec with rfl | rfl
  · exact ⟨Homeomorph.refl (AddCircle p), MeasurePreserving.id haarAddCircle, fun _ ↦ rfl⟩
  · exact ⟨Homeomorph.neg (AddCircle p), Measure.measurePreserving_neg haarAddCircle,
      fun x ↦ neg_add a₁ x⟩

/-- **Combined Kronecker circle rotation spectral rigidity.** When `addOrderOf a₁ = 0`, equality of
Koopman point spectra forces both `a₂ = a₁ ∨ a₂ = -a₁` and topological Haar-measure-preserving
conjugacy between `(a₁ + ·)` and `(a₂ + ·)`. -/
theorem spectral_rigidity_add_left {a₁ a₂ : AddCircle p} (ha₁ : addOrderOf a₁ = 0)
    (hspec : koopmanPointSpectrum (a₁ + ·) (@haarAddCircle p hp) =
      koopmanPointSpectrum (a₂ + ·) (@haarAddCircle p hp)) :
    (a₂ = a₁ ∨ a₂ = -a₁) ∧
      ∃ h : AddCircle p ≃ₜ AddCircle p,
        MeasurePreserving h (@haarAddCircle p hp) (@haarAddCircle p hp) ∧
          Function.Semiconj h (a₁ + ·) (a₂ + ·) :=
  ⟨eq_or_eq_neg_of_koopmanPointSpectrum_eq ha₁ hspec,
    exists_homeomorph_semiconj_of_koopmanPointSpectrum_eq ha₁ hspec⟩
end Rotations
end AddCircle

/-! ### 5. Domain-authentic nontrivial witnesses -/
namespace MeasureTheory
section Witnesses
private lemma addOrderOf_sqrt_two_unitAddCircle :
    addOrderOf (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq; rw [div_one] at hq
  exact irrational_sqrt_two ⟨q, hq⟩

/-- **Nontrivial positive witness for `HasDiscreteSpectrum`** on `AddCircle (1 : ℝ)`. -/
theorem exists_nontrivial_hasDiscreteSpectrum :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)),
      Nontrivial (AddCircle (1 : ℝ)) ∧ IsProbabilityMeasure μ ∧ 1 < Module.rank ℂ (Lp ℂ 2 μ) ∧
        Ergodic T μ ∧ HasDiscreteSpectrum T μ ∧ ¬ IsWeaklyMixing T μ := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have ha_ord : addOrderOf a = 0 := addOrderOf_sqrt_two_unitAddCircle
  have hds := AddCircle.hasDiscreteSpectrum_add_left (p := 1) a
  have hrank : 1 < Module.rank ℂ (Lp ℂ 2 (@AddCircle.haarAddCircle 1 hp)) := lt_of_lt_of_le
    Cardinal.one_lt_aleph0 ((AddCircle.orthonormal_fourier (T :=
        1)).linearIndependent.aleph0_le_rank)
  exact ⟨@AddCircle.haarAddCircle 1 hp, (a + ·),
    ⟨0, a, fun h0a ↦ by simpa [ha_ord] using congrArg addOrderOf h0a⟩, inferInstance, hrank,
    AddCircle.ergodic_add_left_haarAddCircle_iff.mpr ha_ord, hds,
    fun hwm ↦ hwm.not_hasDiscreteSpectrum_of_one_lt_rank hrank hds⟩

/-- **Nontrivial negative witness for `HasDiscreteSpectrum`.** On `ℕ → Bool`, the one-sided
Bernoulli shift over `uniformBoolMeasure` is probability-preserving, weakly mixing, and ergodic on a
space with `1 < Module.rank ℂ (Lp ℂ 2 μ)`, yet fails `HasDiscreteSpectrum`. -/
theorem exists_nontrivial_not_hasDiscreteSpectrum :
    ∃ (μ : Measure (ℕ → Bool)) (T : (ℕ → Bool) → (ℕ → Bool)),
      Nontrivial (ℕ → Bool) ∧ IsProbabilityMeasure μ ∧
        (∃ A : Set (ℕ → Bool), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        1 < Module.rank ℂ (Lp ℂ 2 μ) ∧ IsWeaklyMixing T μ ∧
        Ergodic T μ ∧ ¬ HasDiscreteSpectrum T μ := by
  obtain ⟨μ, T, hprob, hA, hsm⟩ := exists_nontrivial_isStronglyMixing
  have hwm : IsWeaklyMixing T μ := hsm.isWeaklyMixing
  have : IsFiniteMeasure μ := hwm.isFiniteMeasure
  exact ⟨μ, T, inferInstance, hprob, hA, one_lt_rank_Lp_two_of_exists_measurableSet hA, hwm,
    hwm.ergodic, hwm.not_hasDiscreteSpectrum_of_exists_measurableSet hA⟩

/-- **Nontrivial positive and negative witness for `IsKoopmanEigenfunction`.** On
`AddCircle (1 : ℝ)`, `fourier 1` is a measurable Koopman eigenfunction of the irrational rotation by
`√2` with eigenvalue `fourier 1 a ≠ 1`, and fails `IsKoopmanEigenfunction` at eigenvalue `1`. -/
theorem exists_nontrivial_isKoopmanEigenfunction_and_not :
    ∃ (μ : Measure (AddCircle (1 : ℝ))) (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      (c : ℂ) (f : AddCircle (1 : ℝ) → ℂ),
      Nontrivial (AddCircle (1 : ℝ)) ∧ IsProbabilityMeasure μ ∧ c ≠ 1 ∧
        IsKoopmanEigenfunction T μ c f ∧ ¬ IsKoopmanEigenfunction T μ 1 f := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have ha_ord : addOrderOf a = 0 := addOrderOf_sqrt_two_unitAddCircle
  have ha_ne0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha_ord
  have hc_ne1 : @AddCircle.fourier 1 1 a ≠ 1 := fun hc1 ↦ ha_ne0 <|
    AddCircle.injective_toCircle one_ne_zero <| Subtype.ext <| by
      simpa only [AddCircle.fourier_one] using hc1.trans (@AddCircle.fourier_eval_zero 1 1).symm
  have hf_eig := AddCircle.isKoopmanEigenfunction_fourier (p := 1) a 1
  refine ⟨@AddCircle.haarAddCircle 1 hp, (a + ·), @AddCircle.fourier 1 1 a, @AddCircle.fourier 1 1,
    ⟨0, a, ha_ne0.symm⟩, inferInstance, hc_ne1, hf_eig, fun hf1 ↦ ?_⟩
  have hboth := hf_eig.comp_ae_eq.symm.trans hf1.comp_ae_eq
  refine hf_eig.not_ae_eq_zero (hboth.mono fun x hx ↦ ?_)
  have hsub : (@AddCircle.fourier 1 1 a - 1) * @AddCircle.fourier 1 1 x = 0 := by
      linear_combination hx
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne1)
end Witnesses
end MeasureTheory
