/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# Complex Spherical Harmonics as a Hilbert Basis of `L²(S²)`

Constructs the complete orthonormal `HilbertBasis` of `Lp ℂ 2 (volume : Measure E3).toSphere`
formed by the complex three-dimensional spherical harmonics `SphericalHarmonic.sphereHarmonic3D ℓ m`
(`ℓ : ℕ`, `m ∈ Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`).

Orthonormality follows from `SphericalHarmonic.integral_unitSphere3D` and
`SphericalHarmonic.sphericalInner_sphericalHarmonic`. Completeness combines the dimension count
`SphericalHarmonic.finrank_complexSphericalHarmonicSubmodule3D` (`= 2 * ℓ + 1`) with the
completeness of harmonic polynomial restrictions on the sphere
(`TauCeti.eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero`).

## Main declarations

* `SphericalHarmonic.sphereHarmonic3DLp`: `L²(S²; ℂ)` vector of `sphereHarmonic3D ℓ m`.
* `SphericalHarmonic.sphereHarmonic3DLp_def`, `SphericalHarmonic.coeFn_sphereHarmonic3DLp`.
* `SphericalHarmonic.inner_sphereHarmonic3DLp`: Kronecker-delta `L²(S²)` inner product.
* `SphericalHarmonic.orthonormal_sphereHarmonic3DLp`: orthonormality on
  `Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`.
* `SphericalHarmonic.orthogonal_span_sphereHarmonic3DLp_eq_bot`: trivial orthogonal complement.
* `SphericalHarmonic.sphereHarmonic3DHilbertBasis`: complete orthonormal `HilbertBasis` of
  `Lp ℂ 2 (volume : Measure E3).toSphere`.
* `SphericalHarmonic.sphereHarmonic3DHilbertBasis_apply`,
  `SphericalHarmonic.coeFn_sphereHarmonic3DHilbertBasis`,
  `SphericalHarmonic.sphereHarmonic3DHilbertBasis_repr_apply`,
  `SphericalHarmonic.hasSum_sphereHarmonic3DLp_expansion`,
  `SphericalHarmonic.tsum_inner_mul_inner_sphereHarmonic3DLp`,
  `SphericalHarmonic.tsum_norm_sq_inner_sphereHarmonic3DLp`.

## References

* Kevin Hernández, *Completeness of the Klein-Gordon oscillator eigenfunctions via Hermite and
  Laguerre polynomials*, arXiv:2605.21791 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Real

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The `(ℓ, m)` complex spherical harmonic embedded into
`Lp ℂ 2 (volume : Measure E3).toSphere`. -/
def sphereHarmonic3DLp (ℓ : ℕ) (m : ℤ) :
    Lp ℂ 2 (volume : Measure E3).toSphere :=
  ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ (sphereHarmonic3D ℓ m)

/-- Definitional unfolding of `SphericalHarmonic.sphereHarmonic3DLp`. -/
theorem sphereHarmonic3DLp_def (ℓ : ℕ) (m : ℤ) :
    sphereHarmonic3DLp ℓ m =
      ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ (sphereHarmonic3D ℓ m) := by
  unfold sphereHarmonic3DLp
  rfl

/-- Almost-everywhere representative of `sphereHarmonic3DLp ℓ m` on `S²`. -/
theorem coeFn_sphereHarmonic3DLp (ℓ : ℕ) (m : ℤ) :
    ⇑(sphereHarmonic3DLp ℓ m) =ᵐ[(volume : Measure E3).toSphere]
      ⇑(sphereHarmonic3D ℓ m) := by
  rw [sphereHarmonic3DLp_def]
  exact (sphereHarmonic3D ℓ m).coeFn_toAEEqFun (volume : Measure E3).toSphere

/-- Exact `L²(S²)` inner product of complex spherical harmonics:
`⟪Y_{ℓ₁}^{m₁}, Y_{ℓ₂}^{m₂}⟫ = δ_{(ℓ₁, m₁), (ℓ₂, m₂)}` for `|m₁| ≤ ℓ₁` and `|m₂| ≤ ℓ₂`. -/
theorem inner_sphereHarmonic3DLp {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    inner ℂ (sphereHarmonic3DLp ℓ₁ m₁) (sphereHarmonic3DLp ℓ₂ m₂) =
      if (ℓ₁, m₁) = (ℓ₂, m₂) then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun ω : S2 ↦ inner ℂ (sphereHarmonic3DLp ℓ₁ m₁ ω) (sphereHarmonic3DLp ℓ₂ m₂ ω))
      =ᵐ[(volume : Measure E3).toSphere]
      fun ω : S2 ↦ star (sphereHarmonic3D ℓ₁ m₁ ω) * sphereHarmonic3D ℓ₂ m₂ ω := by
    filter_upwards [coeFn_sphereHarmonic3DLp ℓ₁ m₁, coeFn_sphereHarmonic3DLp ℓ₂ m₂] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply']
    rfl
  rw [integral_congr_ae hae]
  have hint : Integrable
      (fun ω : S2 ↦ star (sphereHarmonic3D ℓ₁ m₁ ω) * sphereHarmonic3D ℓ₂ m₂ ω)
      (volume : Measure E3).toSphere :=
    ((sphereHarmonic3D ℓ₁ m₁).continuous.star.mul
      (sphereHarmonic3D ℓ₂ m₂).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_unitSphere3D hint]
  have houter : ∫ θ in (0 : ℝ)..π,
      (∫ φ in (0 : ℝ)..(2 * π),
        star (sphereHarmonic3D ℓ₁ m₁ (colatSpherePoint θ φ)) *
          sphereHarmonic3D ℓ₂ m₂ (colatSpherePoint θ φ)) * (Real.sin θ : ℂ) =
      sphericalInner (sphericalHarmonic ℓ₂ m₂) (sphericalHarmonic ℓ₁ m₁) := by
    rw [sphericalInner_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [sphereHarmonic3D_colatSpherePoint ℓ₁ m₁ hθ φ,
      sphereHarmonic3D_colatSpherePoint ℓ₂ m₂ hθ φ, mul_comm]
  rw [houter, sphericalInner_sphericalHarmonic hm₂ hm₁]
  by_cases heq : (ℓ₁, m₁) = (ℓ₂, m₂)
  · simp [heq]
  · have hneq : (ℓ₂, m₂) ≠ (ℓ₁, m₁) := fun h ↦ heq h.symm
    simp [heq, hneq]

/-- Orthonormality of `(ℓ, m) ↦ sphereHarmonic3DLp ℓ m` indexed over
`Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`. -/
theorem orthonormal_sphereHarmonic3DLp :
    Orthonormal ℂ (fun idx : (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ↦
      sphereHarmonic3DLp idx.1 idx.2.val) := by
  rw [orthonormal_iff_ite]
  rintro ⟨ℓ₁, m₁⟩ ⟨ℓ₂, m₂⟩
  rw [inner_sphereHarmonic3DLp (abs_le.mpr m₁.property) (abs_le.mpr m₂.property)]
  by_cases h1 : ℓ₁ = ℓ₂
  · subst h1
    by_cases h2 : m₁ = m₂
    · simp [h2]
    · have hm : m₁.val ≠ m₂.val := fun h ↦ h2 (Subtype.ext h)
      simp [h2, hm]
  · simp [h1]

private def complexHarmonicLpSubmodule3D (ℓ : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure E3).toSphere) :=
  (MvPolynomial.harmonicSphereRestriction (Fin 3) ℓ).range.map
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure E3).toSphere ℂ).toLinearMap

private lemma finrank_complexHarmonicLpSubmodule3D (ℓ : ℕ) :
    Module.finrank ℂ (complexHarmonicLpSubmodule3D ℓ) = 2 * ℓ + 1 := by
  have hinj : Function.Injective
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure E3).toSphere ℂ).toLinearMap :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (volume : Measure E3).toSphere
  have heq : (MvPolynomial.harmonicSphereRestriction (Fin 3) ℓ).range ≃ₗ[ℂ]
      complexHarmonicLpSubmodule3D ℓ :=
    Submodule.equivMapOfInjective _ hinj (MvPolynomial.harmonicSphereRestriction (Fin 3) ℓ).range
  rw [← heq.finrank_eq, finrank_complexSphericalHarmonicSubmodule3D ℓ]

private lemma mem_span_degree_of_mem_complexHarmonicLpSubmodule3D (ℓ : ℕ)
    {v : Lp ℂ 2 (volume : Measure E3).toSphere} (hv : v ∈ complexHarmonicLpSubmodule3D ℓ) :
    v ∈ Submodule.span ℂ
      (Set.range fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ sphereHarmonic3DLp ℓ m.val) := by
  let b : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) → complexHarmonicLpSubmodule3D ℓ := fun m ↦
    ⟨sphereHarmonic3DLp ℓ m.val, Submodule.mem_map_of_mem
      (sphereHarmonic3D_mem_complexSphericalHarmonicSubmodule3D ℓ m.val)⟩
  have hb_orth : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    change inner ℂ (sphereHarmonic3DLp ℓ m₁.val) (sphereHarmonic3DLp ℓ m₂.val) =
      if m₁ = m₂ then 1 else 0
    rw [inner_sphereHarmonic3DLp (abs_le.mpr m₁.property) (abs_le.mpr m₂.property)]
    by_cases h : m₁ = m₂
    · simp [h]
    · have hm : m₁.val ≠ m₂.val := fun heq ↦ h (Subtype.ext heq)
      simp [h, hm]
  have hb_li : LinearIndependent ℂ b := hb_orth.linearIndependent
  have hne : Nonempty (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :=
    ⟨⟨0, by simp⟩⟩
  have hcard : Fintype.card (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) =
      Module.finrank ℂ (complexHarmonicLpSubmodule3D ℓ) := by
    rw [finrank_complexHarmonicLpSubmodule3D ℓ,
      show Fintype.card (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) = (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card by
        rw [← Set.toFinset_card, Set.toFinset_Icc],
      Int.card_Icc]
    omega
  have htop : Submodule.span ℂ (Set.range b) = ⊤ :=
    hb_li.span_eq_top_of_card_eq_finrank hcard
  have hmem : (⟨v, hv⟩ : complexHarmonicLpSubmodule3D ℓ) ∈ Submodule.span ℂ (Set.range b) := by
    rw [htop]
    trivial
  have hmap : Submodule.map (complexHarmonicLpSubmodule3D ℓ).subtype
      (Submodule.span ℂ (Set.range b)) =
      Submodule.span ℂ (Set.range fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
        sphereHarmonic3DLp ℓ m.val) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap]
  exact Submodule.mem_map_of_mem hmem

/-- Completeness of the complex spherical harmonics in `Lp ℂ 2 (volume.toSphere)`: the orthogonal
complement of their linear span is `⊥`. -/
theorem orthogonal_span_sphereHarmonic3DLp_eq_bot :
    (Submodule.span ℂ
      (Set.range fun idx : (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ↦
        sphereHarmonic3DLp idx.1 idx.2.val))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  refine TauCeti.eq_zero_of_forall_inner_toLp_harmonicSphereRestriction_eq_zero fun ℓ p ↦ ?_
  have hg_mem : ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ
      (MvPolynomial.harmonicSphereRestriction (Fin 3) ℓ p) ∈ complexHarmonicLpSubmodule3D ℓ :=
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ p)
  have hg_span := mem_span_degree_of_mem_complexHarmonicLpSubmodule3D ℓ hg_mem
  have hle : Submodule.span ℂ
        (Set.range fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ sphereHarmonic3DLp ℓ m.val) ≤
      Submodule.span ℂ (Set.range fun idx : (Σ d : ℕ, Set.Icc (-(d : ℤ)) (d : ℤ)) ↦
        sphereHarmonic3DLp idx.1 idx.2.val) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact Submodule.subset_span ⟨⟨ℓ, m⟩, rfl⟩
  exact Submodule.inner_right_of_mem_orthogonal (hle hg_span) hf

/-- **Complete orthonormal Hilbert basis of complex spherical harmonics** on
`Lp ℂ 2 (volume : Measure E3).toSphere`, indexed by `ℓ : ℕ` and
`m ∈ Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`. -/
def sphereHarmonic3DHilbertBasis :
    HilbertBasis (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ℂ
      (Lp ℂ 2 (volume : Measure E3).toSphere) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sphereHarmonic3DLp
    orthogonal_span_sphereHarmonic3DLp_eq_bot

/-- Evaluation of `sphereHarmonic3DHilbertBasis` at `(ℓ, m)`. -/
@[simp]
theorem sphereHarmonic3DHilbertBasis_apply (idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    sphereHarmonic3DHilbertBasis idx = sphereHarmonic3DLp idx.1 idx.2.val := by
  rw [sphereHarmonic3DHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Almost-everywhere representative of `sphereHarmonic3DHilbertBasis` on `S²`. -/
theorem coeFn_sphereHarmonic3DHilbertBasis (idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ⇑(sphereHarmonic3DHilbertBasis idx) =ᵐ[(volume : Measure E3).toSphere]
      ⇑(sphereHarmonic3D idx.1 idx.2.val) := by
  rw [sphereHarmonic3DHilbertBasis_apply]
  exact coeFn_sphereHarmonic3DLp idx.1 idx.2.val

/-- Coordinates of `f ∈ L²(S²; ℂ)` in `sphereHarmonic3DHilbertBasis`. -/
@[simp]
theorem sphereHarmonic3DHilbertBasis_repr_apply (f : Lp ℂ 2 (volume : Measure E3).toSphere)
    (idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    sphereHarmonic3DHilbertBasis.repr f idx = inner ℂ (sphereHarmonic3DLp idx.1 idx.2.val) f := by
  simpa using sphereHarmonic3DHilbertBasis.repr_apply_apply f idx

/-- **Spherical harmonic `L²(S²)` expansion**: every `f ∈ Lp ℂ 2 (volume.toSphere)` equals its
unconditionally convergent expansion in `sphereHarmonic3DLp`. -/
theorem hasSum_sphereHarmonic3DLp_expansion (f : Lp ℂ 2 (volume : Measure E3).toSphere) :
    HasSum (fun idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
      inner ℂ (sphereHarmonic3DLp idx.1 idx.2.val) f • sphereHarmonic3DLp idx.1 idx.2.val) f := by
  simpa using sphereHarmonic3DHilbertBasis.hasSum_repr f

/-- **Polarized Parseval identity** for complex spherical harmonics on `S²`. -/
theorem tsum_inner_mul_inner_sphereHarmonic3DLp
    (f g : Lp ℂ 2 (volume : Measure E3).toSphere) :
    ∑' idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      inner ℂ f (sphereHarmonic3DLp idx.1 idx.2.val) *
        inner ℂ (sphereHarmonic3DLp idx.1 idx.2.val) g = inner ℂ f g := by
  simpa using sphereHarmonic3DHilbertBasis.tsum_inner_mul_inner f g

/-- **Norm-squared Parseval identity** for complex spherical harmonics on `S²`. -/
theorem tsum_norm_sq_inner_sphereHarmonic3DLp (f : Lp ℂ 2 (volume : Measure E3).toSphere) :
    ∑' idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      ‖inner ℂ (sphereHarmonic3DLp idx.1 idx.2.val) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using sphereHarmonic3DHilbertBasis.tsum_norm_inner_sq f

end SphericalHarmonic
