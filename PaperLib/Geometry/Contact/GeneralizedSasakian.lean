module

public import PaperLib.Geometry.Contact.GeneralizedContact
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Symplectic.Manifold.Flat

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Canonical Poisson Structures and Generalized Sasakian Geometry

For a smooth generalized almost contact structure `(Φ, E₊, E₋)` on a finite-dimensional smooth
manifold `M`, the `TM`-projection of `Φ(0, df)` defines an alternating biderivation `canonicalB0`
and skew-adjoint sharp map `canonicalSharp`, whose sum with `e₋ ∧ e₊` gives the canonical
bivector `canonicalBivector` and bracket `canonicalPoissonBracket`. When `(Φ, E₊, E₋)` is normal
(`IsNormal`), `canonicalPoissonBracket` satisfies the Jacobi identity and therefore defines a
Poisson structure on `C^∞⟮I, M; ℝ⟯`, invariant under `B`-field gauge transformations.

Building on this, a generalized almost contact metric structure `(Φ, E₊, E₋, G)` is
**generalized Sasakian** (`GeneralizedAlmostContactMetric.IsGeneralizedSasakian`) when `(Φ, E₊, E₋)`
is normal, `dη ≠ 0`, and `id + e^t • (dη)♭ ∘ π♯` is bijective on `T^*_x M` for all `t : ℝ` and
`x : M`.

## Main declarations

- `PaperLib.GeneralizedContact.canonicalField0`, `PaperLib.GeneralizedContact.canonicalB0`,
  `PaperLib.GeneralizedContact.isAlternatingBiderivation_canonicalB0`.
- `PaperLib.GeneralizedContact.canonicalPoissonBracket`,
  `PaperLib.GeneralizedContact.canonicalSharp`,
  `PaperLib.GeneralizedContact.canonicalSharpSection`,
  `PaperLib.GeneralizedContact.canonicalBivector`,
  `PaperLib.GeneralizedContact.contMDiff_canonicalSharp`,
  `PaperLib.GeneralizedContact.canonicalBivector_skew`.
- `LinearGeneralizedAlmostContact.mem_eigOneZero_of_mem_lPlus_of_mem_lMinus`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.lPlus_inf_lMinus`.
- `PaperLib.GeneralizedContact.isPoissonBracket_canonicalB0`,
  `PaperLib.GeneralizedContact.vectorFieldDerivation_canonicalB0_ePlus`,
  `PaperLib.GeneralizedContact.vectorFieldDerivation_canonicalB0_eMinus`,
  `PaperLib.GeneralizedContact.commute_vectorFieldDerivation_ePlus_eMinus`,
  `PaperLib.GeneralizedContact.isPoissonBracket_canonicalPoissonBracket`.
- `PaperLib.GeneralizedContact.canonicalSharp_bFieldTransform`,
  `PaperLib.GeneralizedContact.canonicalBivector_bFieldTransform`,
  `PaperLib.GeneralizedContact.canonicalPoissonBracket_bFieldTransform`.
- `GeneralizedAlmostContactMetric.IsGeneralizedSasakian`,
  `GeneralizedAlmostContactMetric.isGeneralizedSasakian_bijective_iff_half`,
  `GeneralizedAlmostContactMetric.isGeneralizedSasakian_of_canonicalSharp_eq_zero`,
  `GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_finrank_le_one`,
  `GeneralizedAlmostContactMetric.isGeneralizedSasakian_bFieldTransform_iff`.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold PaperLib TauCeti VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

/-! ### Canonical Bivector, Sharp Map, and Alternating Biderivation -/

section CanonicalBivector

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contMDiff_pEndomorphismApply
    (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun x : M ↦
        TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) x
          ((P.atPoint x).toContinuousEndomorphism
            (0, SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x))) := by
  let df := SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f))
  have hzero : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M ↦ TotalSpace.mk' E (E := TangentSpace I) x (0 : TangentSpace I x)) :=
    contMDiff_zeroSection ℝ (TangentSpace I)
  have hin : ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun x : M ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) x
        (0, df x)) := fun x ↦
    (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mpr ⟨hzero x, df.contMDiff x⟩
  exact fun x ↦ (P.contMDiff_toEndomorphism x).clm_bundle_apply (hin x)

/-- Smooth vector field `x ↦ pr₁(Φ_x(0, df_x))` associated with a generalized almost contact
structure `P` and a smooth real function `f`. -/
def canonicalField0 (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ (P.atPoint x (0, (mvfderiv I f x).toLinearMap)).1, fun x ↦ by
    have hp := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp (contMDiff_pEndomorphismApply P f x)
    refine hp.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp⟩

/-- Pointwise evaluation formula for `canonicalField0`. -/
@[simp, grind =]
theorem canonicalField0_apply (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    canonicalField0 P f x = (P.atPoint x (0, (mvfderiv I f x).toLinearMap)).1 := by rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_coe_add (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I (⇑(f + g)) x = mvfderiv I (⇑f) x + mvfderiv I (⇑g) x := by
  rw [ContMDiffMap.coe_add]
  exact mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp))

private lemma canonicalField0_add (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) :
    canonicalField0 P (f + g) = canonicalField0 P f + canonicalField0 P g := by
  ext x
  simp only [canonicalField0_apply, ContMDiffSection.coe_add, Pi.add_apply]
  rw [show ((0 : TangentSpace I x), (mvfderiv I (f + g) x).toLinearMap) =
      ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap) +
        ((0 : TangentSpace I x), (mvfderiv I g x).toLinearMap) from
      Prod.ext (by simp) (LinearMap.ext fun v ↦ by
        simpa using congrArg (· v) (mvfderiv_coe_add f g x)),
    (P.atPoint x).apply_add, Prod.fst_add]

private lemma canonicalField0_smul (P : AlmostGeneralizedContactStructure I M) (c : ℝ)
    (f : C^∞⟮I, M; ℝ⟯) :
    canonicalField0 P (c • f) = c • canonicalField0 P f := by
  ext x
  simp only [canonicalField0_apply, ContMDiffSection.coe_smul, Pi.smul_apply]
  rw [show ((0 : TangentSpace I x), (mvfderiv I (c • f) x).toLinearMap) =
      c • ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap) from
      Prod.ext (by simp) (LinearMap.ext fun _ ↦ by simp),
    (P.atPoint x).apply_smul, Prod.smul_fst]

/-- The alternating `ℝ`-biderivation `B₀(f, g) = dg(pr₁(Φ(0, df)))` on `C^∞⟮I, M; ℝ⟯` induced by the
`T*M → TM` block of `Φ`. -/
def canonicalB0 (P : AlmostGeneralizedContactStructure I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ ℝ
    (fun f g ↦ SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction g))
      (canonicalField0 P f))
    (fun f₁ f₂ g ↦ by rw [canonicalField0_add, SmoothForm.evalVectorField_add_right])
    (fun c f g ↦ by rw [canonicalField0_smul, SmoothForm.evalVectorField_smul_right])
    (fun f g₁ g₂ ↦ by
      rw [show SmoothForm.ofFunction (g₁ + g₂) = SmoothForm.ofFunction g₁ + SmoothForm.ofFunction g₂
          by simp only [← SmoothForm.ofFunctionLinearMap_apply, map_add],
        map_add, SmoothForm.evalVectorField_add_left])
    (fun c f g ↦ by
      rw [show SmoothForm.ofFunction (c • g) = c • SmoothForm.ofFunction g
          by simp only [← SmoothForm.ofFunctionLinearMap_apply, map_smul],
        map_smul, SmoothForm.evalVectorField_smul_left])

/-- Definitional formula for `canonicalB0`. -/
theorem canonicalB0_def (P : AlmostGeneralizedContactStructure I M) (f g : C^∞⟮I, M; ℝ⟯) :
    canonicalB0 P f g =
      SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction g))
        (canonicalField0 P f) := by rfl

/-- Pointwise evaluation formula `canonicalB0 P f g x = dg_x(pr₁(Φ_x(0, df_x)))`. -/
@[simp, grind =]
theorem canonicalB0_apply (P : AlmostGeneralizedContactStructure I M) (f g : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    canonicalB0 P f g x = mvfderiv I g x ((P.atPoint x (0, (mvfderiv I f x).toLinearMap)).1) := by
  rw [canonicalB0_def, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, canonicalField0_apply]

/-- `canonicalB0 P` is an alternating `ℝ`-biderivation on `C^∞⟮I, M; ℝ⟯`. -/
theorem isAlternatingBiderivation_canonicalB0 (P : AlmostGeneralizedContactStructure I M) :
    (canonicalB0 P).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ContMDiffMap.ext fun x ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · let u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x) :=
      (0, (mvfderiv I f x).toLinearMap)
    have hsk := (P.atPoint x).skew_pairing u u
    rw [generalizedPairing_symm u (P.atPoint x u), ← two_mul, mul_eq_zero] at hsk
    rcases hsk with h2 | h0
    · norm_num at h2
    · change generalizedPairing ((P.atPoint x) u) u = 0 at h0
      rw [generalizedPairing_apply, map_zero, zero_add] at h0
      simpa [u] using h0
  · have hm := congrArg (· (canonicalField0 P f x))
      (mvfderiv_mul (g.contMDiff.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)))
    change mvfderiv I (⇑g * ⇑h) x (canonicalField0 P f x) = _ at hm
    rw [canonicalB0_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, canonicalB0_apply,
      canonicalB0_apply, ← canonicalField0_apply P f x, hm]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- The canonical bracket `π_M(f, g) = B₀(f, g) + (e₊ f)(e₋ g) - (e₋ f)(e₊ g)` associated with a
generalized almost contact structure `P`. -/
def canonicalPoissonBracket (P : AlmostGeneralizedContactStructure I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  canonicalB0 P +
    LinearMap.wedgeBiderivation
      (TauCeti.vectorFieldDerivation P.eMinusSection.1)
      (TauCeti.vectorFieldDerivation P.ePlusSection.1)

/-- Definitional formula for `canonicalPoissonBracket`. -/
theorem canonicalPoissonBracket_def (P : AlmostGeneralizedContactStructure I M) :
    canonicalPoissonBracket P =
      canonicalB0 P +
        LinearMap.wedgeBiderivation
          (TauCeti.vectorFieldDerivation P.eMinusSection.1)
          (TauCeti.vectorFieldDerivation P.ePlusSection.1) := by rfl

/-- Pointwise evaluation formula for `canonicalPoissonBracket`. -/
@[simp, grind =]
theorem canonicalPoissonBracket_apply (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    canonicalPoissonBracket P f g x =
      canonicalB0 P f g x +
        mvfderiv I f x (P.ePlusSection.1 x) * mvfderiv I g x (P.eMinusSection.1 x) -
        mvfderiv I f x (P.eMinusSection.1 x) * mvfderiv I g x (P.ePlusSection.1 x) := by
  rw [canonicalPoissonBracket_def, LinearMap.add_apply, LinearMap.add_apply,
    ContMDiffMap.coe_add, Pi.add_apply, LinearMap.wedgeBiderivation_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
  simp only [ContMDiffSection.vectorFieldDerivation_apply_apply]
  ring

/-- `canonicalPoissonBracket P` is always an alternating `ℝ`-biderivation on `C^∞⟮I, M; ℝ⟯`. -/
theorem isAlternatingBiderivation_canonicalPoissonBracket
    (P : AlmostGeneralizedContactStructure I M) :
    (canonicalPoissonBracket P).IsAlternatingBiderivation := by
  have h1 := isAlternatingBiderivation_canonicalB0 P
  have h2 := LinearMap.isAlternatingBiderivation_wedgeBiderivation
    (TauCeti.vectorFieldDerivation P.eMinusSection.1)
    (TauCeti.vectorFieldDerivation P.ePlusSection.1)
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_⟩
  · simp [canonicalPoissonBracket_def, h1.apply_self, h2.apply_self]
  · simp only [canonicalPoissonBracket_def, LinearMap.add_apply]
    rw [h1.leibniz_right, h2.leibniz_right]
    ring

/-- Pointwise cotangent-to-tangent sharp anchor `π♯_x : T^*_x M →L[ℝ] T_x M` associated with
`P`, given by `α ↦ pr₁(Φ_x(0, α)) + α(e₊(x)) e₋(x) - α(e₋(x)) e₊(x)`. -/
def canonicalSharp (P : AlmostGeneralizedContactStructure I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun α ↦
        (P.atPoint x ((0 : TangentSpace I x), α.toLinearMap)).1 +
          α (P.ePlusSection.1 x) • P.eMinusSection.1 x -
          α (P.eMinusSection.1 x) • P.ePlusSection.1 x
      map_add' := fun α β ↦ by
        have h : ((0 : TangentSpace I x), (α + β).toLinearMap) =
            ((0 : TangentSpace I x), α.toLinearMap) + ((0 : TangentSpace I x), β.toLinearMap) :=
          Prod.ext (by simp) (LinearMap.ext fun _ ↦ rfl)
        simp only [h, (P.atPoint x).apply_add, Prod.fst_add, add_apply, add_smul]; abel
      map_smul' := fun c α ↦ by
        have h : ((0 : TangentSpace I x), (c • α).toLinearMap) =
            c • ((0 : TangentSpace I x), α.toLinearMap) :=
          Prod.ext (by simp) (LinearMap.ext fun _ ↦ rfl)
        simp only [h, (P.atPoint x).apply_smul, Prod.smul_fst, smul_apply, smul_eq_mul,
          RingHom.id_apply]; module }

/-- Pointwise evaluation formula for `canonicalSharp`. -/
@[simp, grind =]
theorem canonicalSharp_apply (P : AlmostGeneralizedContactStructure I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    canonicalSharp P x α =
      (P.atPoint x ((0 : TangentSpace I x), α.toLinearMap)).1 +
        α (P.ePlusSection.1 x) • P.eMinusSection.1 x -
        α (P.eMinusSection.1 x) • P.ePlusSection.1 x := by rfl

/-- Evaluating `dg_x` on `canonicalSharp P x (df_x)` recovers `canonicalPoissonBracket P f g x`. -/
theorem canonicalPoissonBracket_eq_mvfderiv_canonicalSharp
    (P : AlmostGeneralizedContactStructure I M) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    canonicalPoissonBracket P f g x =
      mvfderiv I g x (canonicalSharp P x (mvfderiv I f x)) := by
  simp only [canonicalPoissonBracket_apply, canonicalB0_apply, canonicalSharp_apply, map_sub,
    map_add, map_smul, smul_eq_mul]

/-- Skew-adjointness `β(π♯_x α) = -α(π♯_x β)` of `canonicalSharp`. -/
theorem canonicalSharp_skew (P : AlmostGeneralizedContactStructure I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    β (canonicalSharp P x α) = -α (canonicalSharp P x β) := by
  have hsk := (P.atPoint x).skew_pairing (0, α.toLinearMap) (0, β.toLinearMap)
  change generalizedPairing (P.atPoint x (0, α.toLinearMap)) (0, β.toLinearMap) +
      generalizedPairing (0, α.toLinearMap) (P.atPoint x (0, β.toLinearMap)) = 0 at hsk
  simp only [generalizedPairing_apply, map_zero, ContinuousLinearMap.coe_coe,
    zero_add, add_zero] at hsk
  simp only [canonicalSharp_apply, map_sub, map_add, map_smul, smul_eq_mul]
  linarith

/-- Smoothness of `canonicalSharp P` as a bundle homomorphism section `T^* M → T M` (without
requiring `T2Space M` or `BoundarylessManifold I M`). -/
theorem contMDiff_canonicalSharp (P : AlmostGeneralizedContactStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
      (fun x : M ↦
        TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
          (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] TangentSpace I y)
          x (canonicalSharp P x)) := by
  rw [TauCeti.contMDiff_hom_bundle_iff]
  intro p
  have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞
      (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ q.proj) p :=
    (contMDiff_proj _).contMDiffAt
  have hzero : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) q.proj (0 : TangentSpace I q.proj)) p :=
    (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt.comp p hproj
  have hin : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
        TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) q.proj (0, q.snd)) p :=
    (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mpr ⟨hzero, contMDiffAt_id⟩
  have hPhi : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) q.proj
          ((P.atPoint q.proj (0, q.snd.toLinearMap)).1)) p := by
    have hp := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp
      (((P.contMDiff_toEndomorphism p.proj).comp p hproj).clm_bundle_apply hin)
    refine hp.1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    exact TotalSpace.ext rfl (heq_of_eq (by
      simp [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply]))
  have heP : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) q.proj (P.ePlusSection.1 q.proj)) p :=
    (P.ePlusSection.1.contMDiff p.proj).comp p hproj
  have heM : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) q.proj (P.eMinusSection.1 q.proj)) p :=
    (P.eMinusSection.1.contMDiff p.proj).comp p hproj
  have hα (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hX : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦
          TotalSpace.mk' E (E := TangentSpace I) q.proj (X q.proj)) p) :
      ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : TotalSpace (E →L[ℝ] ℝ) (CotangentFiber I M) ↦ q.snd (X q.proj)) p := by
    have h := (contMDiffAt_id : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      ∞ id p).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hX
    have hc := (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (𝕜 := ℝ) (IB := I)
      (F := ℝ) (E := Bundle.Trivial M ℝ) ⟨p.proj, p.snd (X p.proj)⟩).comp p h
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
  exact (hPhi.add_sectionAlong ((hα P.ePlusSection.1 heP).smul_totalSpace heM)).sub_sectionAlong
    ((hα P.eMinusSection.1 heM).smul_totalSpace heP)

/-- Smooth homomorphism-bundle section `π♯` of `Hom(T^* M, T M)` induced by `P`. -/
def canonicalSharpSection (P : AlmostGeneralizedContactStructure I M) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] E,
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x⟯ :=
  ⟨canonicalSharp P, contMDiff_canonicalSharp P⟩

@[simp, grind =]
theorem canonicalSharpSection_apply (P : AlmostGeneralizedContactStructure I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    canonicalSharpSection P x α = canonicalSharp P x α := by rfl

/-- Pointwise continuous bilinear canonical bivector `π_x(α, β) = β(π♯_x α)` on `T^*_x M`. -/
def canonicalBivector (P : AlmostGeneralizedContactStructure I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  LinearMap.toContinuousBilinearMap
    { toFun := fun α ↦
        { toFun := fun β ↦ β (canonicalSharp P x α)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun α₁ α₂ ↦ LinearMap.ext fun β ↦ by
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c α ↦ LinearMap.ext fun β ↦ by
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply] }

/-- Pointwise evaluation formula `canonicalBivector P x α β = β (canonicalSharp P x α)`. -/
@[simp, grind =]
theorem canonicalBivector_apply (P : AlmostGeneralizedContactStructure I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    canonicalBivector P x α β = β (canonicalSharp P x α) := by rfl

/-- Evaluating `canonicalBivector P x` on `(df_x, dg_x)` yields `canonicalPoissonBracket P f g x`.
-/
@[grind =]
theorem canonicalBivector_mvfderiv (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    canonicalBivector P x (mvfderiv I f x) (mvfderiv I g x) =
      canonicalPoissonBracket P f g x := by
  rw [canonicalBivector_apply, canonicalPoissonBracket_eq_mvfderiv_canonicalSharp]

/-- Skew-symmetry `π_x(α, β) = -π_x(β, α)` of `canonicalBivector`. -/
theorem canonicalBivector_skew (P : AlmostGeneralizedContactStructure I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    canonicalBivector P x α β = -canonicalBivector P x β α := by
  simpa [canonicalBivector_apply] using canonicalSharp_skew P x α β

/-- Diagonal vanishing `π_x(α, α) = 0` of `canonicalBivector`. -/
theorem canonicalBivector_self (P : AlmostGeneralizedContactStructure I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    canonicalBivector P x α α = 0 := by
  have h := canonicalBivector_skew P x α α
  linarith

end CanonicalBivector

/-! ### Eigenbundle Intersection and Normality Implies Poisson (`[T1]`) -/

section NormalityPoisson

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lPlus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] P.ePlus)) ⊔ P.eigOneZero := by rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : LinearGeneralizedAlmostContact V) :
    P.lMinus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] P.eMinus)) ⊔ P.eigOneZero := by rfl

/-- Pointwise intersection identity: any element lying in both `L⁺` and `L⁻` belongs to
`E^{(1,0)}`. -/
theorem LinearGeneralizedAlmostContact.mem_eigOneZero_of_mem_lPlus_of_mem_lMinus
    {V : Type*} [AddCommGroup V] [Module ℝ V] (P : LinearGeneralizedAlmostContact V)
    {z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)} (hzp : z ∈ P.lPlus) (hzm : z ∈ P.lMinus) :
    z ∈ P.eigOneZero := by
  rw [lPlus_def', Submodule.mem_sup] at hzp
  rw [lMinus_def', Submodule.mem_sup] at hzm
  rcases hzp with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rcases hzm with ⟨w₁, hw₁, w₂, hw₂, hzw⟩
  rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw₁ with ⟨d, rfl⟩
  have hz₂m : complexPairing ((1 : ℂ) ⊗ₜ[ℝ] P.eMinus) z₂ = 0 :=
    ((P.mem_eigOneZero_iff z₂).mp hz₂).2.2
  have hw₂m : complexPairing ((1 : ℂ) ⊗ₜ[ℝ] P.eMinus) w₂ = 0 :=
    ((P.mem_eigOneZero_iff w₂).mp hw₂).2.2
  have hp := congrArg (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] P.eMinus)) hzw
  simp only [map_add, map_smul, smul_eq_mul, complexPairing_tmul,
    P.pairing_eMinus_ePlus, P.pairing_eMinus_self, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, hz₂m, hw₂m, add_zero] at hp
  rw [← hp, zero_smul, zero_add]
  exact hz₂

/-- Submodule intersection identity `L⁺ ⊓ L⁻ = E^{(1,0)}`. -/
@[simp]
theorem LinearGeneralizedAlmostContact.lPlus_inf_lMinus
    {V : Type*} [AddCommGroup V] [Module ℝ V] (P : LinearGeneralizedAlmostContact V) :
    P.lPlus ⊓ P.lMinus = P.eigOneZero := by
  refine le_antisymm (fun z ⟨hzp, hzm⟩ ↦
    P.mem_eigOneZero_of_mem_lPlus_of_mem_lMinus hzp hzm) ?_
  rw [lPlus_def', lMinus_def']
  exact le_inf le_sup_right le_sup_right

section CourantProof

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma evalAt_def' (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x = (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) +
      Complex.I ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := by rfl

private lemma complexCourantBracket_fst (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).1 = courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2 := by
  rfl

private lemma complexCourantBracket_snd (s₁ s₂ : ComplexGeneralizedSection I M) :
    (complexCourantBracket s₁ s₂).2 = courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1 := by
  rfl

private lemma isLPlusClosed_iff' (P : AlmostGeneralizedContactStructure I M) :
    P.IsLPlusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (P.atPoint x).lPlus) → (∀ x, s₂.evalAt x ∈ (P.atPoint x).lPlus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (P.atPoint x).lPlus := by rfl

private lemma isLMinusClosed_iff' (P : AlmostGeneralizedContactStructure I M) :
    P.IsLMinusClosed ↔ ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
      (∀ x, s₁.evalAt x ∈ (P.atPoint x).lMinus) → (∀ x, s₂.evalAt x ∈ (P.atPoint x).lMinus) →
      ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (P.atPoint x).lMinus := by rfl

private lemma vectorFieldDerivation_bracket
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation ((LieAlgebroid.tangent I M).bracket X Y) f =
      vectorFieldDerivation X (vectorFieldDerivation Y f) -
        vectorFieldDerivation Y (vectorFieldDerivation X f) := by
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le h2
  ext x
  rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.tangent_bracket_apply]
  have hX : MDiffAt (T% fun y ↦ X y) x := (X.contMDiff x).mdifferentiableAt (by simp)
  have hY : MDiffAt (T% fun y ↦ Y y) x := (Y.contMDiff x).mdifferentiableAt (by simp)
  have hd (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun y ↦ mvfderiv I f y (Z y)) = vectorFieldDerivation Z f :=
    funext fun y ↦ (ContMDiffSection.vectorFieldDerivation_apply_apply Z f y).symm
  rw [mvfderiv_mlieBracket f.contMDiff.contMDiffAt h2 hX hY, hd Y, hd X]

private lemma courantBracket_smul_right (e₁ e₂ : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    courantBracket e₁ (f • e₂) =
      f • courantBracket e₁ e₂ + (vectorFieldDerivation e₁.1 f) • e₂ -
        (2⁻¹ : ℝ) • (courantPairing e₁ e₂) • courantDiffLift f := by
  have hp : courantPairing e₁ (f • e₂) = f * courantPairing e₁ e₂ := by
    rw [(courantPairing e₁).map_smul, smul_eq_mul]
  have hcomm : (2⁻¹ : ℝ) • f • courantDiffLift (courantPairing e₁ e₂) =
      f • (2⁻¹ : ℝ) • courantDiffLift (courantPairing e₁ e₂) := smul_comm _ _ _
  rw [courantBracket_def, courantBracket_def, dorfmanBracket_smul_right, courantAnchor_apply,
    hp, courantDiffLift_mul, smul_add, smul_sub, hcomm]
  abel

private lemma courantBracket_smul_left (f : C^∞⟮I, M; ℝ⟯)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    courantBracket (f • e₁) e₂ =
      f • courantBracket e₁ e₂ - (vectorFieldDerivation e₂.1 f) • e₁ +
        (2⁻¹ : ℝ) • (courantPairing e₁ e₂) • courantDiffLift f := by
  rw [courantBracket_swap, courantBracket_smul_right, courantPairing_symm e₂ e₁,
    courantBracket_swap e₂ e₁]
  module

private lemma courantBracket_self_eq_zero (e : GeneralizedTangentSection I M) :
    courantBracket e e = 0 := by
  have h := courantBracket_swap e e
  have h2 : (2 : ℝ) • courantBracket e e = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma courantBracket_courantDiffLift_left (f : C^∞⟮I, M; ℝ⟯)
    (e : GeneralizedTangentSection I M) :
    courantBracket (courantDiffLift f) e =
      -(2⁻¹ : ℝ) • courantDiffLift (vectorFieldDerivation e.1 f) := by
  rw [courantBracket_def, dorfmanBracket_courantDiffLift_left, zero_sub,
    courantPairing_courantDiffLift_left, courantAnchor_apply]
  exact (neg_smul (2⁻¹ : ℝ) _).symm

private lemma half_smul_add_half {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • v = v := by
  rw [← add_smul]
  norm_num

private lemma courantBracket_courantDiffLift_right (e : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    courantBracket e (courantDiffLift f) =
      (2⁻¹ : ℝ) • courantDiffLift (vectorFieldDerivation e.1 f) := by
  rw [courantBracket_def, dorfmanBracket_courantDiffLift_right,
    courantPairing_courantDiffLift_right, courantAnchor_apply]
  nth_rw 1 [← half_smul_add_half (courantDiffLift (vectorFieldDerivation e.1 f))]
  abel

private lemma dorfmanBracket_of_courantPairing_eq_zero
    {e₁ e₂ : GeneralizedTangentSection I M} (hp : courantPairing e₁ e₂ = 0) :
    dorfmanBracket e₁ e₂ = courantBracket e₁ e₂ := by
  rw [courantBracket_def, hp, map_zero, smul_zero, sub_zero]

omit [FiniteDimensional ℝ E] in
private lemma courantPairing_smul_left_real (c : ℝ) (e₁ e₂ : GeneralizedTangentSection I M) :
    courantPairing (c • e₁) e₂ = c • courantPairing e₁ e₂ := by
  ext x
  rw [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, courantPairing_def, courantPairing_def]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    FunLike.coe_smul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private lemma courantPairing_neg_left (e₁ e₂ : GeneralizedTangentSection I M) :
    courantPairing (-e₁) e₂ = -courantPairing e₁ e₂ := by
  rw [courantPairing_symm (-e₁), map_neg, courantPairing_symm e₂ e₁]

private lemma courantPairing_courantBracket_self_right
    (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    courantPairing (courantBracket e₁ e₂) e₃ =
      vectorFieldDerivation e₁.1 (courantPairing e₂ e₃) -
        courantPairing e₂ (dorfmanBracket e₁ e₃) -
        (2⁻¹ : ℝ) • vectorFieldDerivation e₃.1 (courantPairing e₁ e₂) := by
  rw [courantBracket_def, map_sub, LinearMap.sub_apply, courantPairing_smul_left_real,
    courantPairing_courantDiffLift_left, courantAnchor_apply]
  have hinv := vectorFieldDerivation_courantPairing (0 : SmoothForm I M ℝ 3) e₁ e₂ e₃
  rw [← dorfmanBracket_def, courantAnchor_apply] at hinv
  rw [hinv]
  abel

private lemma dorfmanBracket_add_swap_zero_of_pairing
    {e₁ e₂ : GeneralizedTangentSection I M} (hp : courantPairing e₁ e₂ = 0) :
    dorfmanBracket e₁ e₂ = -dorfmanBracket e₂ e₁ := by
  have h := dorfmanBracket_add_swap e₁ e₂
  rw [hp, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private def aSection (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    GeneralizedTangentSection I M :=
  courantDiffLift f -
    (vectorFieldDerivation P.eMinusSection.1 f) • P.ePlusSection -
    (vectorFieldDerivation P.ePlusSection.1 f) • P.eMinusSection

private lemma aSection_def (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    aSection P f = courantDiffLift f -
      (vectorFieldDerivation P.eMinusSection.1 f) • P.ePlusSection -
      (vectorFieldDerivation P.ePlusSection.1 f) • P.eMinusSection := rfl

private def pForm (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦
      (P.atPoint x ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap)).2.toContinuousLinearMap,
      fun x ↦ by
        have hp := (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
          (E₂ := CotangentFiber I M)).mp (contMDiff_pEndomorphismApply P f x)
        refine hp.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        simp⟩

private def pSection (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    GeneralizedTangentSection I M :=
  (canonicalField0 P f, pForm P f)

private lemma vectorFieldDerivation_pSection (P : AlmostGeneralizedContactStructure I M)
    (a b : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (pSection P a).1 b = canonicalB0 P a b := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, pSection, canonicalField0_apply,
    canonicalB0_apply]

private def zSection (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    ComplexGeneralizedSection I M :=
  (aSection P f, -pSection P f)

private lemma aSection_evalAt (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    ((aSection P f).1 x, (SmoothForm.degreeOneEquiv (aSection P f).2 x).toLinearMap) =
      (P.atPoint x).projKerPair ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap) := by
  have hep : generalizedPairing (P.atPoint x).ePlus
      ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap) =
      vectorFieldDerivation P.ePlusSection.1 f x := by
    rw [P.ePlus_eq x, generalizedPairing_apply, map_zero, zero_add]
    exact (ContMDiffSection.vectorFieldDerivation_apply_apply P.ePlusSection.1 f x).symm
  have hem : generalizedPairing (P.atPoint x).eMinus
      ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap) =
      vectorFieldDerivation P.eMinusSection.1 f x := by
    rw [P.eMinus_eq x, generalizedPairing_apply, map_zero, zero_add]
    exact (ContMDiffSection.vectorFieldDerivation_apply_apply P.eMinusSection.1 f x).symm
  rw [LinearGeneralizedAlmostContact.projKerPair_apply, hep, hem, P.ePlus_eq x, P.eMinus_eq x]
  refine Prod.ext ?_ (LinearMap.ext fun v ↦ ?_)
  · simp [aSection, ContMDiffSection.vectorFieldDerivation_apply_apply]
  · simp [aSection, ContMDiffSection.vectorFieldDerivation_apply_apply]

private lemma pSection_evalAt (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    ((pSection P f).1 x, (SmoothForm.degreeOneEquiv (pSection P f).2 x).toLinearMap) =
      P.atPoint x ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap) := by
  refine Prod.ext (by simp [pSection]) (LinearMap.ext fun v ↦ ?_)
  simp only [pSection, pForm, LinearEquiv.apply_symm_apply]
  rfl

private lemma zSection_evalAt_mem_eigOneZero (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (zSection P f).evalAt x ∈ (P.atPoint x).eigOneZero := by
  rw [(P.atPoint x).mem_eigOneZero_iff_exists]
  refine ⟨_, (P.atPoint x).projKerPair_mem_kerPair
    ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap), ?_⟩
  have hneg : ((-pSection P f).1 x,
      (SmoothForm.degreeOneEquiv (-pSection P f).2 x).toLinearMap) =
      -(P.atPoint x ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap)) := by
    rw [← pSection_evalAt P f x]
    refine Prod.ext rfl (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_coe_apply]
  rw [evalAt_def', zSection, aSection_evalAt, hneg,
    TensorProduct.tmul_neg, ← sub_eq_add_neg,
    (P.atPoint x).apply_projKerPair ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap)]

private lemma zSection_evalAt_mem_lPlus (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (zSection P f).evalAt x ∈ (P.atPoint x).lPlus := by
  rw [lPlus_def']
  exact Submodule.mem_sup_right (zSection_evalAt_mem_eigOneZero P f x)

private lemma zSection_evalAt_mem_lMinus (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (zSection P f).evalAt x ∈ (P.atPoint x).lMinus := by
  rw [lMinus_def']
  exact Submodule.mem_sup_right (zSection_evalAt_mem_eigOneZero P f x)

omit [FiniteDimensional ℝ E] in
private lemma courantPairing_eq_evalAt (e₁ e₂ : GeneralizedTangentSection I M) (x : M) :
    courantPairing e₁ e₂ x =
      generalizedPairing (e₁.1 x, (SmoothForm.degreeOneEquiv e₁.2 x).toLinearMap)
        (e₂.1 x, (SmoothForm.degreeOneEquiv e₂.2 x).toLinearMap) := by
  rw [courantPairing_apply, generalizedPairing_apply, SmoothForm.degreeOneEquiv_coe_apply,
    SmoothForm.degreeOneEquiv_coe_apply, add_comm]

omit [FiniteDimensional ℝ E] in
private lemma evalAt_section_zero (s : GeneralizedTangentSection I M) (x : M) :
    ComplexGeneralizedSection.evalAt (s, (0 : GeneralizedTangentSection I M)) x =
      (1 : ℂ) ⊗ₜ[ℝ] (s.1 x, (SmoothForm.degreeOneEquiv s.2 x).toLinearMap) := by
  have h0 : ((0 : GeneralizedTangentSection I M).1 x,
      (SmoothForm.degreeOneEquiv (0 : GeneralizedTangentSection I M).2 x).toLinearMap) = 0 :=
    Prod.ext rfl (LinearMap.ext fun _ ↦ by simp)
  rw [evalAt_def', h0, TensorProduct.tmul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
private lemma complexPairing_evalAt (r₁ i₁ r₂ i₂ : GeneralizedTangentSection I M) (x : M) :
    complexPairing (ComplexGeneralizedSection.evalAt (r₁, i₁) x)
        (ComplexGeneralizedSection.evalAt (r₂, i₂) x) =
      ((courantPairing r₁ r₂ x - courantPairing i₁ i₂ x : ℝ) : ℂ) +
        Complex.I * ((courantPairing r₁ i₂ x + courantPairing i₁ r₂ x : ℝ) : ℂ) := by
  rw [evalAt_def', evalAt_def', complexPairing_def]
  simp only [map_add, realPart_tmul, imaginaryPart_tmul, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero, zero_add,
    ← courantPairing_eq_evalAt, Complex.ofReal_sub, Complex.ofReal_add]

private lemma courantPairing_ePlus_ePlus (P : AlmostGeneralizedContactStructure I M) :
    courantPairing P.ePlusSection P.ePlusSection = 0 := by
  ext x; rw [courantPairing_eq_evalAt, ← P.ePlus_eq x, (P.atPoint x).pairing_ePlus_self]; rfl

private lemma courantPairing_eMinus_eMinus (P : AlmostGeneralizedContactStructure I M) :
    courantPairing P.eMinusSection P.eMinusSection = 0 := by
  ext x; rw [courantPairing_eq_evalAt, ← P.eMinus_eq x, (P.atPoint x).pairing_eMinus_self]; rfl

private lemma courantPairing_ePlus_eMinus (P : AlmostGeneralizedContactStructure I M) :
    courantPairing P.ePlusSection P.eMinusSection = 1 := by
  ext x
  rw [courantPairing_eq_evalAt, ← P.ePlus_eq x, ← P.eMinus_eq x,
    (P.atPoint x).pairing_ePlus_eMinus]
  rfl

private lemma courantPairing_eMinus_ePlus (P : AlmostGeneralizedContactStructure I M) :
    courantPairing P.eMinusSection P.ePlusSection = 1 := by
  rw [courantPairing_symm, courantPairing_ePlus_eMinus]

private lemma courantPairing_ePlus_aSection (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) : courantPairing P.ePlusSection (aSection P f) = 0 := by
  ext x; rw [courantPairing_eq_evalAt, ← P.ePlus_eq x, aSection_evalAt]
  exact (((P.atPoint x).mem_kerPair_iff _).mp ((P.atPoint x).projKerPair_mem_kerPair _)).1

private lemma courantPairing_eMinus_aSection (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) : courantPairing P.eMinusSection (aSection P f) = 0 := by
  ext x; rw [courantPairing_eq_evalAt, ← P.eMinus_eq x, aSection_evalAt]
  exact (((P.atPoint x).mem_kerPair_iff _).mp ((P.atPoint x).projKerPair_mem_kerPair _)).2

private lemma courantPairing_ePlus_pSection (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) : courantPairing P.ePlusSection (pSection P f) = 0 := by
  ext x; rw [courantPairing_eq_evalAt, ← P.ePlus_eq x, pSection_evalAt]
  exact (P.atPoint x).pairing_ePlus_apply _

private lemma courantPairing_eMinus_pSection (P : AlmostGeneralizedContactStructure I M)
    (f : C^∞⟮I, M; ℝ⟯) : courantPairing P.eMinusSection (pSection P f) = 0 := by
  ext x; rw [courantPairing_eq_evalAt, ← P.eMinus_eq x, pSection_evalAt]
  exact (P.atPoint x).pairing_eMinus_apply _

private lemma courantPairing_pSection_aSection (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) :
    courantPairing (pSection P f) (aSection P g) = canonicalB0 P f g := by
  ext x
  have hgp : generalizedPairing
      (P.atPoint x ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap))
      ((0 : TangentSpace I x), (mvfderiv I g x).toLinearMap) = canonicalB0 P f g x := by
    rw [generalizedPairing_apply, map_zero, zero_add, canonicalB0_apply]; rfl
  have hp1 : generalizedPairing
      (P.atPoint x ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap))
      (P.atPoint x).ePlus = 0 := by
    rw [generalizedPairing_symm]; exact (P.atPoint x).pairing_ePlus_apply _
  have hp2 : generalizedPairing
      (P.atPoint x ((0 : TangentSpace I x), (mvfderiv I f x).toLinearMap))
      (P.atPoint x).eMinus = 0 := by
    rw [generalizedPairing_symm]; exact (P.atPoint x).pairing_eMinus_apply _
  rw [courantPairing_eq_evalAt, pSection_evalAt, aSection_evalAt,
    LinearGeneralizedAlmostContact.projKerPair_apply, map_sub, map_sub, map_smul, map_smul,
    hp1, hp2, smul_zero, smul_zero, sub_zero, sub_zero, hgp]

private lemma courantPairing_aSection_pSection (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) :
    courantPairing (aSection P f) (pSection P g) = -canonicalB0 P f g := by
  rw [courantPairing_symm, courantPairing_pSection_aSection,
    (isAlternatingBiderivation_canonicalB0 P).skew g f]

private lemma courantPairing_aSection_aSection (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) :
    courantPairing (aSection P f) (aSection P g) =
      -(vectorFieldDerivation P.eMinusSection.1 f *
          vectorFieldDerivation P.ePlusSection.1 g) -
        vectorFieldDerivation P.ePlusSection.1 f *
          vectorFieldDerivation P.eMinusSection.1 g := by
  rw [aSection_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, courantPairing_courantDiffLift_left,
    courantPairing_ePlus_aSection, courantPairing_eMinus_aSection, smul_zero, smul_zero,
    sub_zero, sub_zero, courantAnchor_apply]
  ext x
  simp only [aSection, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Prod.fst_sub, Prod.smul_fst,
    courantDiffLift_fst, zero_sub, map_sub, map_neg, FunLike.coe_sub, FunLike.coe_neg,
    ContMDiffSection.smul_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContinuousLinearMap.map_smul, smul_eq_mul]
  ring

private lemma courantPairing_pSection_pSection (P : AlmostGeneralizedContactStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) :
    courantPairing (pSection P f) (pSection P g) =
      courantPairing (aSection P f) (aSection P g) := by
  rw [courantPairing_aSection_aSection]
  ext x
  let u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x) := (0, (mvfderiv I f x).toLinearMap)
  let v : TangentSpace I x × Module.Dual ℝ (TangentSpace I x) := (0, (mvfderiv I g x).toLinearMap)
  have hsk := (P.atPoint x).skew_pairing u (P.atPoint x v)
  have hsq : (P.atPoint x) ((P.atPoint x) v) =
      -v + generalizedPairing (P.atPoint x).eMinus v • (P.atPoint x).ePlus +
        generalizedPairing (P.atPoint x).ePlus v • (P.atPoint x).eMinus :=
    (P.atPoint x).sq_eq v
  change generalizedPairing (P.atPoint x u) (P.atPoint x v) +
      generalizedPairing u ((P.atPoint x) ((P.atPoint x) v)) = 0 at hsk
  rw [hsq, map_add, map_add, map_neg, map_smul, map_smul] at hsk
  have huv : generalizedPairing u v = 0 := by
    simp only [u, v, generalizedPairing_apply, map_zero, add_zero]
  have huP : generalizedPairing u (P.atPoint x).ePlus =
      vectorFieldDerivation P.ePlusSection.1 f x := by
    rw [P.ePlus_eq x, generalizedPairing_apply, map_zero, add_zero,
      ContMDiffSection.vectorFieldDerivation_apply_apply]; rfl
  have huM : generalizedPairing u (P.atPoint x).eMinus =
      vectorFieldDerivation P.eMinusSection.1 f x := by
    rw [P.eMinus_eq x, generalizedPairing_apply, map_zero, add_zero,
      ContMDiffSection.vectorFieldDerivation_apply_apply]; rfl
  have hvP : generalizedPairing (P.atPoint x).ePlus v =
      vectorFieldDerivation P.ePlusSection.1 g x := by
    rw [P.ePlus_eq x, generalizedPairing_apply, map_zero, zero_add,
      ContMDiffSection.vectorFieldDerivation_apply_apply]; rfl
  have hvM : generalizedPairing (P.atPoint x).eMinus v =
      vectorFieldDerivation P.eMinusSection.1 g x := by
    rw [P.eMinus_eq x, generalizedPairing_apply, map_zero, zero_add,
      ContMDiffSection.vectorFieldDerivation_apply_apply]; rfl
  rw [huv, neg_zero, huP, huM, hvP, hvM, zero_add, smul_eq_mul, smul_eq_mul] at hsk
  rw [courantPairing_eq_evalAt, pSection_evalAt, pSection_evalAt]
  change generalizedPairing (P.atPoint x u) (P.atPoint x v) = _
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.neg_apply, Pi.mul_apply]
  linarith

private lemma aSection_fst_derivation (P : AlmostGeneralizedContactStructure I M)
    (f h : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (aSection P f).1 h =
      courantPairing (aSection P f) (aSection P h) := by
  rw [courantPairing_aSection_aSection]
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
  simp only [aSection, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Prod.fst_sub, Prod.smul_fst,
    courantDiffLift_fst, ContMDiffSection.coe_zero, ContMDiffSection.coe_sub,
    Pi.zero_apply, Pi.sub_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, map_zero, map_sub,
    ContinuousLinearMap.map_smul, smul_eq_mul]
  ring

/-- When `P` is normal, the vector fields `e₊` and `e₋` commute as derivations of `C^∞⟮I, M; ℝ⟯`.
-/
theorem commute_vectorFieldDerivation_ePlus_eMinus
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) :
    Commute (vectorFieldDerivation P.eMinusSection.1 : Module.End ℝ C^∞⟮I, M; ℝ⟯)
      (vectorFieldDerivation P.ePlusSection.1) := by
  have h0 : (courantBracket P.ePlusSection P.eMinusSection).1 = 0 := by
    rw [(P.isNormal_iff.mp hP).2.2]; rfl
  rw [courantBracket_fst] at h0
  refine LinearMap.ext fun f ↦ ?_
  have hb := vectorFieldDerivation_bracket P.ePlusSection.1 P.eMinusSection.1 f
  rw [h0, map_zero, FunLike.coe_zero, Pi.zero_apply] at hb
  exact (sub_eq_zero.mp hb.symm).symm

private lemma vectorFieldDerivation_ePlus_eMinus_apply
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation P.ePlusSection.1 (vectorFieldDerivation P.eMinusSection.1 f) =
      vectorFieldDerivation P.eMinusSection.1 (vectorFieldDerivation P.ePlusSection.1 f) :=
  (LinearMap.congr_fun (commute_vectorFieldDerivation_ePlus_eMinus hP) f).symm

private lemma courantBracket_ePlus_aSection {P : AlmostGeneralizedContactStructure I M}
    (hP : P.IsNormal) (f : C^∞⟮I, M; ℝ⟯) :
    courantBracket P.ePlusSection (aSection P f) =
      aSection P (vectorFieldDerivation P.ePlusSection.1 f) := by
  have h1 := courantBracket_courantDiffLift_right P.ePlusSection f
  have h2 := courantBracket_smul_right P.ePlusSection P.ePlusSection
    (vectorFieldDerivation P.eMinusSection.1 f)
  have h3 := courantBracket_smul_right P.ePlusSection P.eMinusSection
    (vectorFieldDerivation P.ePlusSection.1 f)
  rw [courantBracket_self_eq_zero, courantPairing_ePlus_ePlus, smul_zero, zero_add,
    zero_smul, smul_zero, sub_zero] at h2
  rw [(P.isNormal_iff.mp hP).2.2, courantPairing_ePlus_eMinus, smul_zero, zero_add, one_smul] at h3
  rw [aSection, map_sub, map_sub, h1, h2, h3, vectorFieldDerivation_ePlus_eMinus_apply hP f,
    aSection]
  nth_rw 3 [← half_smul_add_half (courantDiffLift (vectorFieldDerivation P.ePlusSection.1 f))]
  abel

private lemma courantBracket_eMinus_aSection {P : AlmostGeneralizedContactStructure I M}
    (hP : P.IsNormal) (f : C^∞⟮I, M; ℝ⟯) :
    courantBracket P.eMinusSection (aSection P f) =
      aSection P (vectorFieldDerivation P.eMinusSection.1 f) := by
  have hm : courantBracket P.eMinusSection P.ePlusSection = 0 := by
    rw [courantBracket_swap, (P.isNormal_iff.mp hP).2.2, neg_zero]
  have h1 := courantBracket_courantDiffLift_right P.eMinusSection f
  have h2 := courantBracket_smul_right P.eMinusSection P.ePlusSection
    (vectorFieldDerivation P.eMinusSection.1 f)
  have h3 := courantBracket_smul_right P.eMinusSection P.eMinusSection
    (vectorFieldDerivation P.ePlusSection.1 f)
  rw [hm, courantPairing_eMinus_ePlus, smul_zero, zero_add, one_smul] at h2
  rw [courantBracket_self_eq_zero, courantPairing_eMinus_eMinus, smul_zero, zero_add,
    zero_smul, smul_zero, sub_zero] at h3
  rw [aSection, map_sub, map_sub, h1, h2, h3, aSection,
    vectorFieldDerivation_ePlus_eMinus_apply hP f]
  nth_rw 3 [← half_smul_add_half (courantDiffLift (vectorFieldDerivation P.eMinusSection.1 f))]
  abel

private lemma complexPairing_courantBracket_ePlus_zSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    complexPairing
        ((complexCourantBracket (P.ePlusSection, 0) (zSection P f)).evalAt x)
        ((zSection P g).evalAt x) = 0 := by
  have he : ∀ y, ComplexGeneralizedSection.evalAt
      (P.ePlusSection, (0 : GeneralizedTangentSection I M)) y ∈ (P.atPoint y).lPlus := fun y ↦ by
    rw [evalAt_section_zero, ← P.ePlus_eq y, lPlus_def']
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  exact (P.atPoint x).complexPairing_lPlus
    ((isLPlusClosed_iff' P).mp (P.isNormal_iff.mp hP).1 he (zSection_evalAt_mem_lPlus P f) x)
    (zSection_evalAt_mem_lPlus P g x)

private lemma complexPairing_courantBracket_eMinus_zSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    complexPairing
        ((complexCourantBracket (P.eMinusSection, 0) (zSection P f)).evalAt x)
        ((zSection P g).evalAt x) = 0 := by
  have he : ∀ y, ComplexGeneralizedSection.evalAt
      (P.eMinusSection, (0 : GeneralizedTangentSection I M)) y ∈ (P.atPoint y).lMinus :=
    fun y ↦ by
      rw [evalAt_section_zero, ← P.eMinus_eq y, lMinus_def']
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  exact (P.atPoint x).complexPairing_lMinus
    ((isLMinusClosed_iff' P).mp (P.isNormal_iff.mp hP).2.1 he
      (zSection_evalAt_mem_lMinus P f) x)
    (zSection_evalAt_mem_lMinus P g x)

private lemma complexCourantBracket_section_zero_zSection
    (P : AlmostGeneralizedContactStructure I M) (E : GeneralizedTangentSection I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    complexCourantBracket (E, (0 : GeneralizedTangentSection I M)) (zSection P f) =
      (courantBracket E (aSection P f), -courantBracket E (pSection P f)) := by
  refine Prod.ext ?_ ?_
  · rw [complexCourantBracket_fst]
    dsimp only
    rw [zSection, map_zero, LinearMap.zero_apply, sub_zero]
  · rw [complexCourantBracket_snd]
    dsimp only
    rw [zSection, map_zero, LinearMap.zero_apply, add_zero, map_neg]

private lemma courantPairing_courantBracket_section_pSection
    {P : AlmostGeneralizedContactStructure I M} (E : GeneralizedTangentSection I M)
    (f g : C^∞⟮I, M; ℝ⟯)
    (hbr : courantBracket E (aSection P f) = aSection P (vectorFieldDerivation E.1 f))
    (hcp0 : ∀ x, complexPairing ((complexCourantBracket (E, 0) (zSection P f)).evalAt x)
      ((zSection P g).evalAt x) = 0) :
    courantPairing (courantBracket E (pSection P f)) (pSection P g) =
      courantPairing (aSection P (vectorFieldDerivation E.1 f)) (aSection P g) := by
  ext x
  have hcp := congrArg Complex.re (hcp0 x)
  rw [complexCourantBracket_section_zero_zSection, zSection, complexPairing_evalAt] at hcp
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re] at hcp
  have hneg : courantPairing (-courantBracket E (pSection P f)) (-pSection P g) x =
      courantPairing (courantBracket E (pSection P f)) (pSection P g) x := by
    rw [courantPairing_neg_left, map_neg, neg_neg]
  rw [hneg, sub_eq_zero] at hcp
  rw [← hcp, hbr]

private lemma courantPairing_courantBracket_ePlus_pSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g : C^∞⟮I, M; ℝ⟯) :
    courantPairing (courantBracket P.ePlusSection (pSection P f)) (pSection P g) =
      courantPairing (aSection P (vectorFieldDerivation P.ePlusSection.1 f)) (aSection P g) :=
  courantPairing_courantBracket_section_pSection P.ePlusSection f g
    (courantBracket_ePlus_aSection hP f) (complexPairing_courantBracket_ePlus_zSection hP f g)

private lemma courantPairing_courantBracket_eMinus_pSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g : C^∞⟮I, M; ℝ⟯) :
    courantPairing (courantBracket P.eMinusSection (pSection P f)) (pSection P g) =
      courantPairing (aSection P (vectorFieldDerivation P.eMinusSection.1 f)) (aSection P g) :=
  courantPairing_courantBracket_section_pSection P.eMinusSection f g
    (courantBracket_eMinus_aSection hP f) (complexPairing_courantBracket_eMinus_zSection hP f g)

private lemma vectorFieldDerivation_canonicalB0_of_section
    {P : AlmostGeneralizedContactStructure I M} (E : GeneralizedTangentSection I M)
    (f g : C^∞⟮I, M; ℝ⟯) (hEp : courantPairing E (pSection P f) = 0)
    (hEa : courantPairing E (aSection P g) = 0)
    (hbrf : courantBracket E (aSection P f) = aSection P (vectorFieldDerivation E.1 f))
    (hbrg : courantBracket E (aSection P g) = aSection P (vectorFieldDerivation E.1 g))
    (hcp0 : ∀ x, complexPairing ((complexCourantBracket (E, 0) (zSection P f)).evalAt x)
      ((zSection P g).evalAt x) = 0) :
    vectorFieldDerivation E.1 (canonicalB0 P f g) =
      canonicalB0 P (vectorFieldDerivation E.1 f) g +
        canonicalB0 P f (vectorFieldDerivation E.1 g) := by
  have him : ∀ x,
      courantPairing (courantBracket E (aSection P f)) (pSection P g) x +
        courantPairing (courantBracket E (pSection P f)) (aSection P g) x = 0 := by
    intro x
    have hcp := congrArg Complex.im (hcp0 x)
    rw [complexCourantBracket_section_zero_zSection, zSection, complexPairing_evalAt] at hcp
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_re, one_mul, zero_add, Complex.zero_im] at hcp
    have hp1 : courantPairing (courantBracket E (aSection P f)) (-pSection P g) x =
        -courantPairing (courantBracket E (aSection P f)) (pSection P g) x := by simp
    have hp2 : courantPairing (-courantBracket E (pSection P f)) (aSection P g) x =
        -courantPairing (courantBracket E (pSection P f)) (aSection P g) x := by
      rw [courantPairing_neg_left, ContMDiffMap.coe_neg, Pi.neg_apply]
    rw [hp1, hp2] at hcp
    linarith
  have h1 : courantPairing (courantBracket E (aSection P f)) (pSection P g) =
      -canonicalB0 P (vectorFieldDerivation E.1 f) g := by
    rw [hbrf, courantPairing_aSection_pSection]
  have h2 : courantPairing (courantBracket E (pSection P f)) (aSection P g) =
      vectorFieldDerivation E.1 (canonicalB0 P f g) -
        canonicalB0 P f (vectorFieldDerivation E.1 g) := by
    have hinv := vectorFieldDerivation_courantPairing (0 : SmoothForm I M ℝ 3)
      E (pSection P f) (aSection P g)
    rw [← dorfmanBracket_def, courantAnchor_apply, courantPairing_pSection_aSection,
      dorfmanBracket_of_courantPairing_eq_zero hEp,
      dorfmanBracket_of_courantPairing_eq_zero hEa,
      hbrg, courantPairing_pSection_aSection] at hinv
    exact eq_sub_of_add_eq hinv.symm
  ext x
  have hx := him x
  rw [congrArg (· x) h1, congrArg (· x) h2] at hx
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, Pi.neg_apply,
    Pi.sub_apply, Pi.add_apply] at hx ⊢
  linarith

/-- When `P` is normal, differentiation along `e₊` is a Poisson derivation of `canonicalB0 P`:
`e₊(B₀(f, g)) = B₀(e₊ f, g) + B₀(f, e₊ g)`. -/
theorem vectorFieldDerivation_canonicalB0_ePlus
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation P.ePlusSection.1 (canonicalB0 P f g) =
      canonicalB0 P (vectorFieldDerivation P.ePlusSection.1 f) g +
        canonicalB0 P f (vectorFieldDerivation P.ePlusSection.1 g) :=
  vectorFieldDerivation_canonicalB0_of_section P.ePlusSection f g
    (courantPairing_ePlus_pSection P f) (courantPairing_ePlus_aSection P g)
    (courantBracket_ePlus_aSection hP f) (courantBracket_ePlus_aSection hP g)
    (complexPairing_courantBracket_ePlus_zSection hP f g)

/-- When `P` is normal, differentiation along `e₋` is a Poisson derivation of `canonicalB0 P`:
`e₋(B₀(f, g)) = B₀(e₋ f, g) + B₀(f, e₋ g)`. -/
theorem vectorFieldDerivation_canonicalB0_eMinus
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation P.eMinusSection.1 (canonicalB0 P f g) =
      canonicalB0 P (vectorFieldDerivation P.eMinusSection.1 f) g +
        canonicalB0 P f (vectorFieldDerivation P.eMinusSection.1 g) :=
  vectorFieldDerivation_canonicalB0_of_section P.eMinusSection f g
    (courantPairing_eMinus_pSection P f) (courantPairing_eMinus_aSection P g)
    (courantBracket_eMinus_aSection hP f) (courantBracket_eMinus_aSection hP g)
    (complexPairing_courantBracket_eMinus_zSection hP f g)

private lemma courantPairing_courantBracket_aSection_aSection_aSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g h : C^∞⟮I, M; ℝ⟯) :
    courantPairing (courantBracket (aSection P f) (aSection P g)) (aSection P h) =
      -(2⁻¹ : ℝ) •
          vectorFieldDerivation (aSection P h).1
            (courantPairing (aSection P g) (aSection P f)) -
        vectorFieldDerivation P.eMinusSection.1 f *
          courantPairing (aSection P (vectorFieldDerivation P.ePlusSection.1 g))
            (aSection P h) -
        vectorFieldDerivation P.ePlusSection.1 f *
          courantPairing (aSection P (vectorFieldDerivation P.eMinusSection.1 g))
            (aSection P h) := by
  nth_rw 1 [aSection_def]
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    courantBracket_courantDiffLift_left, courantBracket_smul_left, courantBracket_smul_left,
    courantPairing_ePlus_aSection, courantPairing_eMinus_aSection, zero_smul, zero_smul,
    smul_zero, add_zero, add_zero, courantBracket_ePlus_aSection hP g,
    courantBracket_eMinus_aSection hP g]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [courantPairing_ePlus_aSection, courantPairing_eMinus_aSection,
    mul_zero, mul_zero, sub_zero, sub_zero, aSection_fst_derivation,
    courantPairing_smul_left_real, courantPairing_courantDiffLift_left, courantAnchor_apply]

private lemma courantPairing_courantBracket_pSection_pSection_aSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g h : C^∞⟮I, M; ℝ⟯) :
    courantPairing (courantBracket (pSection P f) (pSection P g)) (aSection P h) =
      canonicalB0 P f (canonicalB0 P g h) + canonicalB0 P g (canonicalB0 P h f) -
        vectorFieldDerivation P.eMinusSection.1 h *
          (courantPairing (aSection P (vectorFieldDerivation P.ePlusSection.1 f))
              (aSection P g) -
            (2⁻¹ : ℝ) •
              vectorFieldDerivation P.ePlusSection.1
                (courantPairing (aSection P f) (aSection P g))) -
        vectorFieldDerivation P.ePlusSection.1 h *
          (courantPairing (aSection P (vectorFieldDerivation P.eMinusSection.1 f))
              (aSection P g) -
            (2⁻¹ : ℝ) •
              vectorFieldDerivation P.eMinusSection.1
                (courantPairing (aSection P f) (aSection P g))) := by
  have hp_diff : courantPairing (courantBracket (pSection P f) (pSection P g))
      (courantDiffLift h) =
      canonicalB0 P f (canonicalB0 P g h) + canonicalB0 P g (canonicalB0 P h f) := by
    rw [courantPairing_courantDiffLift_right, courantAnchor_apply, courantBracket_fst,
      vectorFieldDerivation_bracket, vectorFieldDerivation_pSection, vectorFieldDerivation_pSection,
      vectorFieldDerivation_pSection, vectorFieldDerivation_pSection,
      (isAlternatingBiderivation_canonicalB0 P).skew f h, map_neg]
    ring
  have hp_sec : ∀ (E : GeneralizedTangentSection I M),
      courantPairing E (pSection P f) = 0 → courantPairing E (pSection P g) = 0 →
      courantPairing (courantBracket E (pSection P f)) (pSection P g) =
        courantPairing (aSection P (vectorFieldDerivation E.1 f)) (aSection P g) →
      courantPairing (courantBracket (pSection P f) (pSection P g)) E =
        courantPairing (aSection P (vectorFieldDerivation E.1 f)) (aSection P g) -
          (2⁻¹ : ℝ) • vectorFieldDerivation E.1 (courantPairing (aSection P f) (aSection P g)) :=
    fun E hEf hEg hbr ↦ by
      rw [courantPairing_courantBracket_self_right,
        show vectorFieldDerivation (pSection P f).1 (courantPairing (pSection P g) E) = 0 by
          rw [courantPairing_symm, hEg, map_zero],
        show dorfmanBracket (pSection P f) E = -courantBracket E (pSection P f) by
          rw [dorfmanBracket_add_swap_zero_of_pairing (by rw [courantPairing_symm, hEf]),
            dorfmanBracket_of_courantPairing_eq_zero hEf],
        map_neg, zero_sub, neg_neg, courantPairing_symm (pSection P g), hbr,
        courantPairing_pSection_pSection]
  nth_rw 1 [aSection_def]
  simp only [map_sub, map_smul, smul_eq_mul]
  rw [hp_diff,
    hp_sec P.ePlusSection (courantPairing_ePlus_pSection P f) (courantPairing_ePlus_pSection P g)
      (courantPairing_courantBracket_ePlus_pSection hP f g),
    hp_sec P.eMinusSection (courantPairing_eMinus_pSection P f) (courantPairing_eMinus_pSection P g)
      (courantPairing_courantBracket_eMinus_pSection hP f g)]

private lemma courantPairing_courantBracket_aSection_pSection_pSection
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) (f g h : C^∞⟮I, M; ℝ⟯) :
    courantPairing (courantBracket (aSection P f) (pSection P g)) (pSection P h) =
      (2⁻¹ : ℝ) • canonicalB0 P h (canonicalB0 P f g) -
        vectorFieldDerivation P.eMinusSection.1 f *
          courantPairing (aSection P (vectorFieldDerivation P.ePlusSection.1 g))
            (aSection P h) -
        vectorFieldDerivation P.ePlusSection.1 f *
          courantPairing (aSection P (vectorFieldDerivation P.eMinusSection.1 g))
            (aSection P h) := by
  nth_rw 1 [aSection_def]
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    courantBracket_courantDiffLift_left, courantBracket_smul_left, courantBracket_smul_left,
    courantPairing_ePlus_pSection, courantPairing_eMinus_pSection, zero_smul, zero_smul,
    smul_zero, add_zero, add_zero]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [courantPairing_smul_left_real, courantPairing_courantDiffLift_left, courantAnchor_apply,
    courantPairing_ePlus_pSection, courantPairing_eMinus_pSection,
    mul_zero, mul_zero, sub_zero, sub_zero,
    courantPairing_courantBracket_ePlus_pSection hP g h,
    courantPairing_courantBracket_eMinus_pSection hP g h,
    vectorFieldDerivation_pSection, vectorFieldDerivation_pSection,
    (isAlternatingBiderivation_canonicalB0 P).skew g f, map_neg]
  module

/-- **Main Theorem (`[T1]` for `B₀`)**: When `P` is normal, `canonicalB0 P` satisfies the Jacobi
identity and is therefore a Poisson bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem isPoissonBracket_canonicalB0 {P : AlmostGeneralizedContactStructure I M}
    (hP : P.IsNormal) : (canonicalB0 P).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨isAlternatingBiderivation_canonicalB0 P, fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  let s_f := zSection P f
  let s_g := zSection P g
  let w := complexCourantBracket s_f s_g
  have hw_eig : w.evalAt x ∈ (P.atPoint x).eigOneZero :=
    (P.atPoint x).mem_eigOneZero_of_mem_lPlus_of_mem_lMinus
      ((isLPlusClosed_iff' P).mp (P.isNormal_iff.mp hP).1
        (zSection_evalAt_mem_lPlus P f) (zSection_evalAt_mem_lPlus P g) x)
      ((isLMinusClosed_iff' P).mp (P.isNormal_iff.mp hP).2.1
        (zSection_evalAt_mem_lMinus P f) (zSection_evalAt_mem_lMinus P g) x)
  have hcp := congrArg Complex.re
    ((P.atPoint x).complexPairing_eigOneZero hw_eig (zSection_evalAt_mem_eigOneZero P h x))
  have hw_eq : w =
      (courantBracket (aSection P f) (aSection P g) -
          courantBracket (pSection P f) (pSection P g),
        courantBracket (aSection P g) (pSection P f) -
          courantBracket (aSection P f) (pSection P g)) := by
    refine Prod.ext ?_ ?_
    · rw [complexCourantBracket_fst]
      dsimp only [w, s_f, s_g, zSection]
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    · rw [complexCourantBracket_snd]
      dsimp only [w, s_f, s_g, zSection]
      rw [map_neg, map_neg, LinearMap.neg_apply, courantBracket_swap (pSection P f)]
      abel
  rw [hw_eq, zSection, complexPairing_evalAt] at hcp
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re] at hcp
  have hneg : courantPairing (courantBracket (aSection P g) (pSection P f) -
        courantBracket (aSection P f) (pSection P g)) (-pSection P h) x =
      -courantPairing (courantBracket (aSection P g) (pSection P f) -
        courantBracket (aSection P f) (pSection P g)) (pSection P h) x := by
    rw [(courantPairing _).map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
  rw [hneg, sub_neg_eq_add] at hcp
  have hfull :
      courantPairing (courantBracket (aSection P f) (aSection P g)) (aSection P h) -
        courantPairing (courantBracket (pSection P f) (pSection P g)) (aSection P h) +
        (courantPairing (courantBracket (aSection P g) (pSection P f)) (pSection P h) -
          courantPairing (courantBracket (aSection P f) (pSection P g)) (pSection P h)) =
      -(canonicalB0 P f (canonicalB0 P g h) + canonicalB0 P g (canonicalB0 P h f) +
        canonicalB0 P h (canonicalB0 P f g)) := by
    rw [courantPairing_courantBracket_aSection_aSection_aSection hP f g h,
      courantPairing_courantBracket_pSection_pSection_aSection hP f g h,
      courantPairing_courantBracket_aSection_pSection_pSection hP g f h,
      courantPairing_courantBracket_aSection_pSection_pSection hP f g h,
      (isAlternatingBiderivation_canonicalB0 P).skew g f, map_neg]
    ext y
    simp only [courantPairing_aSection_aSection,
      vectorFieldDerivation_ePlus_eMinus_apply hP f,
      vectorFieldDerivation_ePlus_eMinus_apply hP g,
      aSection_fst_derivation, map_sub, map_neg, Derivation.leibniz,
      ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have hx_e1 := congrArg (· y)
      (vectorFieldDerivation_ePlus_eMinus_apply hP (vectorFieldDerivation P.ePlusSection.1 f))
    have hx_e2 := congrArg (· y)
      (vectorFieldDerivation_ePlus_eMinus_apply hP (vectorFieldDerivation P.eMinusSection.1 f))
    have hx_g1 := congrArg (· y) (vectorFieldDerivation_ePlus_eMinus_apply hP g)
    have hx_h1 := congrArg (· y) (vectorFieldDerivation_ePlus_eMinus_apply hP h)
    ring
  have hfull_x := congrArg (· x) hfull
  simp only [map_sub, LinearMap.sub_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    ContMDiffMap.coe_zero, Pi.zero_apply] at hfull_x hcp ⊢
  linarith

private lemma isPoissonBracket_add_wedgeBiderivation
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B₀ : A →ₗ[R] A →ₗ[R] A} (hB₀ : B₀.IsPoissonBracket)
    {D₁ D₂ : Derivation R A A}
    (hcomm : Commute (D₁ : Module.End R A) D₂)
    (hD₁ : ∀ f g, D₁ (B₀ f g) = B₀ (D₁ f) g + B₀ f (D₁ g))
    (hD₂ : ∀ f g, D₂ (B₀ f g) = B₀ (D₂ f) g + B₀ f (D₂ g)) :
    (B₀ + LinearMap.wedgeBiderivation D₁ D₂).IsPoissonBracket := by
  have hΛ : (LinearMap.wedgeBiderivation D₁ D₂).IsPoissonBracket :=
    LinearMap.isPoissonBracket_wedgeBiderivation D₁ D₂ hcomm
  have hB₀a := hB₀.isAlternatingBiderivation
  have hΛa := hΛ.isAlternatingBiderivation
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨?_, fun f g h ↦ ?_⟩
  · rw [LinearMap.isAlternatingBiderivation_iff]
    refine ⟨fun f ↦ by simp [hB₀a.apply_self, hΛa.apply_self], fun f g h ↦ ?_⟩
    simp only [LinearMap.add_apply]
    rw [hB₀a.leibniz_right, hΛa.leibniz_right]
    ring
  let Λ := LinearMap.wedgeBiderivation D₁ D₂
  have hjB := hB₀.jacobi f g h
  have hjΛ := hΛ.jacobi f g h
  have hcross :
      B₀ f (Λ g h) + B₀ g (Λ h f) + B₀ h (Λ f g) +
        (Λ f (B₀ g h) + Λ g (B₀ h f) + Λ h (B₀ f g)) = 0 := by
    have hL1 : ∀ a b c, B₀ a (Λ b c) =
        B₀ a (D₂ b) * D₁ c + D₂ b * B₀ a (D₁ c) -
          B₀ a (D₁ b) * D₂ c - D₁ b * B₀ a (D₂ c) := by
      intro a b c
      simp only [Λ, LinearMap.wedgeBiderivation_apply, map_sub, hB₀.leibniz_right]
      ring
    have hL2 : ∀ a b c, Λ a (B₀ b c) =
        D₂ a * (B₀ (D₁ b) c + B₀ b (D₁ c)) - D₁ a * (B₀ (D₂ b) c + B₀ b (D₂ c)) := by
      intro a b c
      simp only [Λ, LinearMap.wedgeBiderivation_apply, hD₁, hD₂]
    rw [hL1 f g h, hL1 g h f, hL1 h f g, hL2 f g h, hL2 g h f, hL2 h f g,
      hB₀.skew (D₁ g) h, hB₀.skew (D₂ g) h, hB₀.skew (D₁ h) f, hB₀.skew (D₂ h) f,
      hB₀.skew (D₁ f) g, hB₀.skew (D₂ f) g,
      hB₀.skew g (D₁ f), hB₀.skew g (D₂ f), hB₀.skew h (D₁ g), hB₀.skew h (D₂ g),
      hB₀.skew f (D₁ h), hB₀.skew f (D₂ h)]
    ring
  simp only [LinearMap.add_apply, map_add]
  linear_combination hjB + hjΛ + hcross

/-- **Main Theorem (`[T1]` for `π_M = π_0 + e₋ ∧ e₊`)**: When `P` is normal (`P.IsNormal`),
`canonicalPoissonBracket P` is a Poisson bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem isPoissonBracket_canonicalPoissonBracket
    {P : AlmostGeneralizedContactStructure I M} (hP : P.IsNormal) :
    (canonicalPoissonBracket P).IsPoissonBracket :=
  isPoissonBracket_add_wedgeBiderivation
    (isPoissonBracket_canonicalB0 hP)
    (commute_vectorFieldDerivation_ePlus_eMinus hP)
    (vectorFieldDerivation_canonicalB0_eMinus hP)
    (vectorFieldDerivation_canonicalB0_ePlus hP)

/-! ### B-Field Gauge Invariance of the Canonical Poisson Structure -/

@[simp]
theorem canonicalField0_bFieldTransform (B : SmoothTwoForm I M)
    (P : AlmostGeneralizedContactStructure I M) (f : C^∞⟮I, M; ℝ⟯) :
    canonicalField0 (P.bFieldTransform B) f = canonicalField0 P f := by
  ext x
  simp [canonicalField0_apply, linearBFieldGauge_apply]

@[simp]
theorem canonicalB0_bFieldTransform (B : SmoothTwoForm I M)
    (P : AlmostGeneralizedContactStructure I M) :
    canonicalB0 (P.bFieldTransform B) = canonicalB0 P := by
  ext f g x
  rw [canonicalB0_apply, canonicalB0_apply,
    AlmostGeneralizedContactStructure.bFieldTransform_atPoint,
    LinearGeneralizedAlmostContact.bFieldTransform_apply, linearBFieldGauge_apply,
    linearBFieldGauge_apply, map_zero, add_zero]

@[simp]
theorem canonicalSharp_bFieldTransform (B : SmoothTwoForm I M)
    (P : AlmostGeneralizedContactStructure I M) (x : M) :
    canonicalSharp (P.bFieldTransform B) x = canonicalSharp P x := by
  ext α
  simp [canonicalSharp_apply, linearBFieldGauge_apply, bFieldGauge_fst]

@[simp]
theorem canonicalBivector_bFieldTransform (B : SmoothTwoForm I M)
    (P : AlmostGeneralizedContactStructure I M) :
    canonicalBivector (P.bFieldTransform B) = canonicalBivector P := by
  ext x α β
  simp [canonicalBivector_apply]

@[simp]
theorem canonicalPoissonBracket_bFieldTransform (B : SmoothTwoForm I M)
    (P : AlmostGeneralizedContactStructure I M) :
    canonicalPoissonBracket (P.bFieldTransform B) = canonicalPoissonBracket P := by
  ext f g x
  simp [canonicalPoissonBracket_apply, bFieldGauge_fst]

end CourantProof

end NormalityPoisson

/-! ### Generalized Sasakian Structures and Properties -/

section GeneralizedSasakian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A generalized almost contact metric structure `G` on `M` is **generalized Sasakian**
(Talvacchia) when the underlying generalized almost contact structure is normal, `dη ≠ 0`, and
`id + e^t • (dη)♭ ∘ π♯` is bijective on `T^*_x M` for every `t : ℝ` and `x : M`. -/
def GeneralizedAlmostContactMetric.IsGeneralizedSasakian
    (G : GeneralizedAlmostContactMetric I M) : Prop :=
  G.toAlmostGeneralizedContactStructure.IsNormal ∧
    mextDerivₗ I 1 G.etaForm ≠ 0 ∧
    ∀ (t : ℝ) (x : M),
      Function.Bijective
        (ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) +
          Real.exp t •
            ((SmoothTwoForm.flat (mextDerivₗ I 1 G.etaForm) x).comp
              (canonicalSharp G.toAlmostGeneralizedContactStructure x)))

/-- Definitional unfolding lemma for `GeneralizedAlmostContactMetric.IsGeneralizedSasakian`. -/
theorem GeneralizedAlmostContactMetric.isGeneralizedSasakian_def
    (G : GeneralizedAlmostContactMetric I M) :
    G.IsGeneralizedSasakian ↔
      G.toAlmostGeneralizedContactStructure.IsNormal ∧
        mextDerivₗ I 1 G.etaForm ≠ 0 ∧
        ∀ (t : ℝ) (x : M),
          Function.Bijective
            (ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) +
              Real.exp t •
                ((SmoothTwoForm.flat (mextDerivₗ I 1 G.etaForm) x).comp
                  (canonicalSharp G.toAlmostGeneralizedContactStructure x))) :=
  Iff.rfl

/-- Characterization of `GeneralizedAlmostContactMetric.IsGeneralizedSasakian`. -/
@[grind =]
theorem GeneralizedAlmostContactMetric.isGeneralizedSasakian_iff
    (G : GeneralizedAlmostContactMetric I M) :
    G.IsGeneralizedSasakian ↔
      G.toAlmostGeneralizedContactStructure.IsNormal ∧
        mextDerivₗ I 1 G.etaForm ≠ 0 ∧
        ∀ (t : ℝ) (x : M),
          Function.Bijective
            (ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) +
              Real.exp t •
                ((SmoothTwoForm.flat (mextDerivₗ I 1 G.etaForm) x).comp
                  (canonicalSharp G.toAlmostGeneralizedContactStructure x))) :=
  Iff.rfl

/-- Reindexing `t ↦ t ± log 2` relates the `dη`-convention to `(1 / 2) • dη`. -/
theorem GeneralizedAlmostContactMetric.isGeneralizedSasakian_bijective_iff_half
    (G : GeneralizedAlmostContactMetric I M) :
    (∀ (t : ℝ) (x : M),
      Function.Bijective
        (ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) +
          Real.exp t •
            ((SmoothTwoForm.flat (mextDerivₗ I 1 G.etaForm) x).comp
              (canonicalSharp G.toAlmostGeneralizedContactStructure x)))) ↔
    (∀ (t : ℝ) (x : M),
      Function.Bijective
        (ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) +
          Real.exp t •
            (((2⁻¹ : ℝ) • SmoothTwoForm.flat (mextDerivₗ I 1 G.etaForm) x).comp
              (canonicalSharp G.toAlmostGeneralizedContactStructure x)))) := by
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  constructor
  · intro h t x
    have ht := h (t - Real.log 2) x
    rwa [Real.exp_sub, hlog, div_eq_mul_inv, mul_smul, ← ContinuousLinearMap.smul_comp] at ht
  · intro h t x
    have ht := h (t + Real.log 2) x
    rwa [Real.exp_add, hlog, ← ContinuousLinearMap.smul_comp, smul_smul,
      show Real.exp t * 2 * (2⁻¹ : ℝ) = Real.exp t by ring] at ht

/-- A normal generalized almost contact metric structure with `dη ≠ 0` and vanishing canonical
Poisson sharp map `π♯ = 0` is generalized Sasakian. -/
theorem GeneralizedAlmostContactMetric.isGeneralizedSasakian_of_canonicalSharp_eq_zero
    {G : GeneralizedAlmostContactMetric I M}
    (hnorm : G.toAlmostGeneralizedContactStructure.IsNormal)
    (hdη : mextDerivₗ I 1 G.etaForm ≠ 0)
    (hπ : ∀ x, canonicalSharp G.toAlmostGeneralizedContactStructure x = 0) :
    G.IsGeneralizedSasakian := by
  refine ⟨hnorm, hdη, fun t x ↦ ?_⟩
  have hid :
      ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) +
        Real.exp t •
          ((SmoothTwoForm.flat (mextDerivₗ I 1 G.etaForm) x).comp
            (canonicalSharp G.toAlmostGeneralizedContactStructure x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext fun α ↦ by simp [hπ x]
  rw [hid]
  exact Function.bijective_id

/-- If `dη = 0`, then `G` cannot be generalized Sasakian. -/
theorem GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_mextDeriv_eq_zero
    {G : GeneralizedAlmostContactMetric I M} (hdη : mextDerivₗ I 1 G.etaForm = 0) :
    ¬ G.IsGeneralizedSasakian :=
  fun h ↦ h.2.1 hdη

/-- On any manifold of dimension `≤ 1`, `dη = 0` for degree reasons, so no generalized almost
contact metric structure can be generalized Sasakian. -/
theorem GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_finrank_le_one
    (hE : Module.finrank ℝ E ≤ 1) (G : GeneralizedAlmostContactMetric I M) :
    ¬ G.IsGeneralizedSasakian := by
  apply not_isGeneralizedSasakian_of_mextDeriv_eq_zero
  ext x v
  have hfin : Module.finrank ℝ (TangentSpace I x) < Fintype.card (Fin 2) := by
    rw [TauCeti.finrank_tangentSpace, Fintype.card_fin]
    omega
  have h0 : (mextDerivₗ I 1 G.etaForm).val x = 0 :=
    ContinuousAlternatingMap.eq_zero_of_finrank_lt _ hfin
  change (mextDerivₗ I 1 G.etaForm).val x v = 0
  rw [h0]
  rfl

/-- Shift of the associated `1`-form `η` under a `B`-field gauge transformation. -/
theorem etaForm_bFieldTransform (B : SmoothTwoForm I M)
    (P : AlmostGeneralizedContactStructure I M) :
    (P.bFieldTransform B).etaForm =
      P.etaForm + B.interior (P.ePlusSection.1 + P.eMinusSection.1) := by
  rw [AlmostGeneralizedContactStructure.etaForm_def,
    AlmostGeneralizedContactStructure.bFieldTransform_ePlusSection,
    AlmostGeneralizedContactStructure.bFieldTransform_eMinusSection,
    bFieldGauge_snd, bFieldGauge_snd, AlmostGeneralizedContactStructure.etaForm_def,
    SmoothForm.interior_add_field]
  abel

/-- Exterior derivative of `η` under a closed `B`-field gauge transformation shifts by the Lie
derivative `L_{e₊ + e₋} B`. -/
theorem mextDeriv_etaForm_bFieldTransform_of_isClosed {B : SmoothTwoForm I M} (hB : B.IsClosed)
    (P : AlmostGeneralizedContactStructure I M) :
    mextDerivₗ I 1 (P.bFieldTransform B).etaForm =
      mextDerivₗ I 1 P.etaForm +
        SmoothForm.lieDeriv (P.ePlusSection.1 + P.eMinusSection.1) B := by
  rw [etaForm_bFieldTransform, map_add,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add (P.ePlusSection.1 + P.eMinusSection.1) B,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero B).mp hB, SmoothForm.interior_zero, zero_add]

/-- A closed `B`-field gauge transformation satisfying `L_{e₊ + e₋} B = 0` preserves
`IsGeneralizedSasakian`. -/
theorem GeneralizedAlmostContactMetric.isGeneralizedSasakian_bFieldTransform_iff
    {B : SmoothTwoForm I M} (hB : B.IsClosed) (G : GeneralizedAlmostContactMetric I M)
    (hinv : SmoothForm.lieDeriv (G.ePlusSection.1 + G.eMinusSection.1) B = 0) :
    (G.bFieldTransform B).IsGeneralizedSasakian ↔ G.IsGeneralizedSasakian := by
  have hd : mextDerivₗ I 1
      (G.toAlmostGeneralizedContactStructure.bFieldTransform B).etaForm =
      mextDerivₗ I 1 G.etaForm := by
    rw [mextDeriv_etaForm_bFieldTransform_of_isClosed hB, hinv, add_zero]
  simp only [isGeneralizedSasakian_iff, bFieldTransform_toAlmostGeneralizedContactStructure,
    AlmostGeneralizedContactStructure.isNormal_bFieldTransform_iff hB,
    canonicalSharp_bFieldTransform, hd]

end GeneralizedSasakian

end PaperLib.GeneralizedContact
