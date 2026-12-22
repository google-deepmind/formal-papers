module

public import PaperLib.Geometry.Manifold.Bivector
public import PaperLib.Geometry.Manifold.CartanCalculus

import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Koszul Bracket, Schouten–Nijenhuis Bracket, and Conformal Bivector Calculus

On a Hausdorff boundaryless `C^∞` real manifold `M` modeled on a finite-dimensional real normed
space `E`, any smooth bivector field—modeled algebraically as an alternating `ℝ`-biderivation
`Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯` (`LinearMap.IsAlternatingBiderivation`)—
induces the Koszul calculus on smooth differential forms without assuming the Jacobi identity:

1. **One-form anchor, pairing, Koszul bracket, and characteristic distribution**:
   `LinearMap.IsAlternatingBiderivation.oneFormField`,
   `LinearMap.IsAlternatingBiderivation.oneFormPairing`,
   `LinearMap.IsAlternatingBiderivation.oneFormKoszulBracket`,
   and `LinearMap.IsAlternatingBiderivation.characteristicDist`.
2. **Contraction `Λ♯ : Ω^k(M) → 𝔛^k(M)` and the Schouten–Koszul identity**:
   `LinearMap.IsAlternatingBiderivation.sharpForm`, the Schouten–Nijenhuis multivector
   `LinearMap.IsAlternatingBiderivation.schoutenBivector` (`½[Λ, Λ]`), and the Schouten–Koszul
   identity equating `[Λ♯ α, Λ♯ β] - Λ♯ [α, β]_K` with `½[Λ, Λ](α, β, ·)`.
3. **Conformal rescaling**: `LinearMap.smulBiderivation`,
   `LinearMap.isAlternatingBiderivation_smulBiderivation`, and the scaling formulas for the
   sharp map, Koszul bracket, and Schouten–Nijenhuis trivector under `Λ ↦ f • Λ`.

## Main declarations

- `LinearMap.IsAlternatingBiderivation.oneFormField`,
  `LinearMap.IsAlternatingBiderivation.oneFormPairing`,
  `LinearMap.IsAlternatingBiderivation.oneFormKoszulBracket`,
  `LinearMap.IsAlternatingBiderivation.characteristicDist`.
- `LinearMap.IsAlternatingBiderivation.sharpForm`,
  `LinearMap.IsAlternatingBiderivation.schoutenDefect`,
  `LinearMap.IsAlternatingBiderivation.schoutenBivector`,
  `LinearMap.IsAlternatingBiderivation.schoutenBivector_eq_sharpForm_iff`.
- `LinearMap.smulBiderivation`,
  `LinearMap.isAlternatingBiderivation_smulBiderivation`,
  `LinearMap.IsAlternatingBiderivation.oneFormKoszulBracket_smulBiderivation`,
  `LinearMap.IsAlternatingBiderivation.schoutenBivector_smulBiderivation`.

## References

* Nasser Saipele nansidi, Bertuel Tangue Ndawa, Luc Emery Diekouam Fotso, Emmanuel Fouotsa,
  Joseph Dongho, *Factorization of Isomorphisms of $(H,θ)$-twisted Lie algebroids*,
  arXiv:2608.09306 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace LinearMap

section BivectorKoszul

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-! ### Sharp anchor, pairing, Koszul bracket, and characteristic distribution -/

/-- `C^∞⟮I, M; ℝ⟯`-linear map sending `α : SmoothForm I M ℝ 1` to the vector field `Λ♯(α)`. -/
def IsAlternatingBiderivation.oneFormField (hΛ : Λ.IsAlternatingBiderivation) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun α := ⟨fun x ↦ hΛ.sharpSection x (SmoothForm.degreeOneEquiv α x),
    hΛ.sharpSection.contMDiff.clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff⟩
  map_add' _ _ := by ext x; simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply]; rfl
  map_smul' _ _ := by
    ext x; simp only [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      map_smul, RingHom.id_apply]; rfl

/-- Pointwise evaluation formula `hΛ.oneFormField α x = Λ♯_x(α_x)`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.oneFormField_apply
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) (x : M) :
    hΛ.oneFormField α x = hΛ.sharpAt x (SmoothForm.degreeOneEquiv α x) :=
  hΛ.sharpSection_apply x (SmoothForm.degreeOneEquiv α x)

/-- Applying `hΛ.oneFormField` to an exact one-form `df` yields the vector field of
`hΛ.rightDerivation f`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.oneFormField_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) :
    hΛ.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) =
      derivationEquivSmoothVectorField (hΛ.rightDerivation f) := by
  ext x
  rw [oneFormField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hΛ.sharpAt_mvfderiv,
    Derivation.derivationEquivSmoothVectorField_apply_apply]

/-- Differentiating `g` along `hΛ.oneFormField (df)` recovers `Λ f g`. -/
@[grind =] theorem IsAlternatingBiderivation.mvfderiv_oneFormField_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I g x (hΛ.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x) = Λ f g x := by
  rw [oneFormField_mextDeriv_ofFunction, Derivation.derivationEquivSmoothVectorField_apply_apply,
    Derivation.mvfderiv_vectorField, rightDerivation_apply]

/-- `C^∞⟮I, M; ℝ⟯`-bilinear pairing `Λ(α, β)` sending `x` to `β_x(Λ♯_x(α_x))`. -/
def IsAlternatingBiderivation.oneFormPairing (hΛ : Λ.IsAlternatingBiderivation) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun α :=
    { toFun := fun β ↦ SmoothForm.evalVectorField β (hΛ.oneFormField α)
      map_add' := fun β₁ β₂ ↦ SmoothForm.evalVectorField_add_left β₁ β₂ (hΛ.oneFormField α)
      map_smul' := fun f β ↦ SmoothForm.evalVectorField_smul_contMDiffMap_left f β _ }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      SmoothForm.evalVectorField_add_right]
  map_smul' f α := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.map_smul, SmoothForm.evalVectorField_smul_contMDiffMap_right, smul_eq_mul]

/-- Pointwise evaluation formula `hΛ.oneFormPairing α β x = β_x(Λ♯(α)_x)`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.oneFormPairing_apply
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) (x : M) :
    hΛ.oneFormPairing α β x = SmoothForm.degreeOneEquiv β x (hΛ.oneFormField α x) :=
  SmoothForm.evalVectorField_apply β (hΛ.oneFormField α) x

/-- Pointwise agreement of `oneFormPairing` with `bivectorAt`. -/
theorem IsAlternatingBiderivation.oneFormPairing_eq_bivectorAt
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) (x : M) :
    hΛ.oneFormPairing α β x =
      hΛ.bivectorAt x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x) := by
  rw [oneFormPairing_apply, bivectorAt_apply, oneFormField_apply]

/-- Skew-symmetry `Λ(α, β) = -Λ(β, α)` of `IsAlternatingBiderivation.oneFormPairing`. -/
theorem IsAlternatingBiderivation.oneFormPairing_skew
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    hΛ.oneFormPairing α β = -hΛ.oneFormPairing β α :=
  ContMDiffMap.ext fun x ↦ by
    rw [oneFormPairing_apply, oneFormField_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
      oneFormPairing_apply, oneFormField_apply, hΛ.sharpAt_skew]

/-- Diagonal vanishing `Λ(α, α) = 0` of `IsAlternatingBiderivation.oneFormPairing`. -/
@[simp] theorem IsAlternatingBiderivation.oneFormPairing_self
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) :
    hΛ.oneFormPairing α α = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [oneFormPairing_apply, oneFormField_apply, hΛ.apply_sharpAt_self]; rfl

/-- Pairing exact differentials `df` and `dg` via `hΛ.oneFormPairing` recovers `Λ f g`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.oneFormPairing_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f g : C^∞⟮I, M; ℝ⟯) :
    hΛ.oneFormPairing (mextDerivₗ I 0 (SmoothForm.ofFunction f))
      (mextDerivₗ I 0 (SmoothForm.ofFunction g)) = Λ f g := by
  ext x
  rw [oneFormPairing_eq_bivectorAt, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, bivectorAt_mvfderiv]

/-- Smooth Koszul bracket `[α, β]_K = L_{Λ♯(α)} β - L_{Λ♯(β)} α - d(Λ(α, β))` on one-forms
associated to any alternating biderivation `Λ`. -/
def IsAlternatingBiderivation.oneFormKoszulBracket (hΛ : Λ.IsAlternatingBiderivation) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 where
  toFun α :=
    { toFun := fun β ↦ SmoothForm.lieDeriv (hΛ.oneFormField α) β -
        SmoothForm.lieDeriv (hΛ.oneFormField β) α -
        mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing α β))
      map_add' := fun _ _ ↦ by simp only [map_add, SmoothForm.lieDeriv_add_field]; abel
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, map_smul,
          RingHom.id_apply, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      SmoothForm.lieDeriv_add_field]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, map_smul, smul_sub]

/-- Underlying rough-form expansion of `IsAlternatingBiderivation.oneFormKoszulBracket`. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_def
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    (hΛ.oneFormKoszulBracket α β).val = mlieDerivForm (hΛ.oneFormField α) β.val -
      mlieDerivForm (hΛ.oneFormField β) α.val -
      mextDeriv (RoughForm.ofFunction I (hΛ.oneFormPairing α β)) := by
  change (SmoothForm.lieDeriv (hΛ.oneFormField α) β -
      SmoothForm.lieDeriv (hΛ.oneFormField β) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing α β))).val = _
  rw [Submodule.coe_sub, Submodule.coe_sub, SmoothForm.coe_lieDeriv, SmoothForm.coe_lieDeriv,
    mextDerivₗ_apply, SmoothForm.ofFunctionLinearMap_apply, SmoothForm.coe_ofFunction]

/-- Cartan simplification `[α, β]_K = L_{Λ♯(α)} β - ι_{Λ♯(β)} dα` on smooth one-forms. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_eq_lieDeriv_sub_interior
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    hΛ.oneFormKoszulBracket α β = SmoothForm.lieDeriv (hΛ.oneFormField α) β -
      (mextDerivₗ I 1 α).interior (hΛ.oneFormField β) := by
  have hint : α.interior (hΛ.oneFormField β) =
      -SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing α β) := by
    ext x v
    have h0 : Matrix.vecCons (hΛ.oneFormField β x) v = ![hΛ.oneFormField β x] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [SmoothForm.interior_apply, h0, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      ← hΛ.oneFormPairing_apply, hΛ.oneFormPairing_skew β α, ContMDiffMap.coe_neg, Pi.neg_apply,
      SmoothForm.neg_toRoughForm, Pi.neg_apply, neg_apply, SmoothForm.ofFunctionLinearMap_apply,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  change SmoothForm.lieDeriv (hΛ.oneFormField α) β -
      SmoothForm.lieDeriv (hΛ.oneFormField β) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing α β)) = _
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add (hΛ.oneFormField β) α, hint, map_neg]; abel

/-- Cartan simplification `[α, β]_K = L_{Λ♯(α)} β - ι_{Λ♯(β)} dα` as rough one-forms. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    (hΛ.oneFormKoszulBracket α β).val = mlieDerivForm (hΛ.oneFormField α) β.val -
      (mextDeriv α.val).interior (hΛ.oneFormField β) := by
  simpa only [Submodule.coe_sub, SmoothForm.coe_lieDeriv, SmoothForm.coe_interior,
    mextDerivₗ_apply] using
    congrArg Subtype.val (hΛ.oneFormKoszulBracket_eq_lieDeriv_sub_interior α β)

/-- Pointwise Cartan formula for `[α, β]_K` evaluated on a tangent vector `v`. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_apply
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    (hΛ.oneFormKoszulBracket α β).val x ![v] = mlieDerivForm (hΛ.oneFormField α) β.val x ![v] -
      mextDeriv α.val x ![hΛ.oneFormField β x, v] := by
  rw [hΛ.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior, Pi.sub_apply,
    sub_apply, RoughForm.interior_apply]

/-- Alternating property `[α, α]_K = 0` of `IsAlternatingBiderivation.oneFormKoszulBracket`. -/
@[simp] theorem IsAlternatingBiderivation.oneFormKoszulBracket_self
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) :
    hΛ.oneFormKoszulBracket α α = 0 := by
  change SmoothForm.lieDeriv (hΛ.oneFormField α) α -
      SmoothForm.lieDeriv (hΛ.oneFormField α) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing α α)) = 0
  rw [sub_self, hΛ.oneFormPairing_self, map_zero, map_zero, sub_zero]

/-- Skew-symmetry `[α, β]_K = -[β, α]_K` of `IsAlternatingBiderivation.oneFormKoszulBracket`. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_skew
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    hΛ.oneFormKoszulBracket α β = -hΛ.oneFormKoszulBracket β α := by
  change SmoothForm.lieDeriv (hΛ.oneFormField α) β -
      SmoothForm.lieDeriv (hΛ.oneFormField β) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing α β)) =
    -(SmoothForm.lieDeriv (hΛ.oneFormField β) α -
      SmoothForm.lieDeriv (hΛ.oneFormField α) β -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hΛ.oneFormPairing β α)))
  rw [hΛ.oneFormPairing_skew α β, map_neg, map_neg]; abel

/-- On exact differentials, `[d f, d g]_K = d (Λ f g)`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.oneFormKoszulBracket_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f g : C^∞⟮I, M; ℝ⟯) :
    hΛ.oneFormKoszulBracket (mextDerivₗ I 0 (SmoothForm.ofFunction f))
      (mextDerivₗ I 0 (SmoothForm.ofFunction g)) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (Λ f g)) := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction f)
  rw [oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ (SmoothForm.isClosed_mextDerivₗ _),
    hd2, SmoothForm.interior_zero, sub_zero]
  congr 1; ext x v
  have h0 : Matrix.vecCons (hΛ.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x) v =
      ![hΛ.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [SmoothForm.interior_apply, h0, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_oneFormField_mextDeriv_ofFunction,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

/-- Right Leibniz rule `[α, f • β]_K = f • [α, β]_K + (df(Λ♯(α))) • β`. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_smul_right
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) :
    hΛ.oneFormKoszulBracket α (f • β) = f • hΛ.oneFormKoszulBracket α β +
      (derivationEquivSmoothVectorField.symm (hΛ.oneFormField α) f) • β := by
  rw [oneFormKoszulBracket_eq_lieDeriv_sub_interior, oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    SmoothForm.lieDeriv_smul_contMDiffMap, LinearMap.map_smul,
    SmoothForm.interior_smul_contMDiffMap_field,
    ContMDiffSection.derivationEquivSmoothVectorField_symm_apply, smul_sub]
  abel

/-- Left Leibniz rule `[f • α, β]_K = f • [α, β]_K - (df(Λ♯(β))) • α`. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_smul_left
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) :
    hΛ.oneFormKoszulBracket (f • α) β = f • hΛ.oneFormKoszulBracket α β -
      (derivationEquivSmoothVectorField.symm (hΛ.oneFormField β) f) • α := by
  rw [hΛ.oneFormKoszulBracket_skew (f • α) β, hΛ.oneFormKoszulBracket_smul_right,
    hΛ.oneFormKoszulBracket_skew β α, smul_neg]; abel

/-- Characteristic distribution `D_Λ(x) = im(Λ♯_x) ≤ TangentSpace I x` at `x : M`. -/
def IsAlternatingBiderivation.characteristicDist
    (hΛ : Λ.IsAlternatingBiderivation) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.range (hΛ.sharpAt x).toLinearMap

/-- Membership criterion for `hΛ.characteristicDist x`: `v ∈ D_Λ(x)` iff `v = Λ♯_x α` for some
covector `α`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.mem_characteristicDist_iff
    (hΛ : Λ.IsAlternatingBiderivation) {x : M} {v : TangentSpace I x} :
    v ∈ hΛ.characteristicDist x ↔ ∃ α : TangentSpace I x →L[ℝ] ℝ, hΛ.sharpAt x α = v := Iff.rfl

/-! ### Contraction on `k`-forms and the Schouten–Koszul identity -/

private lemma contMDiff_apply_oneFormFields (hΛ : Λ.IsAlternatingBiderivation) :
    ∀ (k : ℕ) (ψ : SmoothForm I M ℝ k) (v : Fin k → SmoothForm I M ℝ 1),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ψ.val x (fun i ↦ hΛ.oneFormField (v i) x))
  | 0, ψ, v₀ => by
    have hφ : IsSmoothForm I ∞ (RoughForm.ofFunction I fun x ↦ ψ.val x 0) := by
      rw [← RoughForm.eq_ofFunction, isSmoothForm_def]
      exact ψ.contMDiff
    have heq : (fun x ↦ ψ.val x (fun i : Fin 0 ↦ hΛ.oneFormField (v₀ i) x)) =
        fun x ↦ ψ.val x 0 :=
      funext fun x ↦ congrArg (ψ.val x) (Subsingleton.elim _ 0)
    rw [heq]
    exact isSmoothForm_ofFunction_iff.mp hφ
  | k + 1, ψ, v => by
    have ih := contMDiff_apply_oneFormFields hΛ k
      (ψ.interior (hΛ.oneFormField (v 0))) (fun i ↦ v i.succ)
    have heq : (fun x ↦ ψ.val x (fun i ↦ hΛ.oneFormField (v i) x)) =
        fun x ↦ (ψ.interior (hΛ.oneFormField (v 0))).val x
          (fun i ↦ hΛ.oneFormField (v i.succ) x) := by
      funext x
      rw [SmoothForm.interior_apply]
      congr 1; ext i; cases i using Fin.cases <;> rfl
    rw [heq]
    exact ih

private lemma contMDiff_sharpFormEval (hΛ : Λ.IsAlternatingBiderivation) {k : ℕ}
    (ψ : SmoothForm I M ℝ k) (v : Fin k → SmoothForm I M ℝ 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ (-1 : ℝ) ^ k * ψ.val x (fun i ↦ hΛ.oneFormField (v i) x)) :=
  contMDiff_const.mul (contMDiff_apply_oneFormFields hΛ k ψ v)

private def sharpFormFun (hΛ : Λ.IsAlternatingBiderivation) {k : ℕ}
    (ψ : SmoothForm I M ℝ k) (v : Fin k → SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (-1 : ℝ) ^ k * ψ.val x (fun i ↦ hΛ.oneFormField (v i) x),
    contMDiff_sharpFormEval hΛ ψ v⟩

/-- Contraction `Λ♯ : Ω^k(M) → 𝔛^k(M)` defined by
`Λ♯(ψ)(α₁, …, α_k) = (-1)^k ψ(Λ♯ α₁, …, Λ♯ α_k)` as a `C^∞⟮I, M; ℝ⟯`-linear map. -/
def IsAlternatingBiderivation.sharpForm (hΛ : Λ.IsAlternatingBiderivation) (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[C^∞⟮I, M; ℝ⟯]
      ((SmoothForm I M ℝ 1) [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) where
  toFun ψ :=
    { toFun := sharpFormFun hΛ ψ
      map_update_add' := fun v i α₁ α₂ ↦ by
        classical
        ext x
        have hu : (fun j ↦ hΛ.oneFormField (Function.update v i (α₁ + α₂) j) x) =
            Function.update (fun j ↦ hΛ.oneFormField (v j) x) i
              (hΛ.oneFormField α₁ x + hΛ.oneFormField α₂ x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Function.update_self]
          · simp [hj]
        change (-1 : ℝ) ^ k * ψ.val x (fun j ↦ hΛ.oneFormField (Function.update v i (α₁ +
            α₂) j) x) =
          (-1 : ℝ) ^ k * ψ.val x (fun j ↦ hΛ.oneFormField (Function.update v i α₁ j) x) +
          (-1 : ℝ) ^ k * ψ.val x (fun j ↦ hΛ.oneFormField (Function.update v i α₂ j) x)
        have hu₁ : (fun j ↦ hΛ.oneFormField (Function.update v i α₁ j) x) =
            Function.update (fun j ↦ hΛ.oneFormField (v j) x) i (hΛ.oneFormField α₁ x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Function.update_self]
          · simp [hj]
        have hu₂ : (fun j ↦ hΛ.oneFormField (Function.update v i α₂ j) x) =
            Function.update (fun j ↦ hΛ.oneFormField (v j) x) i (hΛ.oneFormField α₂ x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Function.update_self]
          · simp [hj]
        rw [hu, hu₁, hu₂, ContinuousAlternatingMap.map_update_add, mul_add]
      map_update_smul' := fun v i f α ↦ by
        classical
        ext x
        have hu : (fun j ↦ hΛ.oneFormField (Function.update v i (f • α) j) x) =
            Function.update (fun j ↦ hΛ.oneFormField (v j) x) i
              (f x • hΛ.oneFormField α x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Function.update_self]
          · simp [hj]
        have hu₀ : (fun j ↦ hΛ.oneFormField (Function.update v i α j) x) =
            Function.update (fun j ↦ hΛ.oneFormField (v j) x) i (hΛ.oneFormField α x) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [Function.update_self]
          · simp [hj]
        change (-1 : ℝ) ^ k * ψ.val x (fun j ↦ hΛ.oneFormField (Function.update v i (f • α) j) x) =
          f x * ((-1 : ℝ) ^ k * ψ.val x (fun j ↦ hΛ.oneFormField (Function.update v i α j) x))
        rw [hu, hu₀, ContinuousAlternatingMap.map_update_smul, smul_eq_mul]; ring
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        ext x
        have hEq : hΛ.oneFormField (v i) x = hΛ.oneFormField (v j) x := by rw [hv]
        change (-1 : ℝ) ^ k * ψ.val x (fun l ↦ hΛ.oneFormField (v l) x) = 0
        rw [(ψ.val x).map_eq_zero_of_eq _ hEq hij, mul_zero] }
  map_add' ψ₁ ψ₂ := AlternatingMap.ext fun v ↦ ContMDiffMap.ext fun x ↦ by
    change (-1 : ℝ) ^ k * (ψ₁.val x _ + ψ₂.val x _) =
      ((-1 : ℝ) ^ k * ψ₁.val x _) + ((-1 : ℝ) ^ k * ψ₂.val x _)
    ring
  map_smul' f ψ := AlternatingMap.ext fun v ↦ ContMDiffMap.ext fun x ↦ by
    change sharpFormFun hΛ (f • ψ) v x = (f * sharpFormFun hΛ ψ v) x
    rw [ContMDiffMap.coe_mul, Pi.mul_apply]
    change (-1 : ℝ) ^ k * (f • ψ).val x (fun i ↦ hΛ.oneFormField (v i) x) =
      f x * ((-1 : ℝ) ^ k * ψ.val x (fun i ↦ hΛ.oneFormField (v i) x))
    rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]; ring

/-- Pointwise evaluation formula `hΛ.sharpForm k ψ v x = (-1)^k ψ_x(Λ♯(v_0), …, Λ♯(v_{k-1}))`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.sharpForm_apply
    (hΛ : Λ.IsAlternatingBiderivation) (k : ℕ) (ψ : SmoothForm I M ℝ k)
    (v : Fin k → SmoothForm I M ℝ 1) (x : M) :
    hΛ.sharpForm k ψ v x = (-1 : ℝ) ^ k * ψ.val x (fun i ↦ hΛ.oneFormField (v i) x) := by rfl

/-- Vector-field defect `[Λ♯ α, Λ♯ β] - Λ♯([α, β]_K)` measuring the Schouten–Nijenhuis
bracket `[Λ, Λ]`. -/
def IsAlternatingBiderivation.schoutenDefect (hΛ : Λ.IsAlternatingBiderivation)
    (α β : SmoothForm I M ℝ 1) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (LieAlgebroid.tangent I M).bracket (hΛ.oneFormField α) (hΛ.oneFormField β) -
    hΛ.oneFormField (hΛ.oneFormKoszulBracket α β)

/-- Definitional formula for `IsAlternatingBiderivation.schoutenDefect`. -/
theorem IsAlternatingBiderivation.schoutenDefect_def
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect α β =
      (LieAlgebroid.tangent I M).bracket (hΛ.oneFormField α) (hΛ.oneFormField β) -
        hΛ.oneFormField (hΛ.oneFormKoszulBracket α β) := by rfl

/-- Additivity of `schoutenDefect` in the first argument. -/
@[simp] theorem IsAlternatingBiderivation.schoutenDefect_add_left
    (hΛ : Λ.IsAlternatingBiderivation) (α₁ α₂ β : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect (α₁ + α₂) β = hΛ.schoutenDefect α₁ β + hΛ.schoutenDefect α₂ β := by
  simp only [schoutenDefect_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `schoutenDefect` in the second argument. -/
@[simp] theorem IsAlternatingBiderivation.schoutenDefect_add_right
    (hΛ : Λ.IsAlternatingBiderivation) (α β₁ β₂ : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect α (β₁ + β₂) = hΛ.schoutenDefect α β₁ + hΛ.schoutenDefect α β₂ := by
  simp only [schoutenDefect_def, map_add]; abel

/-- Skew-symmetry `schoutenDefect β α = -schoutenDefect α β`. -/
theorem IsAlternatingBiderivation.schoutenDefect_skew
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect β α = -hΛ.schoutenDefect α β := by
  have hb : (LieAlgebroid.tangent I M).bracket (hΛ.oneFormField β) (hΛ.oneFormField α) =
      -(LieAlgebroid.tangent I M).bracket (hΛ.oneFormField α) (hΛ.oneFormField β) := by
    ext x
    rw [LieAlgebroid.tangent_bracket_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      LieAlgebroid.tangent_bracket_apply, mlieBracket_swap, Pi.neg_apply]
  rw [schoutenDefect_def, schoutenDefect_def, hb, hΛ.oneFormKoszulBracket_skew β α, map_neg]
  abel

/-- Diagonal vanishing `schoutenDefect α α = 0`. -/
@[simp] theorem IsAlternatingBiderivation.schoutenDefect_self
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect α α = 0 := by
  rw [schoutenDefect_def, (LieAlgebroid.tangent I M).bracket_self,
    hΛ.oneFormKoszulBracket_self, map_zero, sub_zero]

private lemma tangent_anchorDeriv_eq (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).anchorDeriv X f = derivationEquivSmoothVectorField.symm X f := by
  ext x
  rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
    ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `schoutenDefect` in the second argument. -/
theorem IsAlternatingBiderivation.schoutenDefect_smul_right
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯)
    (β : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect α (f • β) = f • hΛ.schoutenDefect α β := by
  rw [schoutenDefect_def, schoutenDefect_def, map_smul,
    (LieAlgebroid.tangent I M).bracket_smul_right, hΛ.oneFormKoszulBracket_smul_right,
    map_add, map_smul, map_smul, tangent_anchorDeriv_eq, smul_sub]
  abel

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `schoutenDefect` in the first argument. -/
theorem IsAlternatingBiderivation.schoutenDefect_smul_left
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) :
    hΛ.schoutenDefect (f • α) β = f • hΛ.schoutenDefect α β := by
  rw [← neg_neg (hΛ.schoutenDefect (f • α) β), ← hΛ.schoutenDefect_skew,
    hΛ.schoutenDefect_smul_right, hΛ.schoutenDefect_skew, smul_neg, neg_neg]

/-- Evaluation of `schoutenDefect` on exact one-forms `(df, dg, dh)` equals the algebraic
Schouten–Jacobiator `hΛ.schoutenJacobiator f g h`. -/
theorem IsAlternatingBiderivation.evalVectorField_schoutenDefect_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f g h : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction h))
      (hΛ.schoutenDefect (mextDerivₗ I 0 (SmoothForm.ofFunction f))
        (mextDerivₗ I 0 (SmoothForm.ofFunction g))) =
      hΛ.schoutenJacobiator f g h := by
  ext x
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    schoutenDefect_def, ContMDiffSection.coe_sub, Pi.sub_apply, map_sub,
    LieAlgebroid.tangent_bracket_apply, oneFormKoszulBracket_mextDeriv_ofFunction,
    mvfderiv_oneFormField_mextDeriv_ofFunction, oneFormField_mextDeriv_ofFunction,
    oneFormField_mextDeriv_ofFunction, Derivation.coe_derivationEquivSmoothVectorField,
    Derivation.coe_derivationEquivSmoothVectorField,
    _root_.mvfderiv_mlieBracket (h.contMDiff.contMDiffAt) (by simp)
      ((hΛ.rightDerivation f).contMDiff_vectorField.mdifferentiableAt (by simp))
      ((hΛ.rightDerivation g).contMDiff_vectorField.mdifferentiableAt (by simp))]
  have h1 : mvfderiv I (fun y ↦ mvfderiv I h y ((hΛ.rightDerivation g).vectorField y)) x
      ((hΛ.rightDerivation f).vectorField x) = Λ f (Λ g h) x := by
    have hfun : (fun y ↦ mvfderiv I h y ((hΛ.rightDerivation g).vectorField y)) =
        ⇑(Λ g h) := funext fun y ↦ by
      rw [Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply]
    rw [hfun, Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply]
  have h2 : mvfderiv I (fun y ↦ mvfderiv I h y ((hΛ.rightDerivation f).vectorField y)) x
      ((hΛ.rightDerivation g).vectorField x) = Λ g (Λ f h) x := by
    have hfun : (fun y ↦ mvfderiv I h y ((hΛ.rightDerivation f).vectorField y)) =
        ⇑(Λ f h) := funext fun y ↦ by
      rw [Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply]
    rw [hfun, Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply]
  have hgf : Λ g (Λ h f) x = -Λ g (Λ f h) x := by
    rw [hΛ.skew h f, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
  rw [h1, h2, hΛ.skew (Λ f g) h, ContMDiffMap.coe_neg, Pi.neg_apply,
    hΛ.schoutenJacobiator_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply,
    Pi.add_apply, hgf]
  ring

omit [BoundarylessManifold I M] in
private lemma exists_local_coframe_expansion_at (α : SmoothForm I M ℝ 1) (x₀ : M) :
    ∃ (u c : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯),
      (α.val x₀ = 0 → ∀ i, u i x₀ = 0) ∧
      ∀ᶠ y in 𝓝 x₀, α.val y =
        (∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))).val y := by
  obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  let b := Module.finBasis ℝ E
  let φ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ φ i (F y), (φ i).contMDiff.comp F.contMDiff⟩
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl
    (mem_baseSet_trivializationAt _ _ x₀)
  let s := SmoothForm.degreeOneEquiv α
  let u (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ s y (V i y), fun z ↦ by
      have hz := (s.contMDiff z).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) (hV_smooth i z)
      rw [contMDiffAt_section_iff] at hz
      simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using hz⟩
  refine ⟨u, c, fun hα0 i ↦ ?_, ?_⟩
  · have hs0 : s x₀ = 0 := by
      ext v; rw [SmoothForm.degreeOneEquiv_apply_apply_vec, hα0]; rfl
    change s x₀ (V i x₀) = 0
    rw [hs0]; rfl
  · filter_upwards [hF.eventuallyEq_nhds,
      (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
      hV_eq] with y hFy hy hye hVy
    have hs_eq : s y = ∑ i, u i y • mvfderiv I (c i) y := by
      ext w; rw [sum_apply]
      have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
      have hci (i : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
          mvfderiv I (c i) y v = b.repr (e.continuousLinearMapAt ℝ y v) i := by
        have hci' : mvfderiv I (φ i ∘ F) y v = b.coord i (mvfderiv I (extChartAt I x₀) y v) := by
          rw [← hFy.mvfderiv_eq, mvfderiv_comp y (φ i).mdifferentiableAt hFd,
            ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ i).fderiv,
            ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ← _root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            LinearMap.coe_toContinuousLinearMap']
        have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
        have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at ht'
        have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
          rw [_root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            NormedSpace.fromTangentSpace_apply]
          exact ht.trans ht'.symm
        rw [show (c i : M → ℝ) = φ i ∘ F from rfl, hci', ← htriv, b.coord_apply]
      conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hye w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have huy : u i y = s y (e.localFrame b i y) := congrArg (s y) (hVy i)
      rw [smul_apply, map_smul, hci, huy, smul_eq_mul, smul_eq_mul, mul_comm]
    ext vec
    have hvec : vec = ![vec 0] := funext fun j ↦ by fin_cases j; rfl
    rw [hvec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec, hs_eq, map_sum,
      ← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y, map_sum]
    simp only [ContMDiffSection.evalLinearMap_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

omit [BoundarylessManifold I M] in
private lemma oneFormLinearMap_apply_eq_zero_of_at_eq_zero
    (F : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (x₀ : M) (hα : α.val x₀ = 0) : F α x₀ = 0 := by
  have hzero_nbhd : ∀ (β : SmoothForm I M ℝ 1),
      (∀ᶠ y in 𝓝 x₀, β.val y = 0) → F β x₀ = 0 := by
    intro β hβ
    obtain ⟨U, hU_mem, hU_open, hxU⟩ := eventually_nhds_iff.mp hβ
    obtain ⟨b, hb_supp⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
      (hU_open.mem_nhds hxU)).mem_iff.mp (hU_open.mem_nhds hxU)
    let χ : C^∞⟮I, M; ℝ⟯ := ⟨b, b.contMDiff⟩
    have hβ_eq : (1 - χ) • β = β := by
      ext y v
      by_cases hy : y ∈ U
      · rw [SmoothForm.smul_contMDiffMap_apply, hU_mem y hy, FunLike.coe_zero,
          Pi.zero_apply, smul_zero]
      · have hb0 : b y = 0 := Function.notMem_support.mp fun hm ↦ hy (hb_supp.2 hm)
        rw [SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
          ContMDiffMap.coe_one, Pi.one_apply]
        change (1 - b y) • β.val y v = β.val y v
        rw [hb0, sub_zero, one_smul]
    have hF := congrArg (· x₀) (congrArg F hβ_eq)
    rw [F.map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_sub,
      Pi.sub_apply, ContMDiffMap.coe_one, Pi.one_apply] at hF
    have hb1 : χ x₀ = 1 := b.eq_one
    rw [hb1, sub_self, zero_mul] at hF
    exact hF.symm
  obtain ⟨u, c, hu0, huc⟩ := exists_local_coframe_expansion_at α x₀
  let sumForm : SmoothForm I M ℝ 1 := ∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))
  have hβ_nhds : ∀ᶠ y in 𝓝 x₀, (α - sumForm).val y = 0 := by
    filter_upwards [huc] with y hy
    simp only [sumForm, Submodule.coe_sub, Pi.sub_apply, hy, sub_self]
  have hsub := hzero_nbhd (α - sumForm) hβ_nhds
  rw [F.map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
  rw [hsub]
  simp only [sumForm, map_sum, LinearMap.map_smul, smul_eq_mul, Finset.sum_apply,
    ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Pi.mul_apply, hu0 hα, zero_mul,
    Finset.sum_const_zero]

omit [BoundarylessManifold I M] in
private lemma oneFormLinearMap_apply_eq_sum_of_at_eq
    (F : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) (x₀ : M)
    (u c : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯)
    (hx : (α - ∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))).val x₀ = 0) :
    F α x₀ = ∑ i, u i x₀ * F (mextDerivₗ I 0 (SmoothForm.ofFunction (c i))) x₀ := by
  have hF0 := oneFormLinearMap_apply_eq_zero_of_at_eq_zero F _ x₀ hx
  rw [F.map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hF0
  rw [hF0]
  simp only [map_sum, LinearMap.map_smul, smul_eq_mul, ContMDiffMap.coe_sum,
    ContMDiffMap.coe_mul, Finset.sum_apply, Pi.mul_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma schoutenJacobiator_skew_right (hΛ : Λ.IsAlternatingBiderivation)
    (f g₁ g₂ : C^∞⟮I, M; ℝ⟯) :
    hΛ.schoutenJacobiator f g₂ g₁ = -hΛ.schoutenJacobiator f g₁ g₂ := by
  ext x
  simp only [IsAlternatingBiderivation.schoutenJacobiator_apply, ContMDiffMap.coe_add,
    ContMDiffMap.coe_neg, Pi.add_apply, Pi.neg_apply]
  rw [hΛ.skew g₂ g₁, hΛ.skew g₁ g₂, hΛ.skew g₂ f, map_neg, map_neg, map_neg]
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply]
  rw [hΛ.skew g₁ f, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
  ring

private lemma evalVectorField_schoutenDefect_self_right
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField β (hΛ.schoutenDefect α β) = 0 := by
  ext x₀
  obtain ⟨u, c, -, huc⟩ := exists_local_coframe_expansion_at α x₀
  obtain ⟨v, g, -, hvg⟩ := exists_local_coframe_expansion_at β x₀
  have hα0 : (α - ∑ i, u i • mextDerivₗ I 0 (SmoothForm.ofFunction (c i))).val x₀ = 0 := by
    simp only [Submodule.coe_sub, Pi.sub_apply, huc.self_of_nhds, sub_self]
  have hβ0 : (β - ∑ j, v j • mextDerivₗ I 0 (SmoothForm.ofFunction (g j))).val x₀ = 0 := by
    simp only [Submodule.coe_sub, Pi.sub_apply, hvg.self_of_nhds, sub_self]
  let d (f : C^∞⟮I, M; ℝ⟯) : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  let F₁ (η γ : SmoothForm I M ℝ 1) :
      SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
    { toFun := fun ξ ↦ SmoothForm.evalVectorField γ (hΛ.schoutenDefect ξ η)
      map_add' := fun _ _ ↦ by
        rw [hΛ.schoutenDefect_add_left, SmoothForm.evalVectorField_add_right]
      map_smul' := fun f ξ ↦ by
        rw [hΛ.schoutenDefect_smul_left, SmoothForm.evalVectorField_smul_contMDiffMap_right]; rfl }
  let F₂ (ξ γ : SmoothForm I M ℝ 1) :
      SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
    { toFun := fun η ↦ SmoothForm.evalVectorField γ (hΛ.schoutenDefect ξ η)
      map_add' := fun _ _ ↦ by
        rw [hΛ.schoutenDefect_add_right, SmoothForm.evalVectorField_add_right]
      map_smul' := fun f η ↦ by
        rw [hΛ.schoutenDefect_smul_right, SmoothForm.evalVectorField_smul_contMDiffMap_right]; rfl }
  let F₃ (ξ η : SmoothForm I M ℝ 1) :
      SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ :=
    { toFun := fun γ ↦ SmoothForm.evalVectorField γ (hΛ.schoutenDefect ξ η)
      map_add' := fun _ _ ↦ SmoothForm.evalVectorField_add_left _ _ _
      map_smul' := fun _ _ ↦ SmoothForm.evalVectorField_smul_contMDiffMap_left _ _ _ }
  have hα := oneFormLinearMap_apply_eq_sum_of_at_eq (F₁ β β) α x₀ u c hα0
  change (F₁ β β α) x₀ = 0
  change F₁ β β α x₀ = ∑ i, u i x₀ * F₁ β β (d (c i)) x₀ at hα
  rw [hα]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hβ1 : F₁ β β (d (c i)) x₀ = ∑ j, v j x₀ * F₂ (d (c i)) β (d (g j)) x₀ :=
    oneFormLinearMap_apply_eq_sum_of_at_eq (F₂ (d (c i)) β) β x₀ v g hβ0
  have hβ2 (j : Fin (Module.finrank ℝ E)) : F₂ (d (c i)) β (d (g j)) x₀ =
      ∑ k, v k x₀ * hΛ.schoutenJacobiator (c i) (g j) (g k) x₀ := by
    have hs := oneFormLinearMap_apply_eq_sum_of_at_eq (F₃ (d (c i)) (d (g j))) β x₀ v g hβ0
    refine hs.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    congr 1
    exact congrArg (· x₀) (hΛ.evalVectorField_schoutenDefect_mextDeriv_ofFunction (c i) (g j) (g k))
  let S : ℝ := ∑ j, v j x₀ * ∑ k, v k x₀ * hΛ.schoutenJacobiator (c i) (g j) (g k) x₀
  have hS : S = -S := by
    calc
      S = ∑ j, ∑ k, v j x₀ * (v k x₀ * hΛ.schoutenJacobiator (c i) (g j) (g k) x₀) := by
        simp only [S, Finset.mul_sum]
      _ = ∑ k, ∑ j, v j x₀ * (v k x₀ * hΛ.schoutenJacobiator (c i) (g j) (g k) x₀) :=
        Finset.sum_comm
      _ = ∑ k, ∑ j, -(v k x₀ * (v j x₀ * hΛ.schoutenJacobiator (c i) (g k) (g j) x₀)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hk := congrArg (· x₀) (schoutenJacobiator_skew_right hΛ (c i) (g k) (g j))
        simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hk
        rw [hk]; ring
      _ = -S := by
        simp only [S, Finset.sum_neg_distrib, Finset.mul_sum]
  have hS0 : S = 0 := by linarith
  have hF1 : F₁ β β (d (c i)) x₀ = S := by
    rw [hβ1]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (v j x₀ * ·) (hβ2 j)
  rw [hF1, hS0, mul_zero]

private lemma evalVectorField_schoutenDefect_self_left
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField α (hΛ.schoutenDefect α β) = 0 := by
  rw [← neg_neg (hΛ.schoutenDefect α β), ← hΛ.schoutenDefect_skew α β,
    SmoothForm.evalVectorField_neg_right, evalVectorField_schoutenDefect_self_right, neg_zero]

/-- The Schouten–Nijenhuis trivector `½[Λ, Λ]` of any alternating biderivation `Λ`, defined as
a `C^∞⟮I, M; ℝ⟯`-trilinear alternating map on smooth one-forms via the Schouten–Koszul identity
`½[Λ, Λ](α, β, γ) = γ([Λ♯ α, Λ♯ β] - Λ♯ [α, β]_K)`. -/
def IsAlternatingBiderivation.schoutenBivector (hΛ : Λ.IsAlternatingBiderivation) :
    (SmoothForm I M ℝ 1) [⋀^Fin 3]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun v := SmoothForm.evalVectorField (v 2) (hΛ.schoutenDefect (v 0) (v 1))
  map_update_add' v i α₁ α₂ := by
    fin_cases i
    · have h1 : Function.update v 0 (α₁ + α₂) 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2 : Function.update v 0 (α₁ + α₂) 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1a : Function.update v 0 α₁ 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2a : Function.update v 0 α₁ 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1b : Function.update v 0 α₂ 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2b : Function.update v 0 α₂ 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      dsimp only [Fin.zero_eta, Fin.isValue]
      rw [Function.update_self, h1, h2, h1a, h2a, h1b, h2b, Function.update_self,
        Function.update_self, hΛ.schoutenDefect_add_left, SmoothForm.evalVectorField_add_right]
    · have h0 : Function.update v 1 (α₁ + α₂) 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2 : Function.update v 1 (α₁ + α₂) 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h0a : Function.update v 1 α₁ 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2a : Function.update v 1 α₁ 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h0b : Function.update v 1 α₂ 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2b : Function.update v 1 α₂ 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      dsimp only [Fin.mk_one, Fin.isValue]
      rw [Function.update_self, h0, h2, h0a, h2a, h0b, h2b, Function.update_self,
        Function.update_self, hΛ.schoutenDefect_add_right, SmoothForm.evalVectorField_add_right]
    · have h0 : Function.update v 2 (α₁ + α₂) 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1 : Function.update v 2 (α₁ + α₂) 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h0a : Function.update v 2 α₁ 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1a : Function.update v 2 α₁ 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h0b : Function.update v 2 α₂ 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1b : Function.update v 2 α₂ 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      dsimp only [Fin.reduceFinMk, Fin.isValue]
      rw [Function.update_self, h0, h1, h0a, h1a, h0b, h1b, Function.update_self,
        Function.update_self, SmoothForm.evalVectorField_add_left]
  map_update_smul' v i f α := by
    fin_cases i
    · have h1 : Function.update v 0 (f • α) 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2 : Function.update v 0 (f • α) 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1a : Function.update v 0 α 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2a : Function.update v 0 α 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      dsimp only [Fin.zero_eta, Fin.isValue]
      rw [Function.update_self, h1, h2, h1a, h2a, Function.update_self,
        hΛ.schoutenDefect_smul_left, SmoothForm.evalVectorField_smul_contMDiffMap_right]; rfl
    · have h0 : Function.update v 1 (f • α) 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2 : Function.update v 1 (f • α) 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h0a : Function.update v 1 α 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h2a : Function.update v 1 α 2 = v 2 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      dsimp only [Fin.mk_one, Fin.isValue]
      rw [Function.update_self, h0, h2, h0a, h2a, Function.update_self,
        hΛ.schoutenDefect_smul_right, SmoothForm.evalVectorField_smul_contMDiffMap_right]; rfl
    · have h0 : Function.update v 2 (f • α) 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1 : Function.update v 2 (f • α) 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h0a : Function.update v 2 α 0 = v 0 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      have h1a : Function.update v 2 α 1 = v 1 :=
        Function.update_of_ne (by intro h; cases Fin.mk.inj h) _ _
      dsimp only [Fin.reduceFinMk, Fin.isValue]
      rw [Function.update_self, h0, h1, h0a, h1a, Function.update_self,
        SmoothForm.evalVectorField_smul_contMDiffMap_left]; rfl
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] at hv hij
    · exact absurd rfl hij
    · rw [hv, hΛ.schoutenDefect_self, SmoothForm.evalVectorField_zero_right]
    · rw [hv, evalVectorField_schoutenDefect_self_left]
    · rw [← hv, hΛ.schoutenDefect_self, SmoothForm.evalVectorField_zero_right]
    · exact absurd rfl hij
    · rw [hv, evalVectorField_schoutenDefect_self_right]
    · rw [← hv, evalVectorField_schoutenDefect_self_left]
    · rw [← hv, evalVectorField_schoutenDefect_self_right]
    · exact absurd rfl hij

/-- Evaluation formula `hΛ.schoutenBivector ![α, β, γ] = γ([Λ♯ α, Λ♯ β] - Λ♯ [α, β]_K)`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.schoutenBivector_apply
    (hΛ : Λ.IsAlternatingBiderivation) (α β γ : SmoothForm I M ℝ 1) :
    hΛ.schoutenBivector ![α, β, γ] = SmoothForm.evalVectorField γ (hΛ.schoutenDefect α β) := by
  rfl

/-- Vector-tuple evaluation formula for `hΛ.schoutenBivector`. -/
theorem IsAlternatingBiderivation.schoutenBivector_apply_vec
    (hΛ : Λ.IsAlternatingBiderivation) (v : Fin 3 → SmoothForm I M ℝ 1) :
    hΛ.schoutenBivector v = SmoothForm.evalVectorField (v 2) (hΛ.schoutenDefect (v 0) (v 1)) := by
  rfl

/-- On exact one-forms, `hΛ.schoutenBivector ![df, dg, dh]` equals `hΛ.schoutenJacobiator f g h`. -/
@[grind =] theorem IsAlternatingBiderivation.schoutenBivector_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f g h : C^∞⟮I, M; ℝ⟯) :
    hΛ.schoutenBivector ![mextDerivₗ I 0 (SmoothForm.ofFunction f),
      mextDerivₗ I 0 (SmoothForm.ofFunction g), mextDerivₗ I 0 (SmoothForm.ofFunction h)] =
      hΛ.schoutenJacobiator f g h :=
  hΛ.evalVectorField_schoutenDefect_mextDeriv_ofFunction f g h

omit [BoundarylessManifold I M] in
private lemma smoothVectorField_eq_of_forall_evalVectorField_eq
    {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (h : ∀ γ : SmoothForm I M ℝ 1,
      SmoothForm.evalVectorField γ X = SmoothForm.evalVectorField γ Y) :
    X = Y := by
  ext x
  let b := Module.finBasis ℝ (TangentSpace I x)
  apply b.repr.injective
  ext i
  obtain ⟨s, hs⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) ∞ x (b.coord i).toContinuousLinearMap
  rw [ContMDiffSection.evalLinearMap_apply] at hs
  let γ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm s
  have hγ := congrArg (· x) (h γ)
  rw [SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    LinearEquiv.apply_symm_apply, hs] at hγ
  simpa only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
    b.coord_apply] using hγ

private lemma evalVectorField_oneFormField_interior_three
    (hΛ : Λ.IsAlternatingBiderivation) (H : SmoothForm I M ℝ 3)
    (α β γ : SmoothForm I M ℝ 1) :
    SmoothForm.evalVectorField γ
      (hΛ.oneFormField ((H.interior (hΛ.oneFormField α)).interior (hΛ.oneFormField β))) =
      hΛ.sharpForm 3 H ![α, β, γ] := by
  ext x
  rw [SmoothForm.evalVectorField_apply, hΛ.oneFormField_apply, hΛ.sharpAt_skew,
    ← hΛ.oneFormField_apply, ← SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply,
    SmoothForm.interior_apply, hΛ.sharpForm_apply]
  have hvec : Matrix.vecCons (hΛ.oneFormField α x)
      (Matrix.vecCons (hΛ.oneFormField β x) ![hΛ.oneFormField γ x]) =
      ![hΛ.oneFormField α x, hΛ.oneFormField β x, hΛ.oneFormField γ x] := by
    ext i; fin_cases i <;> rfl
  have hvec' : (fun i : Fin 3 ↦ hΛ.oneFormField (![α, β, γ] i) x) =
      ![hΛ.oneFormField α x, hΛ.oneFormField β x, hΛ.oneFormField γ x] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, hvec']; ring

/-- Twisted-Poisson condition `½[Λ, Λ] = Λ♯(H)` holds iff the Schouten–Koszul defect equals
`Λ♯(i_{Λ♯ β} i_{Λ♯ α} H)` for all smooth one-forms `α, β`. -/
theorem IsAlternatingBiderivation.schoutenBivector_eq_sharpForm_iff
    (hΛ : Λ.IsAlternatingBiderivation) (H : SmoothForm I M ℝ 3) :
    hΛ.schoutenBivector = hΛ.sharpForm 3 H ↔ ∀ α β : SmoothForm I M ℝ 1,
      hΛ.schoutenDefect α β =
        hΛ.oneFormField ((H.interior (hΛ.oneFormField α)).interior (hΛ.oneFormField β)) := by
  constructor
  · intro h α β
    refine smoothVectorField_eq_of_forall_evalVectorField_eq fun γ ↦ ?_
    calc
      SmoothForm.evalVectorField γ (hΛ.schoutenDefect α β) = hΛ.schoutenBivector ![α, β, γ] := rfl
      _ = hΛ.sharpForm 3 H ![α, β, γ] := congrArg (· ![α, β, γ]) h
      _ = SmoothForm.evalVectorField γ
          (hΛ.oneFormField ((H.interior (hΛ.oneFormField α)).interior
            (hΛ.oneFormField β))) :=
        (evalVectorField_oneFormField_interior_three hΛ H α β γ).symm
  · intro h
    ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, hΛ.schoutenBivector_apply, h (v 0) (v 1),
      evalVectorField_oneFormField_interior_three]

end BivectorKoszul

/-! ### Conformal rescaling of alternating biderivations -/

section AlgebraicSmul

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Conformal rescaling `f • Λ` of a bilinear map `Λ : A →ₗ[R] A →ₗ[R] A` by `f : A`,
given by `(f • Λ)(g, h) = f * Λ(g, h)`. -/
def smulBiderivation (f : A) (Λ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A where
  toFun g := f • Λ g
  map_add' _ _ := by
    ext h; simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_add]
  map_smul' c g := by
    ext h
    change f * (Λ (c • g) h) = c • (f * Λ g h)
    rw [Λ.map_smul, LinearMap.smul_apply, Algebra.smul_def, Algebra.smul_def]
    ring

/-- Evaluation formula `smulBiderivation f Λ g h = f * Λ g h`. -/
@[simp, grind =] theorem smulBiderivation_apply (f : A) (Λ : A →ₗ[R] A →ₗ[R] A) (g h : A) :
    smulBiderivation f Λ g h = f * Λ g h := by rfl

/-- Rescaling an alternating `R`-biderivation by `f : A` yields an alternating `R`-biderivation. -/
theorem isAlternatingBiderivation_smulBiderivation
    {Λ : A →ₗ[R] A →ₗ[R] A} (hΛ : Λ.IsAlternatingBiderivation) (f : A) :
    (smulBiderivation f Λ).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun g ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · rw [smulBiderivation_apply, hΛ.apply_self, mul_zero]
  · simp only [smulBiderivation_apply, hΛ.leibniz_right]; ring

end AlgebraicSmul

section ConformalBivector

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Pointwise sharp map of `f • Λ` satisfies `(f • Λ)♯_x = f(x) • Λ♯_x`. -/
theorem IsAlternatingBiderivation.sharpAt_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).sharpAt x = f x • hΛ.sharpAt x := by
  symm
  refine (isAlternatingBiderivation_smulBiderivation hΛ f).eq_sharpAt_of_mvfderiv x _ fun g ↦ ?_
  apply tangentToPointDerivation_injective (I := I) x
  ext (h : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, smul_apply, map_smul,
    smul_eq_mul, hΛ.sharpAt_mvfderiv, Derivation.mvfderiv_vectorField,
    Derivation.mvfderiv_vectorField, IsAlternatingBiderivation.rightDerivation_apply,
    IsAlternatingBiderivation.rightDerivation_apply, smulBiderivation_apply]
  rfl

/-- One-form anchor of `f • Λ` satisfies `(f • Λ)♯(α) = f • Λ♯(α)`. -/
theorem IsAlternatingBiderivation.oneFormField_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).oneFormField α = f • hΛ.oneFormField α := by
  ext x
  rw [oneFormField_apply, sharpAt_smulBiderivation, smul_apply,
    ContMDiffSection.smul_apply, oneFormField_apply]

/-- One-form pairing of `f • Λ` satisfies `(f • Λ)(α, β) = f * Λ(α, β)`. -/
theorem IsAlternatingBiderivation.oneFormPairing_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).oneFormPairing α β =
      f * hΛ.oneFormPairing α β := by
  ext x
  rw [oneFormPairing_apply, oneFormField_smulBiderivation, ContMDiffSection.smul_apply,
    map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, oneFormPairing_apply]

/-- Contraction of `f • Λ` on `k`-forms scales by `f ^ k`. -/
theorem IsAlternatingBiderivation.sharpForm_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) (ψ : SmoothForm I M ℝ k) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).sharpForm k ψ = f ^ k • hΛ.sharpForm k ψ := by
  ext v x
  rw [sharpForm_apply]
  change _ = (f ^ k • (hΛ.sharpForm k ψ v)) x
  rw [smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, sharpForm_apply]
  simp only [hΛ.oneFormField_smulBiderivation, ContMDiffSection.smul_apply]
  have hmult : (ψ.val x) (fun i ↦ f x • hΛ.oneFormField (v i) x) =
      f x ^ k * (ψ.val x) (fun i ↦ hΛ.oneFormField (v i) x) := by
    rw [(ψ.val x).map_smul_univ (fun _ ↦ f x), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hmult, ContMDiffMap.coe_pow, Pi.pow_apply]; ring

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma mextDerivₗ_zero_ofFunction_mul (f g : C^∞⟮I, M; ℝ⟯) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (f * g)) =
      f • mextDerivₗ I 0 (SmoothForm.ofFunction g) +
        g • mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  apply SmoothForm.degreeOneEquiv.injective
  ext x v
  rw [map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  change mvfderiv I (⇑f * ⇑g) x v = _
  rw [mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
    (g.contMDiff.mdifferentiableAt (by simp)), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma interior_eq_ofFunction_evalVectorField (α : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    α.interior X = SmoothForm.ofFunction (SmoothForm.evalVectorField α X) := by
  ext x v
  have hv : v = 0 := Subsingleton.elim _ _
  have hvec : Matrix.vecCons (X x) v = ![X x] := funext fun i ↦ by fin_cases i; rfl
  rw [SmoothForm.interior_apply, hvec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← SmoothForm.evalVectorField_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

/-- Koszul bracket of `f • Λ`: `[α, β]_{f Λ} = f • [α, β]_K + Λ(α, β) • df`. -/
theorem IsAlternatingBiderivation.oneFormKoszulBracket_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).oneFormKoszulBracket α β =
      f • hΛ.oneFormKoszulBracket α β +
        hΛ.oneFormPairing α β • mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  have hL := isAlternatingBiderivation_smulBiderivation hΛ f
  rw [hL.oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    hΛ.oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    hΛ.oneFormField_smulBiderivation, hΛ.oneFormField_smulBiderivation,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add, SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    SmoothForm.interior_smul_contMDiffMap_field, SmoothForm.interior_smul_contMDiffMap_field,
    SmoothForm.interior_smul_contMDiffMap_field, interior_eq_ofFunction_evalVectorField β,
    show SmoothForm.evalVectorField β (hΛ.oneFormField α) = hΛ.oneFormPairing α β from rfl,
    show f • SmoothForm.ofFunction (hΛ.oneFormPairing α β) =
      SmoothForm.ofFunction (f * hΛ.oneFormPairing α β) from by
      ext x v; simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply],
    mextDerivₗ_zero_ofFunction_mul, smul_sub, smul_add]
  abel

/-- For a Casimir function `f` (`Λ♯(df) = 0`), the Schouten defect of `f • Λ` scales by `f * f`. -/
theorem IsAlternatingBiderivation.schoutenDefect_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) {f : C^∞⟮I, M; ℝ⟯}
    (hf : hΛ.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0)
    (α β : SmoothForm I M ℝ 1) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).schoutenDefect α β =
      (f * f) • hΛ.schoutenDefect α β := by
  have hderiv (γ : SmoothForm I M ℝ 1) :
      derivationEquivSmoothVectorField.symm (hΛ.oneFormField γ) f = 0 := by
    ext x
    rw [ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply,
      ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hΛ.oneFormField_apply, hΛ.sharpAt_skew,
      ← hΛ.oneFormField_apply, hf, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, neg_zero]
    rfl
  have hderiv' (γ : SmoothForm I M ℝ 1) :
      (LieAlgebroid.tangent I M).anchorDeriv (f • hΛ.oneFormField γ) f = 0 := by
    rw [LieAlgebroid.anchorDeriv_smul_left, tangent_anchorDeriv_eq, hderiv, mul_zero]
  have hbr_skew (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (LieAlgebroid.tangent I M).bracket X Y = -(LieAlgebroid.tangent I M).bracket Y X := by
    ext x
    rw [LieAlgebroid.tangent_bracket_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      LieAlgebroid.tangent_bracket_apply, mlieBracket_swap, Pi.neg_apply]
  have hbr_left (g : C^∞⟮I, M; ℝ⟯) (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (LieAlgebroid.tangent I M).bracket (g • X) Y =
        g • (LieAlgebroid.tangent I M).bracket X Y -
          (LieAlgebroid.tangent I M).anchorDeriv Y g • X := by
    rw [hbr_skew (g • X) Y, (LieAlgebroid.tangent I M).bracket_smul_right, hbr_skew Y X,
      smul_neg, neg_add_rev, neg_neg, sub_eq_neg_add]
  have hL := isAlternatingBiderivation_smulBiderivation hΛ f
  rw [hL.schoutenDefect_def, hΛ.schoutenDefect_def, hΛ.oneFormField_smulBiderivation,
    hΛ.oneFormField_smulBiderivation, hΛ.oneFormKoszulBracket_smulBiderivation,
    hL.oneFormField.map_add, hL.oneFormField.map_smul, hL.oneFormField.map_smul,
    hΛ.oneFormField_smulBiderivation, hΛ.oneFormField_smulBiderivation, smul_smul, hf, smul_zero,
    smul_zero, add_zero, hbr_left, (LieAlgebroid.tangent I M).bracket_smul_right,
    tangent_anchorDeriv_eq, hderiv, zero_smul, add_zero, hderiv', zero_smul, sub_zero,
    smul_smul, smul_sub]

/-- For a Casimir function `f` (`Λ♯(df) = 0`), `½[f • Λ, f • Λ] = (f * f) • ½[Λ, Λ]`. -/
theorem IsAlternatingBiderivation.schoutenBivector_smulBiderivation
    (hΛ : Λ.IsAlternatingBiderivation) {f : C^∞⟮I, M; ℝ⟯}
    (hf : hΛ.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0) :
    (isAlternatingBiderivation_smulBiderivation hΛ f).schoutenBivector =
      (f * f) • hΛ.schoutenBivector := by
  ext v x
  rw [schoutenBivector_apply_vec, hΛ.schoutenDefect_smulBiderivation hf,
    SmoothForm.evalVectorField_smul_contMDiffMap_right]
  change _ = ((f * f) • (hΛ.schoutenBivector v)) x
  simp only [smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, schoutenBivector_apply_vec]

end ConformalBivector

end LinearMap
