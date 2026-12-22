module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import PaperLib.RingTheory.Poisson.Module.Basic
public import PaperLib.RingTheory.Poisson.Module.Cotangent
public import PaperLib.RingTheory.Poisson.Module.Huebschmann

/-!
# Koszul Bracket on Smooth One-Forms and the Cotangent Lie Algebroid

Building on `PaperLib.Geometry.Manifold.PoissonManifold.Basic` and
`PaperLib.Geometry.Manifold.CartanCalculus`, this module constructs the smooth Koszul bracket
on `SmoothForm I M ℝ 1`, compares it with the algebraic Kähler Koszul bracket, and builds the
cotangent Lie algebroid `T^*_π M` of a Poisson manifold `(M, B)`:

1. **One-form anchor and bivector pairing**: `LinearMap.IsPoissonBracket.oneFormField` and
   `LinearMap.IsPoissonBracket.oneFormPairing`.
2. **Smooth Koszul bracket and Kähler–de Rham comparison**:
   `LinearMap.IsPoissonBracket.oneFormKoszulBracket`, Cartan's simplification
   `L_{π♯(α)} β - ι_{π♯(β)} dα`, compatibility with `SmoothForm.kaehlerToSmoothOneForm`
   (`LinearMap.IsPoissonBracket.kaehlerToSmoothOneForm_koszulBracket`), and the Jacobi identity on
   all smooth one-forms (`LinearMap.IsPoissonBracket.oneFormKoszulBracket_jacobi`).
3. **Cotangent Lie algebroid**: `LinearMap.IsPoissonBracket.cotangentLieAlgebroid` and
   anchor-bracket compatibility `LinearMap.IsPoissonBracket.oneFormField_oneFormKoszulBracket`.

## Main declarations

- `LinearMap.IsPoissonBracket.oneFormField`, `LinearMap.IsPoissonBracket.oneFormPairing`.
- `LinearMap.IsPoissonBracket.oneFormKoszulBracket`,
  `LinearMap.IsPoissonBracket.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior`,
  `LinearMap.IsPoissonBracket.kaehlerToSmoothOneForm_koszulBracket`,
  `LinearMap.IsPoissonBracket.oneFormKoszulBracket_jacobi`,
  `LinearMap.IsPoissonBracket.oneFormKoszulBracket_leibniz_lie`.
- `LinearMap.IsPoissonBracket.cotangentLieAlgebroid`,
  `LinearMap.IsPoissonBracket.oneFormField_oneFormKoszulBracket`.
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Local Kähler approximation and Koszul bracket on smooth one-forms -/

namespace LinearMap

section LocalCoframeHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private lemma exists_kaehler_eventuallyEq_smoothOneForm (α : SmoothForm I M ℝ 1) (x₀ : M) :
    ∃ η : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ], ∀ᶠ y in 𝓝 x₀, (SmoothForm.kaehlerToSmoothOneForm η).val y =
        α.val y := by
  obtain ⟨u, c, huc⟩ := exists_local_coframe_expansion (SmoothForm.degreeOneEquiv α)
    (SmoothForm.degreeOneEquiv α).contMDiff x₀
  refine ⟨∑ i, u i • KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ (c i), ?_⟩
  filter_upwards [huc] with y hy
  ext vec
  have hvec : vec = ![vec 0] := funext fun j ↦ by fin_cases j; rfl
  rw [hvec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, hy, map_sum, map_sum,
    ← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
      (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y, map_sum]
  simp only [ContMDiffSection.evalLinearMap_apply, LinearMap.map_smul,
    SmoothForm.kaehlerToSmoothOneForm_D, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

end LocalCoframeHelpers

section KoszulAndAlgebroid
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- `C^∞⟮I, M; ℝ⟯`-linear map sending `α : SmoothForm I M ℝ 1` to the vector field `π♯(α)`. -/
noncomputable def IsPoissonBracket.oneFormField (hB : B.IsPoissonBracket) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun α := ⟨fun x ↦ hB.sharpSection x (SmoothForm.degreeOneEquiv α x),
    hB.sharpSection.contMDiff.clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff⟩
  map_add' _ _ := by ext x; simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply]; rfl
  map_smul' _ _ := by
    ext x; simp only [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
      map_smul, RingHom.id_apply]; rfl

/-- Pointwise evaluation formula `hB.oneFormField α x = π♯_x(α_x)`. -/
@[simp, grind =] theorem IsPoissonBracket.oneFormField_apply (hB : B.IsPoissonBracket)
    (α : SmoothForm I M ℝ 1) (x : M) :
    hB.oneFormField α x = hB.sharpAt x (SmoothForm.degreeOneEquiv α x) :=
  hB.sharpSection_apply x (SmoothForm.degreeOneEquiv α x)

/-- Applying `hB.oneFormField` to an exact one-form `df` yields the Hamiltonian vector field
`X_f`. -/
@[simp, grind =] theorem IsPoissonBracket.oneFormField_mextDeriv_ofFunction
    (hB : B.IsPoissonBracket) (f : C^∞⟮I, M; ℝ⟯) :
    hB.oneFormField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = hB.hamiltonianVectorField f := by
  ext x; rw [oneFormField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, sharpAt_mvfderiv]

/-- `C^∞⟮I, M; ℝ⟯`-bilinear pairing `π(α, β)` of one-forms sending `x` to `β_x(π♯_x(α_x))`. -/
noncomputable def IsPoissonBracket.oneFormPairing (hB : B.IsPoissonBracket) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ where
  toFun α :=
    { toFun := fun β ↦ SmoothForm.evalVectorField β (hB.oneFormField α)
      map_add' := fun β₁ β₂ ↦ SmoothForm.evalVectorField_add_left β₁ β₂ (hB.oneFormField α)
      map_smul' := fun f β ↦ SmoothForm.evalVectorField_smul_contMDiffMap_left f β _ }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      SmoothForm.evalVectorField_add_right]
  map_smul' f α := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.map_smul, SmoothForm.evalVectorField_smul_contMDiffMap_right, smul_eq_mul]

/-- Pointwise evaluation formula `hB.oneFormPairing α β x = β_x(π♯(α)_x)`. -/
@[simp, grind =] theorem IsPoissonBracket.oneFormPairing_apply (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) (x : M) :
    hB.oneFormPairing α β x = SmoothForm.degreeOneEquiv β x (hB.oneFormField α x) :=
  SmoothForm.evalVectorField_apply β (hB.oneFormField α) x

/-- Pointwise agreement of `oneFormPairing` with `bivectorAt`. -/
theorem IsPoissonBracket.oneFormPairing_eq_bivectorAt (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) (x : M) : hB.oneFormPairing α β x =
      hB.bivectorAt x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x) := by
  rw [oneFormPairing_apply, bivectorAt_apply, oneFormField_apply]

/-- Skew-symmetry `π(α, β) = -π(β, α)` of `IsPoissonBracket.oneFormPairing`. -/
theorem IsPoissonBracket.oneFormPairing_skew (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) : hB.oneFormPairing α β = -hB.oneFormPairing β α :=
  ContMDiffMap.ext fun x ↦ by
    rw [oneFormPairing_apply, oneFormField_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
      oneFormPairing_apply, oneFormField_apply, hB.sharpAt_skew]

/-- Diagonal vanishing `π(α, α) = 0` of `IsPoissonBracket.oneFormPairing`. -/
@[simp] theorem IsPoissonBracket.oneFormPairing_self (hB : B.IsPoissonBracket)
    (α : SmoothForm I M ℝ 1) : hB.oneFormPairing α α = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [oneFormPairing_apply, oneFormField_apply, hB.apply_sharpAt_self]; rfl

/-- Pairing exact differentials `df` and `dg` via `hB.oneFormPairing` recovers `B f g`. -/
@[simp, grind =] theorem IsPoissonBracket.oneFormPairing_mextDeriv_ofFunction
    (hB : B.IsPoissonBracket) (f g : C^∞⟮I, M; ℝ⟯) :
    hB.oneFormPairing (mextDerivₗ I 0 (SmoothForm.ofFunction f))
      (mextDerivₗ I 0 (SmoothForm.ofFunction g)) = B f g := by
  ext x; rw [oneFormPairing_eq_bivectorAt, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, bivectorAt_mvfderiv]

/-- Smooth Koszul bracket `[α, β]_π = L_{π♯(α)} β - L_{π♯(β)} α - d(π(α, β))` on one-forms. -/
noncomputable def IsPoissonBracket.oneFormKoszulBracket (hB : B.IsPoissonBracket) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 where
  toFun α :=
    { toFun := fun β ↦ SmoothForm.lieDeriv (hB.oneFormField α) β -
        SmoothForm.lieDeriv (hB.oneFormField β) α -
        mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hB.oneFormPairing α β))
      map_add' := fun β₁ β₂ ↦ by simp only [map_add, SmoothForm.lieDeriv_add_field]; abel
      map_smul' := fun c β ↦ by
        simp only [LinearMap.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, map_smul,
          RingHom.id_apply, smul_sub] }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      SmoothForm.lieDeriv_add_field]; abel
  map_smul' c α := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, map_smul, smul_sub]

/-- Underlying rough-form expansion of `IsPoissonBracket.oneFormKoszulBracket`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_def (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) : (hB.oneFormKoszulBracket α β).val =
      mlieDerivForm (hB.oneFormField α) β.val - mlieDerivForm (hB.oneFormField β) α.val -
        mextDeriv (RoughForm.ofFunction I (hB.oneFormPairing α β)) := by
  change (SmoothForm.lieDeriv (hB.oneFormField α) β -
      SmoothForm.lieDeriv (hB.oneFormField β) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hB.oneFormPairing α β))).val = _
  rw [Submodule.coe_sub, Submodule.coe_sub, SmoothForm.coe_lieDeriv, SmoothForm.coe_lieDeriv,
    mextDerivₗ_apply, SmoothForm.ofFunctionLinearMap_apply, SmoothForm.coe_ofFunction]

private lemma oneFormKoszulBracket_eq_lieDeriv_sub_interior (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) : hB.oneFormKoszulBracket α β =
      SmoothForm.lieDeriv (hB.oneFormField α) β -
        (mextDerivₗ I 1 α).interior (hB.oneFormField β) := by
  have hint : α.interior (hB.oneFormField β) =
      -SmoothForm.ofFunctionLinearMap (hB.oneFormPairing α β) := by
    ext x v
    have h0 : Matrix.vecCons (hB.oneFormField β x) v = ![hB.oneFormField β x] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [SmoothForm.interior_apply, h0, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      ← hB.oneFormPairing_apply, hB.oneFormPairing_skew β α, ContMDiffMap.coe_neg, Pi.neg_apply,
      SmoothForm.neg_toRoughForm, Pi.neg_apply, neg_apply, SmoothForm.ofFunctionLinearMap_apply,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  change SmoothForm.lieDeriv (hB.oneFormField α) β -
      SmoothForm.lieDeriv (hB.oneFormField β) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hB.oneFormPairing α β)) = _
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add (hB.oneFormField β) α, hint, map_neg]; abel

/-- **Cartan simplification**: `[α, β]_π = L_{π♯(α)} β - ι_{π♯(β)} dα` as rough one-forms on `M`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior
    (hB : B.IsPoissonBracket) (α β : SmoothForm I M ℝ 1) : (hB.oneFormKoszulBracket α β).val =
      mlieDerivForm (hB.oneFormField α) β.val -
        (mextDeriv α.val).interior (hB.oneFormField β) := by
  simpa only [Submodule.coe_sub, SmoothForm.coe_lieDeriv, SmoothForm.coe_interior,
    mextDerivₗ_apply] using
    congrArg Subtype.val (oneFormKoszulBracket_eq_lieDeriv_sub_interior hB α β)

/-- Pointwise Cartan formula for `[α, β]_π` evaluated on a tangent vector `v`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_apply (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    (hB.oneFormKoszulBracket α β).val x ![v] = mlieDerivForm (hB.oneFormField α) β.val x ![v] -
        mextDeriv α.val x ![hB.oneFormField β x, v] := by
  rw [hB.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior, Pi.sub_apply,
    sub_apply, RoughForm.interior_apply]

/-- Alternating property `[α, α]_π = 0` of `IsPoissonBracket.oneFormKoszulBracket`. -/
@[simp] theorem IsPoissonBracket.oneFormKoszulBracket_self (hB : B.IsPoissonBracket)
    (α : SmoothForm I M ℝ 1) : hB.oneFormKoszulBracket α α = 0 := by
  change SmoothForm.lieDeriv (hB.oneFormField α) α -
      SmoothForm.lieDeriv (hB.oneFormField α) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hB.oneFormPairing α α)) = 0
  rw [sub_self, hB.oneFormPairing_self, map_zero, map_zero, sub_zero]

/-- Skew-symmetry `[α, β]_π = -[β, α]_π` of `IsPoissonBracket.oneFormKoszulBracket`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_skew (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) : hB.oneFormKoszulBracket α β = -hB.oneFormKoszulBracket β α := by
  change SmoothForm.lieDeriv (hB.oneFormField α) β -
      SmoothForm.lieDeriv (hB.oneFormField β) α -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hB.oneFormPairing α β)) =
    -(SmoothForm.lieDeriv (hB.oneFormField β) α -
      SmoothForm.lieDeriv (hB.oneFormField α) β -
      mextDerivₗ I 0 (SmoothForm.ofFunctionLinearMap (hB.oneFormPairing β α)))
  rw [hB.oneFormPairing_skew α β, map_neg, map_neg]; abel

/-- On exact differentials, `[d f, d g]_π = d (B f g)`. -/
@[simp, grind =] theorem IsPoissonBracket.oneFormKoszulBracket_mextDeriv_ofFunction
    (hB : B.IsPoissonBracket) (f g : C^∞⟮I, M; ℝ⟯) :
    hB.oneFormKoszulBracket (mextDerivₗ I 0 (SmoothForm.ofFunction f))
      (mextDerivₗ I 0 (SmoothForm.ofFunction g)) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (B f g)) := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction f)
  rw [oneFormKoszulBracket_eq_lieDeriv_sub_interior, oneFormField_mextDeriv_ofFunction,
    oneFormField_mextDeriv_ofFunction,
    SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ (SmoothForm.isClosed_mextDerivₗ _),
    hd2, SmoothForm.interior_zero, sub_zero]
  congr 1; ext x v
  have h0 : Matrix.vecCons (hB.hamiltonianVectorField f x) v = ![hB.hamiltonianVectorField f x] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [SmoothForm.interior_apply, h0, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_hamiltonianVectorField,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

/-- **Right Leibniz rule**: `[α, f • β]_π = f • [α, β]_π + (df(π♯(α))) • β`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_smul_right (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯) : hB.oneFormKoszulBracket α (f • β) =
      f • hB.oneFormKoszulBracket α β +
        (derivationEquivSmoothVectorField.symm (hB.oneFormField α) f) • β := by
  rw [oneFormKoszulBracket_eq_lieDeriv_sub_interior, oneFormKoszulBracket_eq_lieDeriv_sub_interior,
    SmoothForm.lieDeriv_smul_contMDiffMap, LinearMap.map_smul,
    SmoothForm.interior_smul_contMDiffMap_field,
    ContMDiffSection.derivationEquivSmoothVectorField_symm_apply, smul_sub]
  abel

/-- Left Leibniz rule `[f • α, β]_π = f • [α, β]_π - (df(π♯(β))) • α`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_smul_left (hB : B.IsPoissonBracket)
    (f : C^∞⟮I, M; ℝ⟯) (α β : SmoothForm I M ℝ 1) : hB.oneFormKoszulBracket (f • α) β =
      f • hB.oneFormKoszulBracket α β -
        (derivationEquivSmoothVectorField.symm (hB.oneFormField β) f) • α := by
  rw [hB.oneFormKoszulBracket_skew (f • α) β, hB.oneFormKoszulBracket_smul_right,
    hB.oneFormKoszulBracket_skew β α, smul_neg]; abel

/-- `kaehlerToSmoothOneForm` intertwines `hB.cotangentAnchor` with `hB.oneFormField`. -/
theorem IsPoissonBracket.oneFormField_kaehlerToSmoothOneForm (hB : B.IsPoissonBracket)
    (η : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ]) : hB.oneFormField (SmoothForm.kaehlerToSmoothOneForm η) =
      derivationEquivSmoothVectorField (hB.cotangentAnchor η) := by
  let lhsMap : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ] →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    hB.oneFormField.comp SmoothForm.kaehlerToSmoothOneForm
  have heq : derivationEquivSmoothVectorField.symm.toLinearMap.comp lhsMap = hB.cotangentAnchor :=
    hB.eq_cotangentAnchor_of_D _ fun f ↦ by
      simp only [lhsMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        SmoothForm.kaehlerToSmoothOneForm_D, oneFormField_mextDeriv_ofFunction,
        hamiltonianVectorField_def, LinearEquiv.symm_apply_apply]
  have heq' := congrArg (fun L ↦ derivationEquivSmoothVectorField.toLinearMap.comp L) heq
  have hcomp : derivationEquivSmoothVectorField.toLinearMap.comp
      (derivationEquivSmoothVectorField.symm.toLinearMap.comp lhsMap) = lhsMap := by ext z x; simp
  rw [hcomp] at heq'; exact LinearMap.congr_fun heq' η

/-- **Kähler–de Rham comparison**: `kaehlerToSmoothOneForm` intertwines `koszulBracket` with
`oneFormKoszulBracket`. -/
theorem IsPoissonBracket.kaehlerToSmoothOneForm_koszulBracket (hB : B.IsPoissonBracket)
    (η₁ η₂ : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ]) : SmoothForm.kaehlerToSmoothOneForm (hB.koszulBracket η₁ η₂) =
      hB.oneFormKoszulBracket (SmoothForm.kaehlerToSmoothOneForm η₁)
        (SmoothForm.kaehlerToSmoothOneForm η₂) := by
  let K := SmoothForm.kaehlerToSmoothOneForm (I := I) (M := M)
  have hind : ∀ (p : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ] → Prop) (z : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ]),
      (∀ f, p (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ f)) → p 0 →
      (∀ u v, p u → p v → p (u + v)) → (∀ (a : C^∞⟮I, M; ℝ⟯) u, p u → p (a • u)) → p z := by
    intro p z hD h0 hadd hsmul
    have hm : z ∈ Submodule.span C^∞⟮I, M; ℝ⟯ (Set.range (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯)) :=
      KaehlerDifferential.span_range_derivation ℝ C^∞⟮I, M; ℝ⟯ ▸ Submodule.mem_top
    exact Submodule.span_induction (by rintro _ ⟨f, rfl⟩; exact hD f) h0
      (fun u v _ _ ↦ hadd u v) (fun a u _ ↦ hsmul a u) hm
  have hleft (f : C^∞⟮I, M; ℝ⟯) (ζ : Ω[C^∞⟮I, M; ℝ⟯⁄ℝ]) :
      K (hB.koszulBracket (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ f) ζ) =
        hB.oneFormKoszulBracket (K (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ f)) (K ζ) :=
    hind (fun ζ ↦ K (hB.koszulBracket (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ f) ζ) =
        hB.oneFormKoszulBracket (K (KaehlerDifferential.D ℝ C^∞⟮I, M; ℝ⟯ f)) (K ζ)) ζ
      (fun g ↦ by simp only [K, hB.koszulBracket_D_D, SmoothForm.kaehlerToSmoothOneForm_D,
        hB.oneFormKoszulBracket_mextDeriv_ofFunction])
      (by simp) (fun u v ihu ihv ↦ by simp only [map_add, ihu, ihv]) fun a u ih ↦ by
        simp only [K, hB.koszulBracket_leibniz_smul_right, map_add, LinearMap.map_smul,
          hB.oneFormKoszulBracket_smul_right, ih, hB.oneFormField_kaehlerToSmoothOneForm,
          LinearEquiv.symm_apply_apply]
  refine hind (fun η₁ ↦ K (hB.koszulBracket η₁ η₂) = hB.oneFormKoszulBracket (K η₁) (K η₂)) η₁
    (fun f ↦ hleft f η₂) (by simp)
    (fun u v ihu ihv ↦ by simp only [map_add, LinearMap.add_apply, ihu, ihv]) fun a u ih ↦ ?_
  simp only [K, hB.koszulBracket_leibniz_smul_left, map_sub, LinearMap.map_smul,
    hB.oneFormKoszulBracket_smul_left, ih, hB.oneFormField_kaehlerToSmoothOneForm,
    LinearEquiv.symm_apply_apply]

private lemma oneFormField_congr_of_eventuallyEq (hB : B.IsPoissonBracket)
    {α₁ α₂ : SmoothForm I M ℝ 1} {x₀ : M} (hα : ∀ᶠ y in 𝓝 x₀, α₁.val y = α₂.val y) :
    ∀ᶠ y in 𝓝 x₀, hB.oneFormField α₁ y = hB.oneFormField α₂ y := by
  filter_upwards [hα] with y hy
  have hdeg : SmoothForm.degreeOneEquiv α₁ y = SmoothForm.degreeOneEquiv α₂ y := by
    ext v; rw [SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothForm.degreeOneEquiv_apply_apply_vec, hy]
  rw [hB.oneFormField_apply, hB.oneFormField_apply, hdeg]

private lemma oneFormKoszulBracket_congr_at (hB : B.IsPoissonBracket)
    {α₁ α₂ β₁ β₂ : SmoothForm I M ℝ 1} {x₀ : M}
    (hα : ∀ᶠ y in 𝓝 x₀, α₁.val y = α₂.val y) (hβ : ∀ᶠ y in 𝓝 x₀, β₁.val y = β₂.val y) :
    (hB.oneFormKoszulBracket α₁ β₁).val x₀ = (hB.oneFormKoszulBracket α₂ β₂).val x₀ := by
  have hL := mlieDerivForm_congr_of_eventuallyEq
    ((hB.oneFormField α₁).contMDiff.mdifferentiableAt (by simp))
    ((hB.oneFormField α₂).contMDiff.mdifferentiableAt (by simp))
    (β₁.mdifferentiableAt x₀) (β₂.mdifferentiableAt x₀)
    (oneFormField_congr_of_eventuallyEq hB hα) hβ
  have hd : mextDeriv α₁.val x₀ = mextDeriv α₂.val x₀ := mextDeriv_congr_of_eventuallyEq hα
  have hV := (oneFormField_congr_of_eventuallyEq hB hβ).self_of_nhds
  have hint : (mextDeriv α₁.val).interior (hB.oneFormField β₁) x₀ =
      (mextDeriv α₂.val).interior (hB.oneFormField β₂) x₀ := by
    ext u; simp only [RoughForm.interior_apply, hd, hV]
  rw [hB.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior,
    hB.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior, Pi.sub_apply, Pi.sub_apply, hL, hint]

private lemma oneFormKoszulBracket_eventuallyEq (hB : B.IsPoissonBracket)
    {α₁ α₂ β₁ β₂ : SmoothForm I M ℝ 1} {x₀ : M}
    (hα : ∀ᶠ y in 𝓝 x₀, α₁.val y = α₂.val y) (hβ : ∀ᶠ y in 𝓝 x₀, β₁.val y = β₂.val y) :
    ∀ᶠ y in 𝓝 x₀, (hB.oneFormKoszulBracket α₁ β₁).val y =
        (hB.oneFormKoszulBracket α₂ β₂).val y := by
  filter_upwards [hα.eventually_nhds, hβ.eventually_nhds] with y hyα hyβ
  exact oneFormKoszulBracket_congr_at hB hyα hyβ

/-- **Jacobi identity for the Koszul bracket on all smooth one-forms**. -/
theorem IsPoissonBracket.oneFormKoszulBracket_jacobi (hB : B.IsPoissonBracket)
    (α β γ : SmoothForm I M ℝ 1) : hB.oneFormKoszulBracket α (hB.oneFormKoszulBracket β γ) +
      hB.oneFormKoszulBracket β (hB.oneFormKoszulBracket γ α) +
      hB.oneFormKoszulBracket γ (hB.oneFormKoszulBracket α β) = 0 := by
  apply Subtype.ext; funext x₀
  obtain ⟨ηα, hηα⟩ := exists_kaehler_eventuallyEq_smoothOneForm α x₀
  obtain ⟨ηβ, hηβ⟩ := exists_kaehler_eventuallyEq_smoothOneForm β x₀
  obtain ⟨ηγ, hηγ⟩ := exists_kaehler_eventuallyEq_smoothOneForm γ x₀
  set α' := SmoothForm.kaehlerToSmoothOneForm ηα
  set β' := SmoothForm.kaehlerToSmoothOneForm ηβ
  set γ' := SmoothForm.kaehlerToSmoothOneForm ηγ
  have h1 := oneFormKoszulBracket_congr_at hB hηα (oneFormKoszulBracket_eventuallyEq hB hηβ hηγ)
  have h2 := oneFormKoszulBracket_congr_at hB hηβ (oneFormKoszulBracket_eventuallyEq hB hηγ hηα)
  have h3 := oneFormKoszulBracket_congr_at hB hηγ (oneFormKoszulBracket_eventuallyEq hB hηα hηβ)
  have hk : hB.oneFormKoszulBracket α' (hB.oneFormKoszulBracket β' γ') +
      hB.oneFormKoszulBracket β' (hB.oneFormKoszulBracket γ' α') +
      hB.oneFormKoszulBracket γ' (hB.oneFormKoszulBracket α' β') = 0 := by
    simp only [α', β', γ', ← hB.kaehlerToSmoothOneForm_koszulBracket, ← map_add,
      hB.koszulBracket_jacobi, map_zero]
  have hk_val := congrArg (fun (ξ : SmoothForm I M ℝ 1) ↦ ξ.val x₀) hk
  simp only [Submodule.coe_add, Submodule.coe_zero, Pi.add_apply, Pi.zero_apply] at hk_val ⊢
  rw [← h1, ← h2, ← h3, hk_val]

/-- Adjoint derivation form `[α, [β, γ]_π]_π = [[α, β]_π, γ]_π + [β, [α, γ]_π]_π`. -/
theorem IsPoissonBracket.oneFormKoszulBracket_leibniz_lie (hB : B.IsPoissonBracket)
    (α β γ : SmoothForm I M ℝ 1) : hB.oneFormKoszulBracket α (hB.oneFormKoszulBracket β γ) =
      hB.oneFormKoszulBracket (hB.oneFormKoszulBracket α β) γ +
        hB.oneFormKoszulBracket β (hB.oneFormKoszulBracket α γ) := by
  have hj := hB.oneFormKoszulBracket_jacobi α β γ
  rw [hB.oneFormKoszulBracket_skew γ α, map_neg,
    hB.oneFormKoszulBracket_skew γ (hB.oneFormKoszulBracket α β)] at hj
  rw [← sub_eq_zero, ← hj]; abel

private noncomputable def cotangentSectionBracket (hB : B.IsPoissonBracket) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ →ₗ[ℝ]
        Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯ where
  toFun a := SmoothForm.degreeOneEquiv.toLinearMap ∘ₗ
    hB.oneFormKoszulBracket (SmoothForm.degreeOneEquiv.symm a) ∘ₗ
    SmoothForm.degreeOneEquiv.symm.toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_add, LinearMap.add_apply]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

private lemma cotangentSectionBracket_apply (hB : B.IsPoissonBracket)
    (a b : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    cotangentSectionBracket hB a b = SmoothForm.degreeOneEquiv
      (hB.oneFormKoszulBracket (SmoothForm.degreeOneEquiv.symm a)
        (SmoothForm.degreeOneEquiv.symm b)) := rfl

/-- **Cotangent Lie algebroid `T^*_π M`** of a Poisson manifold `(M, B)`, obtained by transporting
`IsPoissonBracket.oneFormKoszulBracket` across `TauCeti.SmoothForm.degreeOneEquiv`. -/
noncomputable def IsPoissonBracket.cotangentLieAlgebroid (hB : B.IsPoissonBracket) :
    LieAlgebroid I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) where
  anchor := hB.sharpSection
  bracket := cotangentSectionBracket hB
  bracket_self a := by rw [cotangentSectionBracket_apply, hB.oneFormKoszulBracket_self, map_zero]
  bracket_bracket a b c := by
    rw [cotangentSectionBracket_apply, cotangentSectionBracket_apply, LinearEquiv.symm_apply_apply,
      cotangentSectionBracket_apply, cotangentSectionBracket_apply, LinearEquiv.symm_apply_apply,
      cotangentSectionBracket_apply, cotangentSectionBracket_apply, LinearEquiv.symm_apply_apply,
      ← map_add, hB.oneFormKoszulBracket_leibniz_lie]
  bracket_smul_apply a b f x := by
    rw [cotangentSectionBracket_apply, SmoothForm.degreeOneEquiv_symm_smul_contMDiffMap,
      hB.oneFormKoszulBracket_smul_right, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap, LinearEquiv.apply_symm_apply,
      ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.derivationEquivSmoothVectorField_symm_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, oneFormField_apply,
      LinearEquiv.apply_symm_apply, sharpSection_apply, cotangentSectionBracket_apply]

/-- The anchor of `hB.cotangentLieAlgebroid` is `hB.sharpSection`. -/
@[simp, grind =] theorem IsPoissonBracket.cotangentLieAlgebroid_anchor (hB : B.IsPoissonBracket) :
    hB.cotangentLieAlgebroid.anchor = hB.sharpSection := by rfl

/-- Under `SmoothForm.degreeOneEquiv`, the bracket of `hB.cotangentLieAlgebroid` agrees with
`hB.oneFormKoszulBracket`. -/
@[simp, grind =] theorem IsPoissonBracket.cotangentLieAlgebroid_bracket_degreeOneEquiv
    (hB : B.IsPoissonBracket) (α β : SmoothForm I M ℝ 1) :
    hB.cotangentLieAlgebroid.bracket (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β) =
      SmoothForm.degreeOneEquiv (hB.oneFormKoszulBracket α β) := by
  change cotangentSectionBracket hB (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β) = _
  rw [cotangentSectionBracket_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **Anchor-bracket compatibility on smooth one-forms**: `π♯([α, β]_π) = [π♯(α), π♯(β)]`. -/
theorem IsPoissonBracket.oneFormField_oneFormKoszulBracket (hB : B.IsPoissonBracket)
    (α β : SmoothForm I M ℝ 1) (x : M) : hB.oneFormField (hB.oneFormKoszulBracket α β) x =
      mlieBracket I (hB.oneFormField α) (hB.oneFormField β) x := by
  have h := hB.cotangentLieAlgebroid.anchor_bracket
    (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β) x
  have hfield (γ : SmoothForm I M ℝ 1) :
      hB.cotangentLieAlgebroid.anchorField (SmoothForm.degreeOneEquiv γ) = hB.oneFormField γ := by
    ext y; rw [LieAlgebroid.anchorField_apply, cotangentLieAlgebroid_anchor, sharpSection_apply,
      oneFormField_apply]
  rw [cotangentLieAlgebroid_bracket_degreeOneEquiv, cotangentLieAlgebroid_anchor,
    sharpSection_apply, hfield α, hfield β] at h
  rw [oneFormField_apply]; exact h

end KoszulAndAlgebroid

end LinearMap
