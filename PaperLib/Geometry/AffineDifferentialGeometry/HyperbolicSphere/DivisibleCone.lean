module

public import PaperLib.Geometry.AffineDifferentialGeometry.SharpCone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Contragredient Representations, Divisible Convex Cones, and Dual Volume Forms

Contragredient `GL(ℝ, V)` action on `StrongDual ℝ V`, properly convex projective quotients and
divisible convex cones, unimodular scaling factors in ambient dimension `n + 1`, and canonical dual
top alternating volume forms on finite-dimensional real normed spaces.

## Main declarations

- `TauCeti.contragredientLinearEquiv`, `TauCeti.contragredientGLHom`,
  `TauCeti.contragredientGLHom_injective`, `TauCeti.contragredientGLHom_mem_openDualCone`,
  `TauCeti.contragredientGLHom_image_openDualCone`.
- `TauCeti.IsProperlyConvexProjectiveQuotient`, `TauCeti.IsDivisibleConvexCone`,
  `TauCeti.isDivisibleConvexCone_image_cle`.
- `TauCeti.unimodularScale`, `TauCeti.abs_det_smul_unimodularScale`, `TauCeti.dualVolumeForm`,
  `TauCeti.dualVolumeForm_apply_of_basis`, `TauCeti.dualVolumeForm_dualBasis_mul`,
  `TauCeti.dualVolumeForm_ne_zero`.

## References

* Charles Reid, *Limits of Convex Projective Surfaces and Finsler Metrics*, arXiv:2309.10290
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Module Set
open scoped LinearAlgebra.Projectivization Pointwise

namespace TauCeti

/-! ### Contragredient representation and divisible convex cones -/

section ContragredientAndDivisibleCones

/-- Contragredient linear equivalence `φ ↦ φ ∘ g⁻¹` on `StrongDual ℝ V` for `g ∈ GL(ℝ, V)`. -/
noncomputable def contragredientLinearEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : LinearMap.GeneralLinearGroup ℝ V) :
    StrongDual ℝ V ≃ₗ[ℝ] StrongDual ℝ V where
  toFun φ := φ.comp (LinearMap.toContinuousLinearMap (↑g⁻¹ : V →ₗ[ℝ] V))
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  invFun φ := φ.comp (LinearMap.toContinuousLinearMap (↑g : V →ₗ[ℝ] V))
  left_inv φ := by ext v; change φ (g⁻¹ • (g • v)) = φ v; simp
  right_inv φ := by ext v; change φ (g • (g⁻¹ • v)) = φ v; simp

/-- Pointwise evaluation formula for `contragredientLinearEquiv V g`. -/
@[simp, grind =] lemma contragredientLinearEquiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : LinearMap.GeneralLinearGroup ℝ V)
    (φ : StrongDual ℝ V) (v : V) : contragredientLinearEquiv V g φ v = φ (g⁻¹ • v) := rfl

/-- Pointwise evaluation formula for `(contragredientLinearEquiv V g).symm`. -/
@[simp, grind =] lemma contragredientLinearEquiv_symm_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : LinearMap.GeneralLinearGroup ℝ V)
    (φ : StrongDual ℝ V) (v : V) : (contragredientLinearEquiv V g).symm φ v = φ (g • v) := rfl

/-- Definitional unfolding of `contragredientLinearEquiv V g φ`. -/
lemma contragredientLinearEquiv_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : LinearMap.GeneralLinearGroup ℝ V) (φ : StrongDual ℝ V) :
    contragredientLinearEquiv V g φ =
      φ.comp (LinearMap.toContinuousLinearMap (↑g⁻¹ : V →ₗ[ℝ] V)) := rfl

/-- Contragredient homomorphism `g ↦ (φ ↦ φ ∘ g⁻¹)` from `GL(ℝ, V)` to `GL(ℝ, StrongDual ℝ V)`. -/
noncomputable def contragredientGLHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    LinearMap.GeneralLinearGroup ℝ V →* LinearMap.GeneralLinearGroup ℝ (StrongDual ℝ V) where
  toFun g := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (StrongDual ℝ V)).symm
    (contragredientLinearEquiv V g)
  map_one' := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (StrongDual ℝ V)).injective <| by
    simp only [map_one, MulEquiv.apply_symm_apply]; ext φ v; simp
  map_mul' g₁ g₂ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (StrongDual ℝ V)).injective <| by
      simp only [map_mul, MulEquiv.apply_symm_apply]; ext φ v; simp [mul_inv_rev, mul_smul]

/-- Action formula for `contragredientGLHom V g` on `StrongDual ℝ V`. -/
@[simp, grind =] lemma contragredientGLHom_smul_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : LinearMap.GeneralLinearGroup ℝ V)
    (φ : StrongDual ℝ V) (v : V) : (contragredientGLHom V g • φ) v = φ (g⁻¹ • v) := rfl

/-- Definitional unfolding of `contragredientGLHom V g`. -/
lemma contragredientGLHom_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (g : LinearMap.GeneralLinearGroup ℝ V) :
    contragredientGLHom V g =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (StrongDual ℝ V)).symm
        (contragredientLinearEquiv V g) := rfl

/-- The contragredient homomorphism `GL(ℝ, V) →* GL(ℝ, StrongDual ℝ V)` is injective. -/
theorem contragredientGLHom_injective (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Injective (contragredientGLHom V) := fun g₁ g₂ h ↦
  inv_injective <| Units.ext <| LinearMap.ext fun v ↦ by
    change g₁⁻¹ • v = g₂⁻¹ • v; by_contra hne
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.mpr hne)
    exact hφ (by rw [map_sub, sub_eq_zero]; exact congrArg (fun k ↦ (k • φ) v) h)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `g⁻¹` maps `C` into `C`, then `contragredientGLHom V g` preserves `openDualCone C`. -/
theorem contragredientGLHom_mem_openDualCone [FiniteDimensional ℝ V] {C : Set V}
    {g : LinearMap.GeneralLinearGroup ℝ V} (hg : ∀ v ∈ C, g⁻¹ • v ∈ C)
    {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    contragredientGLHom V g • φ ∈ openDualCone C := fun v hv0 hv_cl ↦
  hφ (fun h0 ↦ hv0 (by
      change g⁻¹ • v = 0 at h0
      rw [← smul_inv_smul g v, h0, smul_zero])) (closure_mono
    (by rintro _ ⟨w, hw, rfl⟩; exact hg w hw) (image_closure_subset_closure_image
      ((↑g⁻¹ : V →ₗ[ℝ] V).continuous_of_finiteDimensional) ⟨v, hv_cl, rfl⟩))

/-- If `g` and `g⁻¹` both preserve `C`, then `contragredientGLHom V g` maps `openDualCone C`
bijectively onto itself. -/
theorem contragredientGLHom_image_openDualCone [FiniteDimensional ℝ V] {C : Set V}
    {g : LinearMap.GeneralLinearGroup ℝ V} (hg : ∀ v ∈ C, g • v ∈ C)
    (hg_inv : ∀ v ∈ C, g⁻¹ • v ∈ C) :
    (fun φ : StrongDual ℝ V ↦ contragredientGLHom V g • φ) '' openDualCone C = openDualCone C :=
  Set.ext fun ψ ↦ ⟨fun ⟨_, hφ, h⟩ ↦ h ▸ contragredientGLHom_mem_openDualCone hg_inv hφ, fun hψ ↦
    ⟨contragredientGLHom V g⁻¹ • ψ, contragredientGLHom_mem_openDualCone (by simpa using hg) hψ,
      by dsimp only; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]⟩⟩

/-- Properly convex projective quotient `(C, Γ)`. -/
def IsProperlyConvexProjectiveQuotient (C : Set V)
    (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)) : Prop :=
  IsSharpConvexCone C ∧ (∀ γ ∈ Γ, ∀ v ∈ C, γ • v ∈ C) ∧
    (∀ γ ∈ Γ, ∀ p ∈ projectivizeCone C, γ • p = p → γ = 1) ∧
    ∀ ⦃K₁ K₂ : Set (ℙ ℝ V)⦄, K₁ ⊆ projectivizeCone C → K₂ ⊆ projectivizeCone C →
      IsCompact K₁ → IsCompact K₂ → Set.Finite {γ : Γ | ((γ.val • K₁) ∩ K₂).Nonempty}

/-- Unfolded characterization of `IsProperlyConvexProjectiveQuotient C Γ`. -/
@[simp, grind =] lemma isProperlyConvexProjectiveQuotient_iff (C : Set V)
    (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)) :
    IsProperlyConvexProjectiveQuotient C Γ ↔
      IsSharpConvexCone C ∧ (∀ γ ∈ Γ, ∀ v ∈ C, γ • v ∈ C) ∧
        (∀ γ ∈ Γ, ∀ p ∈ projectivizeCone C, γ • p = p → γ = 1) ∧
        ∀ ⦃K₁ K₂ : Set (ℙ ℝ V)⦄, K₁ ⊆ projectivizeCone C → K₂ ⊆ projectivizeCone C →
          IsCompact K₁ → IsCompact K₂ → Set.Finite {γ : Γ | ((γ.val • K₁) ∩ K₂).Nonempty} := Iff.rfl

/-- Divisible convex cone: properly convex projective quotient with compact fundamental set. -/
def IsDivisibleConvexCone (C : Set V) (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)) : Prop :=
  IsProperlyConvexProjectiveQuotient C Γ ∧
    ∃ K : Set (ℙ ℝ V), K ⊆ projectivizeCone C ∧ IsCompact K ∧
      ∀ p ∈ projectivizeCone C, ∃ γ : Γ, p ∈ γ.val • K

/-- Unfolded characterization of `IsDivisibleConvexCone C Γ`. -/
@[simp, grind =] lemma isDivisibleConvexCone_iff (C : Set V)
    (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)) :
    IsDivisibleConvexCone C Γ ↔ IsProperlyConvexProjectiveQuotient C Γ ∧
      ∃ K : Set (ℙ ℝ V), K ⊆ projectivizeCone C ∧ IsCompact K ∧
        ∀ p ∈ projectivizeCone C, ∃ γ : Γ, p ∈ γ.val • K := Iff.rfl

/-- Continuous linear equivalences transport divisible convex cones by subgroup conjugation. -/
theorem isDivisibleConvexCone_image_cle {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) (e : V ≃L[ℝ] W) :
    IsDivisibleConvexCone (e '' C)
      (Γ.map (LinearMap.GeneralLinearGroup.congrLinearEquiv e.toLinearEquiv).toMonoidHom) := by
  let cGL := LinearMap.GeneralLinearGroup.congrLinearEquiv e.toLinearEquiv
  let eP : ℙ ℝ V ≃ₜ ℙ ℝ W := e.mapProjectivization
  have heP : ∀ (g : LinearMap.GeneralLinearGroup ℝ V) (p : ℙ ℝ V), cGL g • eP p = eP (g • p) :=
    fun g p ↦ by
      rw [← Projectivization.mk_rep p]
      simp only [eP, ContinuousLinearEquiv.mapProjectivization_mk, Projectivization.smul_mk]
      congr 1; simp [cGL, Units.smul_def]
  have himgP : projectivizeCone (e '' C) = eP '' projectivizeCone C := by
    rw [projectivizeCone_image_cle e C, ← ContinuousLinearEquiv.coe_mapProjectivization]
  refine ⟨⟨hCΓ.1.1.image_cle e,
    by
      rintro _ ⟨γ, hγ, rfl⟩ _ ⟨v, hv, rfl⟩
      exact ⟨γ • v, hCΓ.1.2.1 γ hγ v hv, by simp [Units.smul_def]⟩,
    by rintro _ ⟨γ, hγ, rfl⟩ q hq hfix; rcases himgP ▸ hq with ⟨p, hp, rfl⟩
       rw [hCΓ.1.2.2.1 γ hγ p hp (eP.injective ((heP γ p).symm.trans hfix)), map_one],
    fun K₁ K₂ hK₁ hK₂ hK₁c hK₂c ↦ ?_⟩, ?_⟩
  · have hpre : ∀ {K}, K ⊆ projectivizeCone (e '' C) → eP.symm '' K ⊆ projectivizeCone C := by
      rintro K hK _ ⟨q, hq, rfl⟩; obtain ⟨p, hp, rfl⟩ := himgP ▸ hK hq
      rwa [eP.symm_apply_apply]
    refine ((hCΓ.1.2.2.2 (hpre hK₁) (hpre hK₂) (hK₁c.image eP.symm.continuous)
      (hK₂c.image eP.symm.continuous)).image (fun γ : Γ ↦ (⟨cGL γ.val, γ.val, γ.property, rfl⟩ :
        Γ.map cGL.toMonoidHom))).subset fun ⟨_, γ, hγ, h⟩ ⟨q, ⟨q₁, hq₁, hγq₁⟩, hq₂⟩ ↦ ?_
    subst h
    exact ⟨⟨γ, hγ⟩, ⟨eP.symm q, ⟨eP.symm q₁, ⟨q₁, hq₁, rfl⟩, eP.injective
      (by rw [← heP, eP.apply_symm_apply, eP.apply_symm_apply]; exact hγq₁)⟩, ⟨q, hq₂, rfl⟩⟩, rfl⟩
  · obtain ⟨K, hKsub, hKc, hKcov⟩ := hCΓ.2
    refine ⟨eP '' K, himgP ▸ image_mono hKsub, hKc.image eP.continuous, fun q hq ↦ ?_⟩
    rcases himgP ▸ hq with ⟨p, hp, rfl⟩; obtain ⟨γ, x, hxK, hcov⟩ := hKcov p hp
    exact ⟨⟨cGL γ.val, γ.val, γ.property, rfl⟩, eP x, ⟨x, hxK, rfl⟩, (heP γ.val x).trans
        (congrArg eP hcov)⟩

end ContragredientAndDivisibleCones

/-! ### Unimodular scaling factor and canonical dual volume form -/

section UnimodularScaleAndDualVolumeForm

variable {V : Type*}

/-- Unimodular scaling factor `|det g| ^ (-(n + 1)⁻¹)` in ambient dimension `n + 1`. -/
noncomputable def unimodularScale (n : ℕ) [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.GeneralLinearGroup ℝ V) : ℝ :=
  |LinearMap.det (g : V →ₗ[ℝ] V)| ^ (-(((n : ℝ) + 1)⁻¹))

/-- Definitional unfolding of `unimodularScale n g`. -/
lemma unimodularScale_def (n : ℕ) [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.GeneralLinearGroup ℝ V) :
    unimodularScale n g = |LinearMap.det (g : V →ₗ[ℝ] V)| ^ (-(((n : ℝ) + 1)⁻¹)) := rfl

/-- The unimodular scaling factor `unimodularScale n g` is strictly positive for all `g`. -/
lemma unimodularScale_pos (n : ℕ) [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.GeneralLinearGroup ℝ V) : 0 < unimodularScale n g :=
  Real.rpow_pos_of_pos (abs_pos.mpr (LinearMap.isUnit_det (g : V →ₗ[ℝ] V) g.isUnit).ne_zero) _

/-- When `|det g| = 1`, the unimodular scaling factor `unimodularScale n g` equals `1`. -/
lemma unimodularScale_eq_one_of_abs_det_eq_one (n : ℕ) [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.GeneralLinearGroup ℝ V} (h : |LinearMap.det (g : V →ₗ[ℝ] V)| = 1) :
    unimodularScale n g = 1 := by simp [unimodularScale, h]

/-- Scaling `g ∈ GL(ℝ, V)` by `unimodularScale n g` normalizes `|det|` to `1` in dimension
`n + 1`. -/
theorem abs_det_smul_unimodularScale {n : ℕ} [AddCommGroup V] [Module ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) (g : LinearMap.GeneralLinearGroup ℝ V) :
    |LinearMap.det (unimodularScale n g • (g : V →ₗ[ℝ] V))| = 1 := by
  have hpos : 0 < |LinearMap.det (g : V →ₗ[ℝ] V)| :=
    abs_pos.mpr (LinearMap.isUnit_det (g : V →ₗ[ℝ] V) g.isUnit).ne_zero
  rw [LinearMap.det_smul, hdim, abs_mul, abs_pow, abs_of_pos (unimodularScale_pos n g),
    unimodularScale, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Nat.cast_add, Nat.cast_one,
    neg_mul, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), Real.rpow_neg_one,
    inv_mul_cancel₀ hpos.ne']

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Canonical dual volume form `vol*` on `StrongDual ℝ V` when `finrank ℝ V = m` (else `0`). -/
noncomputable def dualVolumeForm {m : ℕ} (vol : AlternatingMap ℝ V ℝ (Fin m)) :
    AlternatingMap ℝ (StrongDual ℝ V) ℝ (Fin m) :=
  if h : Module.finrank ℝ V = m then
    let b := (Module.finBasis ℝ V).reindex (finCongr h)
    (vol b)⁻¹ • (b.dualBasis.map
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V)).det
  else 0

/-- Definitional unfolding of `dualVolumeForm vol`. -/
lemma dualVolumeForm_def {m : ℕ} (vol : AlternatingMap ℝ V ℝ (Fin m)) :
    dualVolumeForm vol =
      if h : Module.finrank ℝ V = m then
        let b := (Module.finBasis ℝ V).reindex (finCongr h)
        (vol b)⁻¹ • (b.dualBasis.map
          (LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V)).det
      else 0 := rfl

/-- Evaluation of `dualVolumeForm vol` against any basis `v` of `V` equals
`det (α i (v j)) / vol v`. -/
theorem dualVolumeForm_apply_of_basis {m : ℕ} {vol : AlternatingMap ℝ V ℝ (Fin m)} (hvol : vol ≠ 0)
    (v : Module.Basis (Fin m) ℝ V) (α : Fin m → StrongDual ℝ V) :
    dualVolumeForm vol α = (Matrix.of fun i j ↦ α i (v j)).det / vol v := by
  have hdim : Module.finrank ℝ V = m := by simpa using Module.finrank_eq_card_basis v
  let b := (Module.finBasis ℝ V).reindex (finCongr hdim); let T := b.equiv v (Equiv.refl (Fin m))
  rw [show dualVolumeForm vol α = (vol b)⁻¹ * (Matrix.of fun i j ↦ α i (b j)).det by
      simp only [dualVolumeForm, hdim, ↓reduceDIte, smul_apply, smul_eq_mul]; congr 1
      rw [Basis.det_apply, ← Matrix.det_transpose]; congr 1; ext i j
      simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Matrix.of_apply, Basis.map_repr,
        LinearEquiv.trans_apply, Basis.dualBasis_repr]; rfl,
    show (Matrix.of fun i j ↦ α i (v j)) =
      (Matrix.of fun i j ↦ α i (b j)) * LinearMap.toMatrix b b (T : V →ₗ[ℝ] V) by
      ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
      conv_lhs => rw [show v j = ∑ k : Fin m, (b.repr (T (b j)) k) • b k by simp [T], map_sum]
      simp [map_smul, smul_eq_mul, mul_comm],
    Matrix.det_mul, LinearMap.det_toMatrix,
    show vol v = LinearMap.det (T : V →ₗ[ℝ] V) * vol b by
      simpa [T] using congrArg (· b) (vol.compLinearMap_eq_det_smul b (T : V →ₗ[ℝ] V))]
  field_simp [(vol.map_basis_ne_zero_iff b).mpr hvol, T.isUnit_det'.ne_zero]

/-- Evaluating `dualVolumeForm vol` on the dual basis of `v` multiplies `vol v` to `1`. -/
theorem dualVolumeForm_dualBasis_mul {m : ℕ} {vol : AlternatingMap ℝ V ℝ (Fin m)} (hvol : vol ≠ 0)
    (v : Module.Basis (Fin m) ℝ V) :
    dualVolumeForm vol (fun i ↦ (v.dualBasis i).toContinuousLinearMap) * vol v = 1 := by
  rw [dualVolumeForm_apply_of_basis hvol v,
    show (Matrix.of fun i j ↦ (v.dualBasis i).toContinuousLinearMap (v j)) = 1 by
      ext i j; simp [Matrix.one_apply, Finsupp.single_apply],
    Matrix.det_one, one_div, inv_mul_cancel₀ ((vol.map_basis_ne_zero_iff v).mpr hvol)]

/-- The canonical dual volume form of a nonzero top alternating form is nonzero. -/
theorem dualVolumeForm_ne_zero {m : ℕ} (hdim : Module.finrank ℝ V = m)
    {vol : AlternatingMap ℝ V ℝ (Fin m)} (hvol : vol ≠ 0) : dualVolumeForm vol ≠ 0 := fun h0 ↦ by
  have h1 := dualVolumeForm_dualBasis_mul hvol ((Module.finBasis ℝ V).reindex (finCongr hdim))
  rw [h0, zero_apply, zero_mul] at h1; exact zero_ne_one h1

end UnimodularScaleAndDualVolumeForm

end TauCeti
