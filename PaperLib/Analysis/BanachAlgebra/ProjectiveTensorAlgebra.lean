module

public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

/-!
# Projective Tensor Product of Banach Algebras

For (possibly non-unital) normed algebras `A` and `B` over a complete nontrivially normed field
`𝕜` (such as `ℝ` or `ℂ`), this module constructs the Banach algebra multiplication on the
completed projective tensor product `TauCeti.CompletedProjectiveTensor 𝕜 A B` uniquely determined
on elementary tensors by
`(a₁ ⊗ₜ b₁) * (a₂ ⊗ₜ b₂) = (a₁ * a₂) ⊗ₜ (b₁ * b₂)`.

We also supply the cross-norm equality `‖x ⊗ₜ y‖_γ = ‖x‖ * ‖y‖` over `RCLike` fields (`ℝ`, `ℂ`),
the isometric equivalence `(E →L[𝕜] StrongDual 𝕜 F) ≃ₗᵢ[𝕜] StrongDual 𝕜 (E ⊗̂π F)` identifying
bounded linear maps `E →L[𝕜] F*` with continuous linear functionals on `E ⊗̂π F`, and the
functorial algebra-equivalence lift of continuous algebra isomorphisms `A ≃L[𝕜] A'` and
`B ≃L[𝕜] B'` to `A ⊗̂π B ≃L[𝕜] A' ⊗̂π B'`.

## Main declarations

- `TauCeti.CompletedProjectiveTensor.norm_coe_tmul`: cross-norm identity
  `‖(⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F)‖ = ‖x‖ * ‖y‖` over `RCLike 𝕜`.
- `TauCeti.CompletedProjectiveTensor.dualEquiv`: canonical isometric equivalence
  `(E →L[𝕜] StrongDual 𝕜 F) ≃ₗᵢ[𝕜] StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)`.
- `TauCeti.CompletedProjectiveTensor.mulBilin`: bounded bilinear multiplication
  `CompletedProjectiveTensor 𝕜 A B →L[𝕜] CompletedProjectiveTensor 𝕜 A B →L[𝕜]
    CompletedProjectiveTensor 𝕜 A B` of norm at most `1`.
- `TauCeti.CompletedProjectiveTensor.instNonUnitalNormedRing`,
  `TauCeti.CompletedProjectiveTensor.instIsScalarTower`,
  `TauCeti.CompletedProjectiveTensor.instSMulCommClass`: Banach algebra structure on
  `CompletedProjectiveTensor 𝕜 A B` satisfying `(a₁ ⊗ₜ b₁) * (a₂ ⊗ₜ b₂) = (a₁ * a₂) ⊗ₜ (b₁ * b₂)`.
- `TauCeti.CompletedProjectiveTensor.mapEquiv`,
  `TauCeti.CompletedProjectiveTensor.mapIsometryEquiv`: functorial continuous linear / isometric
  equivalences on completed projective tensor products, preserving the tensor algebra product
  whenever the factor maps are multiplicative.

## References

* Ved Prakash Gupta, Lav Kumar Singh, *On strong Arens irregularity of projective tensor product
  of Hilbert-Schmidt space*, arXiv:2108.13946 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open UniformSpace ContinuousLinearMap
open scoped TensorProduct

namespace TauCeti.CompletedProjectiveTensor

section CrossNorm

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `ℝ` or `ℂ`, the completed projective norm is a cross norm:
`‖(⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F)‖ = ‖x‖ * ‖y‖`. -/
@[grind =]
theorem norm_coe_tmul (x : E) (y : F) :
    ‖((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F)‖ =
      ‖x‖ * ‖y‖ := by
  rw [Completion.norm_coe, ProjectiveTensor.norm_def,
    TensorProduct.projectiveSeminorm_tmul]

end CrossNorm

section DualEquiv

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The canonical isometric isomorphism `(E →L[𝕜] StrongDual 𝕜 F) ≃ₗᵢ[𝕜] StrongDual 𝕜 (E ⊗̂π F)`
sending `f : E →L[𝕜] F*` to the functional `x ⊗ₜ y ↦ f x y`. -/
def dualEquiv :
    (E →L[𝕜] StrongDual 𝕜 F) ≃ₗᵢ[𝕜] StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
  liftIsometry 𝕜 E F 𝕜

variable {𝕜 E F}

theorem dualEquiv_def :
    dualEquiv 𝕜 E F = liftIsometry 𝕜 E F 𝕜 := rfl

@[simp, grind =]
theorem dualEquiv_apply_coe_tmul (f : E →L[𝕜] StrongDual 𝕜 F) (x : E) (y : F) :
    dualEquiv 𝕜 E F f ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) =
      f x y := by
  simp [dualEquiv, ProjectiveTensor.liftIsometry_apply_tmul]

@[simp, grind =]
theorem dualEquiv_symm_apply (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    (dualEquiv 𝕜 E F).symm φ x y =
      φ ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) :=
  liftIsometry_symm_apply_apply φ x y

end DualEquiv

section AlgebraStructure

variable (𝕜 A B : Type*) [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

/-- For fixed `a : A`, the bounded linear map `b ↦ mapL (mul a) (mul b)` on `B`. -/
def leftMulRight (a : A) :
    B →L[𝕜] (CompletedProjectiveTensor 𝕜 A B →L[𝕜] CompletedProjectiveTensor 𝕜 A B) :=
  LinearMap.mkContinuous
    { toFun b := mapL (ContinuousLinearMap.mul 𝕜 A a) (ContinuousLinearMap.mul 𝕜 B b)
      map_add' b₁ b₂ := by rw [map_add, mapL_add_right]
      map_smul' c b := by rw [map_smul, mapL_smul_right, RingHom.id_apply] }
    ‖a‖ fun b ↦ (norm_mapL_le _ _).trans <| by
      gcongr
      · exact ContinuousLinearMap.opNorm_mul_apply_le 𝕜 A a
      · exact ContinuousLinearMap.opNorm_mul_apply_le 𝕜 B b

/-- The bounded bilinear map `(a, b) ↦ mapL (mul a) (mul b)` on `A × B`, sending `(a, b)` to the
left multiplication operator by `a ⊗ₜ b` on `A ⊗̂π B`. -/
def leftMulFactor :
    A →L[𝕜] B →L[𝕜] (CompletedProjectiveTensor 𝕜 A B →L[𝕜] CompletedProjectiveTensor 𝕜 A B) :=
  LinearMap.mkContinuous
    { toFun := leftMulRight 𝕜 A B
      map_add' a₁ a₂ := by
        ext b u
        simp only [leftMulRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, map_add, mapL_add_left]
      map_smul' c a := by
        ext b u
        simp only [leftMulRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, map_smul, mapL_smul_left, RingHom.id_apply] }
    1 fun a ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg a) fun b ↦
        (norm_mapL_le _ _).trans <| by
          gcongr
          · exact ContinuousLinearMap.opNorm_mul_apply_le 𝕜 A a
          · exact ContinuousLinearMap.opNorm_mul_apply_le 𝕜 B b

@[simp]
theorem leftMulFactor_apply (a : A) (b : B) :
    leftMulFactor 𝕜 A B a b =
      mapL (ContinuousLinearMap.mul 𝕜 A a) (ContinuousLinearMap.mul 𝕜 B b) := rfl

theorem norm_leftMulFactor_le : ‖leftMulFactor 𝕜 A B‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The bounded bilinear multiplication map on `CompletedProjectiveTensor 𝕜 A B`, uniquely
determined on pure tensors by `mulBilin (a₁ ⊗ₜ b₁) (a₂ ⊗ₜ b₂) = (a₁ * a₂) ⊗ₜ (b₁ * b₂)`. -/
def mulBilin :
    CompletedProjectiveTensor 𝕜 A B →L[𝕜]
      CompletedProjectiveTensor 𝕜 A B →L[𝕜] CompletedProjectiveTensor 𝕜 A B :=
  liftIsometry 𝕜 A B (CompletedProjectiveTensor 𝕜 A B →L[𝕜] CompletedProjectiveTensor 𝕜 A B)
    (leftMulFactor 𝕜 A B)

variable {𝕜 A B}

theorem mulBilin_def :
    mulBilin 𝕜 A B =
      liftIsometry 𝕜 A B (CompletedProjectiveTensor 𝕜 A B →L[𝕜] CompletedProjectiveTensor 𝕜 A B)
        (leftMulFactor 𝕜 A B) := rfl

theorem norm_mulBilin_le : ‖mulBilin 𝕜 A B‖ ≤ 1 := by
  let _ : SeminormedAddCommGroup (CompletedProjectiveTensor 𝕜 A B →L[𝕜]
      CompletedProjectiveTensor 𝕜 A B) := inferInstance
  let _ : NormedSpace 𝕜 (CompletedProjectiveTensor 𝕜 A B →L[𝕜]
      CompletedProjectiveTensor 𝕜 A B) := inferInstance
  rw [mulBilin_def, LinearIsometryEquiv.norm_map]
  exact norm_leftMulFactor_le 𝕜 A B

@[simp]
theorem mulBilin_coe_tmul_left (a : A) (b : B) :
    mulBilin 𝕜 A B ((⟨a ⊗ₜ b⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) =
      mapL (ContinuousLinearMap.mul 𝕜 A a) (ContinuousLinearMap.mul 𝕜 B b) := by
  simp [mulBilin, ProjectiveTensor.liftIsometry_apply_tmul]

theorem mulBilin_coe_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    mulBilin 𝕜 A B
      ((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)
      ((⟨a₂ ⊗ₜ b₂⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) =
      ((⟨(a₁ * a₂) ⊗ₜ (b₁ * b₂)⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) := by
  simp [mulBilin_coe_tmul_left]

/-- Multiplication on `CompletedProjectiveTensor 𝕜 A B` induced by `mulBilin`. -/
instance instMul : Mul (CompletedProjectiveTensor 𝕜 A B) :=
  ⟨fun u v ↦ mulBilin 𝕜 A B u v⟩

theorem mul_def (u v : CompletedProjectiveTensor 𝕜 A B) :
    u * v = mulBilin 𝕜 A B u v := rfl

@[simp, grind =]
theorem coe_tmul_mul_coe_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    (((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) *
      ((⟨a₂ ⊗ₜ b₂⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)) =
      ((⟨(a₁ * a₂) ⊗ₜ (b₁ * b₂)⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) :=
  mulBilin_coe_tmul a₁ a₂ b₁ b₂

theorem coe_tmul_mul (a : A) (b : B) (u : CompletedProjectiveTensor 𝕜 A B) :
    ((⟨a ⊗ₜ b⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) * u =
      mapL (ContinuousLinearMap.mul 𝕜 A a) (ContinuousLinearMap.mul 𝕜 B b) u := by
  rw [mul_def, mulBilin_coe_tmul_left]

theorem mul_coe_tmul (u : CompletedProjectiveTensor 𝕜 A B) (a : A) (b : B) :
    u * ((⟨a ⊗ₜ b⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) =
      mapL ((ContinuousLinearMap.mul 𝕜 A).flip a) ((ContinuousLinearMap.mul 𝕜 B).flip b) u := by
  have h : (mulBilin 𝕜 A B).flip
      ((⟨a ⊗ₜ b⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) =
      mapL ((ContinuousLinearMap.mul 𝕜 A).flip a) ((ContinuousLinearMap.mul 𝕜 B).flip b) := by
    refine continuousLinearMap_ext fun x y ↦ ?_
    simp
  exact congr($h u)

/-- Associativity of the bilinear multiplication `mulBilin` on `CompletedProjectiveTensor 𝕜 A B`. -/
theorem mulBilin_assoc (u v w : CompletedProjectiveTensor 𝕜 A B) :
    mulBilin 𝕜 A B (mulBilin 𝕜 A B u v) w = mulBilin 𝕜 A B u (mulBilin 𝕜 A B v w) := by
  have h3 : ∀ a₁ b₁ a₂ b₂,
      mulBilin 𝕜 A B
        (mulBilin 𝕜 A B
          ((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)
          ((⟨a₂ ⊗ₜ b₂⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)) =
      (mulBilin 𝕜 A B
        ((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)).comp
        (mulBilin 𝕜 A B
          ((⟨a₂ ⊗ₜ b₂⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)) := by
    intro a₁ b₁ a₂ b₂
    refine continuousLinearMap_ext fun a₃ b₃ ↦ ?_
    simp [mul_assoc]
  have h2 : ∀ a₁ b₁,
      (mulBilin 𝕜 A B).comp
        (mulBilin 𝕜 A B
          ((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B)) =
      (ContinuousLinearMap.compL 𝕜 (CompletedProjectiveTensor 𝕜 A B)
        (CompletedProjectiveTensor 𝕜 A B) (CompletedProjectiveTensor 𝕜 A B)
        (mulBilin 𝕜 A B
          ((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B))).comp
        (mulBilin 𝕜 A B) := by
    intro a₁ b₁
    refine continuousLinearMap_ext fun a₂ b₂ ↦ ?_
    simpa using h3 a₁ b₁ a₂ b₂
  have h1 : ∀ v',
      ((mulBilin 𝕜 A B).flip w).comp ((mulBilin 𝕜 A B).flip v') =
      (mulBilin 𝕜 A B).flip (mulBilin 𝕜 A B v' w) := by
    intro v'
    refine continuousLinearMap_ext fun a₁ b₁ ↦ ?_
    have := congrArg (fun L ↦ L w) (congr($(h2 a₁ b₁) v'))
    simpa using this
  simpa using congr($(h1 v) u)

instance instNonUnitalRing : NonUnitalRing (CompletedProjectiveTensor 𝕜 A B) where
  mul_assoc := mulBilin_assoc
  left_distrib u v w := map_add (mulBilin 𝕜 A B u) v w
  right_distrib u v w := by
    simp only [mul_def, map_add, add_apply]
  zero_mul u := by simp [mul_def]
  mul_zero u := by simp [mul_def]

instance instIsScalarTower :
    IsScalarTower 𝕜 (CompletedProjectiveTensor 𝕜 A B) (CompletedProjectiveTensor 𝕜 A B) where
  smul_assoc c u v := by simp [mul_def]

instance instSMulCommClass :
    SMulCommClass 𝕜 (CompletedProjectiveTensor 𝕜 A B) (CompletedProjectiveTensor 𝕜 A B) where
  smul_comm c u v := by simp [mul_def]

instance instNonUnitalNormedRing : NonUnitalNormedRing (CompletedProjectiveTensor 𝕜 A B) where
  dist_eq u v := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le u v := by
    calc
      ‖u * v‖ = ‖mulBilin 𝕜 A B u v‖ := rfl
      _ ≤ ‖mulBilin 𝕜 A B‖ * ‖u‖ * ‖v‖ := (mulBilin 𝕜 A B).le_opNorm₂ u v
      _ ≤ 1 * ‖u‖ * ‖v‖ := by gcongr; exact norm_mulBilin_le
      _ = ‖u‖ * ‖v‖ := by rw [one_mul]

end AlgebraStructure

section FunctorialEquiv

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Continuous linear equivalence on completed projective tensor products induced by continuous
linear equivalences `e₁ : E ≃L[𝕜] E'` and `e₂ : F ≃L[𝕜] F'`. -/
def mapEquiv (e₁ : E ≃L[𝕜] E') (e₂ : F ≃L[𝕜] F') :
    CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] CompletedProjectiveTensor 𝕜 E' F' :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mapL (e₁ : E →L[𝕜] E') (e₂ : F →L[𝕜] F'))
    (mapL (e₁.symm : E' →L[𝕜] E) (e₂.symm : F' →L[𝕜] F))
    (by
      rw [← mapL_comp]
      refine continuousLinearMap_ext fun x y ↦ ?_
      simp)
    (by
      rw [← mapL_comp]
      refine continuousLinearMap_ext fun x y ↦ ?_
      simp)

@[simp, grind =]
theorem mapEquiv_coe_tmul (e₁ : E ≃L[𝕜] E') (e₂ : F ≃L[𝕜] F') (x : E) (y : F) :
    mapEquiv e₁ e₂ ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) =
      ((⟨e₁ x ⊗ₜ e₂ y⟩ : ProjectiveTensor 𝕜 E' F') : CompletedProjectiveTensor 𝕜 E' F') := by
  simp [mapEquiv]

@[simp, grind =]
theorem mapEquiv_symm_coe_tmul (e₁ : E ≃L[𝕜] E') (e₂ : F ≃L[𝕜] F') (x : E') (y : F') :
    (mapEquiv e₁ e₂).symm
      ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E' F') : CompletedProjectiveTensor 𝕜 E' F') =
      ((⟨e₁.symm x ⊗ₜ e₂.symm y⟩ : ProjectiveTensor 𝕜 E F) :
        CompletedProjectiveTensor 𝕜 E F) := by
  simp [mapEquiv]

/-- Linear isometric equivalence on completed projective tensor products induced by linear
isometric equivalences `e₁ : E ≃ₗᵢ[𝕜] E'` and `e₂ : F ≃ₗᵢ[𝕜] F'`. -/
def mapIsometryEquiv (e₁ : E ≃ₗᵢ[𝕜] E') (e₂ : F ≃ₗᵢ[𝕜] F') :
    CompletedProjectiveTensor 𝕜 E F ≃ₗᵢ[𝕜] CompletedProjectiveTensor 𝕜 E' F' :=
  LinearIsometryEquiv.ofBounds
    (mapEquiv e₁.toContinuousLinearEquiv e₂.toContinuousLinearEquiv).toLinearEquiv
    (fun u ↦ by
      have h1 : ‖(e₁.toContinuousLinearEquiv : E →L[𝕜] E')‖ ≤ 1 :=
        e₁.toLinearIsometry.norm_toContinuousLinearMap_le
      have h2 : ‖(e₂.toContinuousLinearEquiv : F →L[𝕜] F')‖ ≤ 1 :=
        e₂.toLinearIsometry.norm_toContinuousLinearMap_le
      calc
        ‖mapL (e₁.toContinuousLinearEquiv : E →L[𝕜] E')
            (e₂.toContinuousLinearEquiv : F →L[𝕜] F') u‖
            ≤ ‖mapL (e₁.toContinuousLinearEquiv : E →L[𝕜] E')
                (e₂.toContinuousLinearEquiv : F →L[𝕜] F')‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ u
        _ ≤ (‖(e₁.toContinuousLinearEquiv : E →L[𝕜] E')‖ *
              ‖(e₂.toContinuousLinearEquiv : F →L[𝕜] F')‖) * ‖u‖ := by
              gcongr; exact norm_mapL_le _ _
        _ ≤ (1 * 1) * ‖u‖ := by gcongr
        _ = ‖u‖ := by ring)
    (fun v ↦ by
      have h1 : ‖(e₁.symm.toContinuousLinearEquiv : E' →L[𝕜] E)‖ ≤ 1 :=
        e₁.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      have h2 : ‖(e₂.symm.toContinuousLinearEquiv : F' →L[𝕜] F)‖ ≤ 1 :=
        e₂.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      calc
        ‖mapL (e₁.symm.toContinuousLinearEquiv : E' →L[𝕜] E)
            (e₂.symm.toContinuousLinearEquiv : F' →L[𝕜] F) v‖
            ≤ ‖mapL (e₁.symm.toContinuousLinearEquiv : E' →L[𝕜] E)
                (e₂.symm.toContinuousLinearEquiv : F' →L[𝕜] F)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ v
        _ ≤ (‖(e₁.symm.toContinuousLinearEquiv : E' →L[𝕜] E)‖ *
              ‖(e₂.symm.toContinuousLinearEquiv : F' →L[𝕜] F)‖) * ‖v‖ := by
              gcongr; exact norm_mapL_le _ _
        _ ≤ (1 * 1) * ‖v‖ := by gcongr
        _ = ‖v‖ := by ring)

@[simp, grind =]
theorem mapIsometryEquiv_coe_tmul (e₁ : E ≃ₗᵢ[𝕜] E') (e₂ : F ≃ₗᵢ[𝕜] F') (x : E) (y : F) :
    mapIsometryEquiv e₁ e₂
      ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) =
      ((⟨e₁ x ⊗ₜ e₂ y⟩ : ProjectiveTensor 𝕜 E' F') : CompletedProjectiveTensor 𝕜 E' F') := by
  change mapEquiv e₁.toContinuousLinearEquiv e₂.toContinuousLinearEquiv _ = _
  simp

@[simp, grind =]
theorem mapIsometryEquiv_symm_coe_tmul (e₁ : E ≃ₗᵢ[𝕜] E') (e₂ : F ≃ₗᵢ[𝕜] F') (x : E') (y : F') :
    (mapIsometryEquiv e₁ e₂).symm
      ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E' F') : CompletedProjectiveTensor 𝕜 E' F') =
      ((⟨e₁.symm x ⊗ₜ e₂.symm y⟩ : ProjectiveTensor 𝕜 E F) :
        CompletedProjectiveTensor 𝕜 E F) := by
  change (mapEquiv e₁.toContinuousLinearEquiv e₂.toContinuousLinearEquiv).symm _ = _
  simp

end FunctorialEquiv

section FunctorialMul

variable {𝕜 A A' B B' : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalSeminormedRing A'] [NormedSpace 𝕜 A'] [IsScalarTower 𝕜 A' A'] [SMulCommClass 𝕜 A' A']
  [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [NonUnitalSeminormedRing B'] [NormedSpace 𝕜 B'] [IsScalarTower 𝕜 B' B'] [SMulCommClass 𝕜 B' B']

/-- If `f : A →L[𝕜] A'` and `g : B →L[𝕜] B'` are multiplicative bounded linear maps, then
`mapL f g` is multiplicative on `CompletedProjectiveTensor 𝕜 A B`. -/
theorem mapL_mul (f : A →L[𝕜] A') (g : B →L[𝕜] B')
    (hf : ∀ a₁ a₂, f (a₁ * a₂) = f a₁ * f a₂) (hg : ∀ b₁ b₂, g (b₁ * b₂) = g b₁ * g b₂)
    (u v : CompletedProjectiveTensor 𝕜 A B) :
    mapL f g (u * v) = mapL f g u * mapL f g v := by
  have h1 : ∀ a₁ b₁,
      mapL f g ∘L mulBilin 𝕜 A B
        ((⟨a₁ ⊗ₜ b₁⟩ : ProjectiveTensor 𝕜 A B) : CompletedProjectiveTensor 𝕜 A B) =
      mulBilin 𝕜 A' B'
        ((⟨f a₁ ⊗ₜ g b₁⟩ : ProjectiveTensor 𝕜 A' B') : CompletedProjectiveTensor 𝕜 A' B') ∘L
        mapL f g := by
    intro a₁ b₁
    refine continuousLinearMap_ext fun a₂ b₂ ↦ ?_
    simp [hf, hg]
  have h2 :
      mapL f g ∘L (mulBilin 𝕜 A B).flip v =
      (mulBilin 𝕜 A' B').flip (mapL f g v) ∘L mapL f g := by
    refine continuousLinearMap_ext fun a₁ b₁ ↦ ?_
    simpa using congr($(h1 a₁ b₁) v)
  simpa [mul_def] using congr($h2 u)

/-- `mapEquiv e₁ e₂` is multiplicative whenever `e₁` and `e₂` are multiplicative. -/
theorem mapEquiv_mul (e₁ : A ≃L[𝕜] A') (e₂ : B ≃L[𝕜] B')
    (h₁ : ∀ a₁ a₂, e₁ (a₁ * a₂) = e₁ a₁ * e₁ a₂) (h₂ : ∀ b₁ b₂, e₂ (b₁ * b₂) = e₂ b₁ * e₂ b₂)
    (u v : CompletedProjectiveTensor 𝕜 A B) :
    mapEquiv e₁ e₂ (u * v) = mapEquiv e₁ e₂ u * mapEquiv e₁ e₂ v :=
  mapL_mul (e₁ : A →L[𝕜] A') (e₂ : B →L[𝕜] B') h₁ h₂ u v

/-- `mapIsometryEquiv e₁ e₂` is multiplicative whenever `e₁` and `e₂` are multiplicative. -/
theorem mapIsometryEquiv_mul (e₁ : A ≃ₗᵢ[𝕜] A') (e₂ : B ≃ₗᵢ[𝕜] B')
    (h₁ : ∀ a₁ a₂, e₁ (a₁ * a₂) = e₁ a₁ * e₁ a₂) (h₂ : ∀ b₁ b₂, e₂ (b₁ * b₂) = e₂ b₁ * e₂ b₂)
    (u v : CompletedProjectiveTensor 𝕜 A B) :
    mapIsometryEquiv e₁ e₂ (u * v) = mapIsometryEquiv e₁ e₂ u * mapIsometryEquiv e₁ e₂ v :=
  mapL_mul (e₁.toContinuousLinearEquiv : A →L[𝕜] A')
    (e₂.toContinuousLinearEquiv : B →L[𝕜] B') h₁ h₂ u v

end FunctorialMul

end TauCeti.CompletedProjectiveTensor
