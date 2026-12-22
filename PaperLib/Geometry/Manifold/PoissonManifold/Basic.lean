module

public import PaperLib.Geometry.Manifold.Bivector

import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# Poisson Manifolds: Lie Algebra Carrier, Hamiltonian Vector Fields, and Smooth Sharp Anchor

Let `M` be a Hausdorff boundaryless `C^∞` real manifold modeled on a finite-dimensional real
normed space `E`. This foundational module develops the algebraic Poisson Lie algebra carrier and
the pointwise-to-smooth sharp geometry determined by an algebraic Poisson bracket `B`
(`LinearMap.IsPoissonBracket`) on `C^∞⟮I, M; ℝ⟯`:

1. **Algebraic Poisson Lie algebra carrier**: `LinearMap.IsPoissonBracket.PoissonLieAlgebra` and
   `LinearMap.IsPoissonBracket.poissonLieAlgebraEquiv`, equipping any algebraic Poisson algebra with
   its `LieAlgebra R` structure matching `TauCeti.SmoothTwoForm.PoissonLieAlgebra`.
2. **Differential locality and Hamiltonian vector fields**: via
   `TauCeti.derivationEquivSmoothVectorField` and `PaperLib.Geometry.Manifold.Bivector`, each
   smooth function `f` induces `hamiltonianVectorField` satisfying `[X_f, X_g] = X_{B f g}` and
   differential locality `apply_congr_of_mvfderiv_eq`.
3. **Smooth sharp anchor, Poisson bivector, and characteristic distribution**: pointwise
   `sharpAt` and `bivectorAt`, smooth homomorphism-bundle section `sharpSection`,
   `characteristicDist`, and center characterizations `mem_poissonCenter_tfae`.

## Main declarations

- `LinearMap.IsPoissonBracket.PoissonLieAlgebra`,
  `LinearMap.IsPoissonBracket.poissonLieAlgebraEquiv`.
- `LinearMap.IsPoissonBracket.apply_congr_of_mvfderiv_eq`,
  `LinearMap.IsPoissonBracket.hamiltonianVectorField`,
  `LinearMap.IsPoissonBracket.mlieBracket_hamiltonianVectorField`.
- `LinearMap.IsPoissonBracket.sharpAt`, `LinearMap.IsPoissonBracket.bivectorAt`,
  `LinearMap.IsPoissonBracket.contMDiff_sharpAt`, `LinearMap.IsPoissonBracket.sharpSection`,
  `LinearMap.IsPoissonBracket.characteristicDist`,
  `LinearMap.IsPoissonBracket.mem_poissonCenter_tfae`.

## References

* C. Sardón, X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*,
  arXiv:2510.08307 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Algebraic Poisson Lie algebra carrier -/

namespace LinearMap

section LieAlgebraCarrier
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P}

/-- Lie `R`-algebra type synonym of `P` equipped with `⁅f, g⁆ = B f g`, matching
`TauCeti.SmoothTwoForm.PoissonLieAlgebra`. -/
@[expose] def IsPoissonBracket.PoissonLieAlgebra (_hB : B.IsPoissonBracket) : Type _ := P

namespace IsPoissonBracket.PoissonLieAlgebra
variable {hB : B.IsPoissonBracket}

/-- Additive group structure on `hB.PoissonLieAlgebra` inherited from `P`. -/
instance instAddCommGroup : AddCommGroup hB.PoissonLieAlgebra :=
  inferInstanceAs (AddCommGroup P)

/-- `R`-module structure on `hB.PoissonLieAlgebra` inherited from `P`. -/
instance instModule : Module R hB.PoissonLieAlgebra :=
  inferInstanceAs (Module R P)

end IsPoissonBracket.PoissonLieAlgebra

/-- Canonical `R`-linear equivalence identifying `hB.PoissonLieAlgebra` with `P`. -/
def IsPoissonBracket.poissonLieAlgebraEquiv (hB : B.IsPoissonBracket) :
    hB.PoissonLieAlgebra ≃ₗ[R] P :=
  LinearEquiv.refl R P

namespace IsPoissonBracket.PoissonLieAlgebra
variable {hB : B.IsPoissonBracket}

/-- Lie bracket `⁅x, y⁆ = B x y` on `hB.PoissonLieAlgebra`. -/
instance instBracket : Bracket hB.PoissonLieAlgebra hB.PoissonLieAlgebra where
  bracket x y := hB.poissonLieAlgebraEquiv.symm
    (B (hB.poissonLieAlgebraEquiv x) (hB.poissonLieAlgebraEquiv y))

/-- Two elements of `hB.PoissonLieAlgebra` are equal when their images under
`hB.poissonLieAlgebraEquiv` agree. -/
@[ext] theorem ext {x y : hB.PoissonLieAlgebra}
    (h : hB.poissonLieAlgebraEquiv x = hB.poissonLieAlgebraEquiv y) : x = y :=
  hB.poissonLieAlgebraEquiv.injective h

/-- Equality in `hB.PoissonLieAlgebra` is equivalent to equality under
`hB.poissonLieAlgebraEquiv`. -/
add_decl_doc IsPoissonBracket.PoissonLieAlgebra.ext_iff

end IsPoissonBracket.PoissonLieAlgebra

/-- Under `hB.poissonLieAlgebraEquiv`, the Lie bracket on `hB.PoissonLieAlgebra` is `B`. -/
@[simp, grind =] theorem IsPoissonBracket.poissonLieAlgebraEquiv_lie
    (hB : B.IsPoissonBracket) (x y : hB.PoissonLieAlgebra) :
    hB.poissonLieAlgebraEquiv ⁅x, y⁆ =
      B (hB.poissonLieAlgebraEquiv x) (hB.poissonLieAlgebraEquiv y) := by rfl

/-- Applying `hB.poissonLieAlgebraEquiv.symm` converts `B f g` into the Lie bracket on
`hB.PoissonLieAlgebra`. -/
@[simp, grind =] theorem IsPoissonBracket.lie_poissonLieAlgebraEquiv_symm
    (hB : B.IsPoissonBracket) (f g : P) :
    ⁅hB.poissonLieAlgebraEquiv.symm f, hB.poissonLieAlgebraEquiv.symm g⁆ =
      hB.poissonLieAlgebraEquiv.symm (B f g) := by rfl

namespace IsPoissonBracket.PoissonLieAlgebra
variable {hB : B.IsPoissonBracket}

/-- Lie ring structure on `hB.PoissonLieAlgebra` given by `B`. -/
instance instLieRing : LieRing hB.PoissonLieAlgebra where
  add_lie x y z := by
    ext
    simp only [poissonLieAlgebraEquiv_lie, map_add, LinearMap.add_apply]
  lie_add x y z := by
    ext
    simp only [poissonLieAlgebraEquiv_lie, map_add]
  lie_self x := by
    ext
    simp only [poissonLieAlgebraEquiv_lie, hB.apply_self, map_zero]
  leibniz_lie x y z := by
    ext
    simp only [poissonLieAlgebraEquiv_lie, map_add]
    exact hB.leibniz_bracket _ _ _

/-- Lie `R`-algebra structure on `hB.PoissonLieAlgebra`. -/
instance instLieAlgebra : LieAlgebra R hB.PoissonLieAlgebra where
  lie_smul r x y := by
    ext
    simp only [poissonLieAlgebraEquiv_lie, map_smul]

end IsPoissonBracket.PoissonLieAlgebra

end LieAlgebraCarrier

/-! ### Hamiltonian vector fields, differential locality, and the smooth sharp bundle map -/

section SharpAndHamiltonian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- **Differential locality of a Poisson bracket**: `(B f g) x` depends only on
`(mvfderiv I f x, mvfderiv I g x)`. -/
theorem IsPoissonBracket.apply_congr_of_mvfderiv_eq (hB : B.IsPoissonBracket) {x : M}
    {f₁ f₂ g₁ g₂ : C^∞⟮I, M; ℝ⟯}
    (hf : mvfderiv I f₁ x = mvfderiv I f₂ x) (hg : mvfderiv I g₁ x = mvfderiv I g₂ x) :
    B f₁ g₁ x = B f₂ g₂ x :=
  hB.isAlternatingBiderivation.apply_congr_mvfderiv hf hg

/-- If `mvfderiv I g x = 0`, then `(B f g) x = 0`. -/
theorem IsPoissonBracket.apply_eq_zero_of_mvfderiv_right_eq_zero (hB : B.IsPoissonBracket) {x : M}
    (f : C^∞⟮I, M; ℝ⟯) {g : C^∞⟮I, M; ℝ⟯} (hg : mvfderiv I g x = 0) : B f g x = 0 :=
  hB.isAlternatingBiderivation.apply_eq_zero_of_mvfderiv_right_eq_zero f hg

/-- If `mvfderiv I f x = 0`, then `(B f g) x = 0`. -/
theorem IsPoissonBracket.apply_eq_zero_of_mvfderiv_left_eq_zero (hB : B.IsPoissonBracket) {x : M}
    {f : C^∞⟮I, M; ℝ⟯} (hf : mvfderiv I f x = 0) (g : C^∞⟮I, M; ℝ⟯) : B f g x = 0 :=
  hB.isAlternatingBiderivation.apply_eq_zero_of_mvfderiv_left_eq_zero hf g

/-- Smooth Hamiltonian vector field `X_f` corresponding to `g ↦ B f g` under
`TauCeti.derivationEquivSmoothVectorField`. -/
noncomputable def IsPoissonBracket.hamiltonianVectorField (hB : B.IsPoissonBracket) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (derivationEquivSmoothVectorField.restrictScalars ℝ).toLinearMap ∘ₗ hB.hamiltonianDerivation

/-- Definitional formula for `IsPoissonBracket.hamiltonianVectorField`. -/
theorem IsPoissonBracket.hamiltonianVectorField_def (hB : B.IsPoissonBracket)
    (f : C^∞⟮I, M; ℝ⟯) : hB.hamiltonianVectorField f =
      derivationEquivSmoothVectorField (hB.hamiltonianDerivation f) := by rfl

/-- Differentiating `g` along `hB.hamiltonianVectorField f` recovers `B f g`. -/
@[grind =] theorem IsPoissonBracket.mvfderiv_hamiltonianVectorField
    (hB : B.IsPoissonBracket) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I g x (hB.hamiltonianVectorField f x) = B f g x := by
  rw [hamiltonianVectorField_def, Derivation.derivationEquivSmoothVectorField_apply_apply,
    Derivation.mvfderiv_vectorField, hB.hamiltonianDerivation_apply]

/-- Applying `mfderiv` of `g` to `hB.hamiltonianVectorField f x` recovers `B f g x`. -/
@[simp, grind =] theorem IsPoissonBracket.mfderiv_hamiltonianVectorField
    (hB : B.IsPoissonBracket) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    mfderiv I 𝓘(ℝ, ℝ) g x (hB.hamiltonianVectorField f x) = B f g x := by
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, hB.mvfderiv_hamiltonianVectorField]

/-- Leibniz rule `X_{f g} = f • X_g + g • X_f` for Hamiltonian vector fields. -/
theorem IsPoissonBracket.hamiltonianVectorField_mul (hB : B.IsPoissonBracket)
    (f g : C^∞⟮I, M; ℝ⟯) : hB.hamiltonianVectorField (f * g) =
      f • hB.hamiltonianVectorField g + g • hB.hamiltonianVectorField f := by
  have hd : hB.hamiltonianDerivation (f * g) =
      f • hB.hamiltonianDerivation g + g • hB.hamiltonianDerivation f := by
    ext k; simp only [hB.hamiltonianDerivation_apply, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hB.leibniz_left, mul_comm (B f k) g]
  rw [hamiltonianVectorField_def, hd, map_add, map_smul, map_smul,
    ← hamiltonianVectorField_def, ← hamiltonianVectorField_def]

/-- The Hamiltonian vector field of the constant function `1` vanishes. -/
@[simp] theorem IsPoissonBracket.hamiltonianVectorField_one (hB : B.IsPoissonBracket) :
    hB.hamiltonianVectorField 1 = 0 := by
  ext x; apply tangentToPointDerivation_injective x; ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    hB.mvfderiv_hamiltonianVectorField, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero,
    hB.apply_one_left, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- The Hamiltonian vector field of any constant function `algebraMap ℝ _ r` vanishes. -/
@[simp] theorem IsPoissonBracket.hamiltonianVectorField_algebraMap (hB : B.IsPoissonBracket)
    (r : ℝ) : hB.hamiltonianVectorField (algebraMap ℝ C^∞⟮I, M; ℝ⟯ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hB.hamiltonianVectorField_one, smul_zero]

/-- The manifold Lie bracket of two Hamiltonian vector fields is `[X_f, X_g] = X_{B f g}`. -/
theorem IsPoissonBracket.mlieBracket_hamiltonianVectorField (hB : B.IsPoissonBracket)
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    mlieBracket I (hB.hamiltonianVectorField f) (hB.hamiltonianVectorField g) x =
      hB.hamiltonianVectorField (B f g) x := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, hamiltonianVectorField_def,
    Derivation.coe_derivationEquivSmoothVectorField,
    Derivation.coe_derivationEquivSmoothVectorField,
    Derivation.derivationEquivSmoothVectorField_apply_apply,
    ← Derivation.vectorField_lie, hB.commutator_hamiltonianDerivation]

/-- Pointwise cotangent-to-tangent sharp map `π♯_x` sending `df_x` to `X_f(x)`. -/
noncomputable def IsPoissonBracket.sharpAt (hB : B.IsPoissonBracket) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  hB.isAlternatingBiderivation.sharpAt x

/-- Evaluating `hB.sharpAt x` on `df_x` yields the Hamiltonian vector field `X_f(x)`. -/
@[simp, grind =] theorem IsPoissonBracket.sharpAt_mvfderiv (hB : B.IsPoissonBracket)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : hB.sharpAt x (mvfderiv I f x) = hB.hamiltonianVectorField f x :=
  (hB.isAlternatingBiderivation.sharpAt_mvfderiv f x).trans <| by
    rw [hamiltonianVectorField_def, Derivation.derivationEquivSmoothVectorField_apply_apply]
    congr 1; exact Derivation.ext fun g ↦ by
      rw [IsAlternatingBiderivation.rightDerivation_apply, hB.hamiltonianDerivation_apply]

/-- Uniqueness of `hB.sharpAt x` from its values on differentials `mvfderiv I f x`. -/
theorem IsPoissonBracket.eq_sharpAt_of_mvfderiv (hB : B.IsPoissonBracket) (x : M)
    (S : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x)
    (hS : ∀ f : C^∞⟮I, M; ℝ⟯, S (mvfderiv I f x) = hB.hamiltonianVectorField f x) :
    S = hB.sharpAt x :=
  hB.isAlternatingBiderivation.eq_sharpAt_of_mvfderiv x S fun f ↦
    (hS f).trans <| by
      rw [hamiltonianVectorField_def, Derivation.derivationEquivSmoothVectorField_apply_apply]
      congr 1; exact Derivation.ext fun g ↦ by
        rw [hB.hamiltonianDerivation_apply, IsAlternatingBiderivation.rightDerivation_apply]

/-- Skew-adjointness `β (π♯_x α) = -α (π♯_x β)` of the sharp map on `T^*_x M`. -/
theorem IsPoissonBracket.sharpAt_skew (hB : B.IsPoissonBracket) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : β (hB.sharpAt x α) = -α (hB.sharpAt x β) :=
  hB.isAlternatingBiderivation.sharpAt_skew x α β

/-- Diagonal vanishing `α (π♯_x α) = 0` of the Poisson sharp map on `T^*_x M`. -/
@[simp] theorem IsPoissonBracket.apply_sharpAt_self (hB : B.IsPoissonBracket) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : α (hB.sharpAt x α) = 0 :=
  hB.isAlternatingBiderivation.apply_sharpAt_self x α

/-- Pointwise continuous bilinear Poisson bivector `π_x(α, β) = β(π♯_x(α))`. -/
noncomputable def IsPoissonBracket.bivectorAt (hB : B.IsPoissonBracket) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  hB.isAlternatingBiderivation.bivectorAt x

/-- Evaluation formula `hB.bivectorAt x α β = β (hB.sharpAt x α)` for the Poisson bivector. -/
@[simp, grind =] theorem IsPoissonBracket.bivectorAt_apply (hB : B.IsPoissonBracket) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : hB.bivectorAt x α β = β (hB.sharpAt x α) :=
  hB.isAlternatingBiderivation.bivectorAt_apply x α β

/-- Evaluating `hB.bivectorAt x` on differentials `(df_x, dg_x)` recovers `B f g x`. -/
@[grind =] theorem IsPoissonBracket.bivectorAt_mvfderiv (hB : B.IsPoissonBracket)
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    hB.bivectorAt x (mvfderiv I f x) (mvfderiv I g x) = B f g x :=
  hB.isAlternatingBiderivation.bivectorAt_mvfderiv f g x

/-- Skew-symmetry `π_x(α, β) = -π_x(β, α)` of the pointwise Poisson bivector. -/
theorem IsPoissonBracket.bivectorAt_skew (hB : B.IsPoissonBracket) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : hB.bivectorAt x α β = -hB.bivectorAt x β α :=
  hB.isAlternatingBiderivation.bivectorAt_skew x α β

/-- Diagonal vanishing `π_x(α, α) = 0` of the pointwise Poisson bivector. -/
theorem IsPoissonBracket.bivectorAt_self (hB : B.IsPoissonBracket) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : hB.bivectorAt x α α = 0 :=
  hB.isAlternatingBiderivation.bivectorAt_self x α

/-- **Smoothness of the sharp bundle map**: `x ↦ hB.sharpAt x` is `C^∞` in `Hom(T^* M, T M)`. -/
theorem IsPoissonBracket.contMDiff_sharpAt (hB : B.IsPoissonBracket) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] TangentSpace I y) x
        (hB.sharpAt x)) :=
  hB.isAlternatingBiderivation.contMDiff_sharpAt

/-- Smooth homomorphism-bundle section `π♯` of `Hom(T^* M, T M)` associated to `B`. -/
noncomputable def IsPoissonBracket.sharpSection (hB : B.IsPoissonBracket) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] E,
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x⟯ :=
  hB.isAlternatingBiderivation.sharpSection

/-- Evaluating `hB.sharpSection` at `x : M` on `α : T^*_x M` returns `hB.sharpAt x α`. -/
@[simp, grind =] theorem IsPoissonBracket.sharpSection_apply (hB : B.IsPoissonBracket) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : hB.sharpSection x α = hB.sharpAt x α :=
  hB.isAlternatingBiderivation.sharpSection_apply x α

/-- Characteristic distribution `D_π(x) = im(π♯_x) ≤ TangentSpace I x` at `x : M`. -/
noncomputable def IsPoissonBracket.characteristicDist (hB : B.IsPoissonBracket) (x : M) :
    Submodule ℝ (TangentSpace I x) := LinearMap.range (hB.sharpAt x).toLinearMap

/-- Membership criterion for `hB.characteristicDist x`: `v ∈ D_π(x)` iff `v = π♯_x α` for some
covector `α`. -/
@[simp, grind =] theorem IsPoissonBracket.mem_characteristicDist_iff (hB : B.IsPoissonBracket)
    {x : M} {v : TangentSpace I x} :
    v ∈ hB.characteristicDist x ↔ ∃ α : TangentSpace I x →L[ℝ] ℝ, hB.sharpAt x α = v := Iff.rfl

/-- `v ∈ hB.characteristicDist x` iff `v = X_f(x)` for some `f : C^∞⟮I, M; ℝ⟯`. -/
theorem IsPoissonBracket.mem_characteristicDist_iff_exists_hamiltonianVectorField
    (hB : B.IsPoissonBracket) {x : M} {v : TangentSpace I x} :
    v ∈ hB.characteristicDist x ↔ ∃ f : C^∞⟮I, M; ℝ⟯, hB.hamiltonianVectorField f x = v := by
  rw [mem_characteristicDist_iff]
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨mvfderiv I f x, (hB.sharpAt_mvfderiv f x).trans hf⟩⟩
  obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  exact ⟨f, (hB.sharpAt_mvfderiv f x).symm.trans hα⟩

/-- `f ∈ hB.poissonCenter` iff its smooth Hamiltonian vector field vanishes identically. -/
theorem IsPoissonBracket.mem_poissonCenter_iff_hamiltonianVectorField_eq_zero
    (hB : B.IsPoissonBracket) {f : C^∞⟮I, M; ℝ⟯} :
    f ∈ hB.poissonCenter ↔ hB.hamiltonianVectorField f = 0 := by
  rw [hB.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero, hamiltonianVectorField_def]
  exact derivationEquivSmoothVectorField.map_eq_zero_iff.symm

/-- `f ∈ hB.poissonCenter` iff `mvfderiv I f x` annihilates `hB.characteristicDist x` everywhere. -/
theorem IsPoissonBracket.mem_poissonCenter_iff_characteristicDist_le_ker
    (hB : B.IsPoissonBracket) {f : C^∞⟮I, M; ℝ⟯} : f ∈ hB.poissonCenter ↔
      ∀ x : M, hB.characteristicDist x ≤ LinearMap.ker (mvfderiv I f x).toLinearMap := by
  rw [hB.mem_poissonCenter_iff]
  refine ⟨fun hf x v hv ↦ ?_, fun h g ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hB.mem_characteristicDist_iff_exists_hamiltonianVectorField.mp hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hB.mvfderiv_hamiltonianVectorField,
      hB.skew g f, ContMDiffMap.coe_neg, Pi.neg_apply, hf g, ContMDiffMap.coe_zero,
      Pi.zero_apply, neg_zero]
  · have h0 : mvfderiv I f x (hB.hamiltonianVectorField g x) = 0 :=
      h x (hB.mem_characteristicDist_iff_exists_hamiltonianVectorField.mpr ⟨g, rfl⟩)
    rw [hB.mvfderiv_hamiltonianVectorField] at h0
    rw [hB.skew f g, ContMDiffMap.coe_neg, Pi.neg_apply, h0, neg_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]

/-- `List.TFAE` summary of the geometric characterizations of `f ∈ hB.poissonCenter`. -/
theorem IsPoissonBracket.mem_poissonCenter_tfae (hB : B.IsPoissonBracket) (f : C^∞⟮I, M; ℝ⟯) :
    [f ∈ hB.poissonCenter, hB.hamiltonianVectorField f = 0,
      ∀ x : M, hB.characteristicDist x ≤ LinearMap.ker (mvfderiv I f x).toLinearMap].TFAE := by
  tfae_have 1 ↔ 2 := hB.mem_poissonCenter_iff_hamiltonianVectorField_eq_zero
  tfae_have 1 ↔ 3 := hB.mem_poissonCenter_iff_characteristicDist_le_ker
  tfae_finish

end SharpAndHamiltonian

end LinearMap
