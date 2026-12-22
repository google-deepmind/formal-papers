module

public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Hamiltonian.LieAlgebra

import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# Smooth Poisson Maps, Symplectic Realization, and Euclidean Separation Witnesses

Building on `PaperLib.Geometry.Manifold.PoissonManifold.Basic`, this module develops:

1. **Smooth Poisson maps**: `LinearMap.IsPoissonSmoothMap` with `List.TFAE` criteria
   (`LinearMap.IsPoissonBracket.isPoissonSmoothMap_tfae`) relating pullback of brackets,
   `mfderiv`-relatedness of Hamiltonian vector fields, and covariance of `sharpAt`.
2. **Symplectic bridge**: `TauCeti.SmoothTwoForm.symplecticPoissonBracket` and
   `TauCeti.SmoothTwoForm.symplecticPoissonLieEquiv` identifying closed nondegenerate two-forms
   with `TauCeti.SmoothTwoForm.PoissonLieAlgebra`.
3. **Darboux on `ℝ²` versus `𝔰𝔬(3)*` Lie–Poisson on `ℝ³`**: explicit separation witnesses
   comparing `EuclideanSpace.darbouxPoissonBracket` (`characteristicDist = ⊤`, constant center)
   against `EuclideanSpace.so3LiePoissonBracket` (`characteristicDist 0 = ⊥`,
   `EuclideanSpace.so3QuadraticCasimir`).

## Main declarations

- `LinearMap.IsPoissonSmoothMap`, `LinearMap.isPoissonSmoothMap_iff`,
  `LinearMap.isPoissonSmoothMap_id`, `LinearMap.IsPoissonSmoothMap.comp`,
  `LinearMap.IsPoissonBracket.isPoissonSmoothMap_tfae`.
- `TauCeti.SmoothTwoForm.symplecticPoissonBracket`,
  `TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket`,
  `TauCeti.SmoothTwoForm.hamiltonianVectorField_symplecticPoissonBracket`,
  `TauCeti.SmoothTwoForm.symplecticPoissonLieEquiv`.
- `EuclideanSpace.darbouxPoissonBracket`, `EuclideanSpace.characteristicDist_darbouxPoissonBracket`,
  `EuclideanSpace.poissonCenter_darbouxPoissonBracket`, `EuclideanSpace.so3LiePoissonBracket`,
  `EuclideanSpace.so3QuadraticCasimir`,
  `EuclideanSpace.characteristicDist_so3LiePoissonBracket_zero`,
  `EuclideanSpace.exists_isPoissonSmoothMap_and_exists_not_isPoissonSmoothMap`.

## References

* Efstratios Stratoglou, Leonardo Colombo, Tomoki Ohsawa, *Optimal Control with Broken Symmetry
  of Multi-Agent Systems on Lie Groups*, arXiv:2204.06050 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Smooth Poisson maps and the symplectic bridge -/

namespace LinearMap

section PoissonSmoothMaps
variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]

/-- A smooth map `φ : C^∞⟮J, N; I, M⟯` is a smooth Poisson map if `compRightAlgHom ℝ ℝ φ` is a
Poisson `ℝ`-algebra morphism from `B_M` to `B_N`. -/
def IsPoissonSmoothMap (B_M : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (B_N : C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯) (φ : C^∞⟮J, N; I, M⟯) : Prop :=
  IsPoissonAlgHom B_M B_N (ContMDiffMap.compRightAlgHom ℝ ℝ φ)

/-- Pullback characterization of a smooth Poisson map: `B_N (f ∘ φ) (g ∘ φ) = (B_M f g) ∘ φ`. -/
@[simp, grind =] theorem isPoissonSmoothMap_iff
    (B_M : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (B_N : C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯) (φ : C^∞⟮J, N; I, M⟯) :
    IsPoissonSmoothMap B_M B_N φ ↔
      ∀ f g : C^∞⟮I, M; ℝ⟯, B_N (f.comp φ) (g.comp φ) = (B_M f g).comp φ := by
  exact (isPoissonAlgHom_iff _ _ _).trans <|
    forall₂_congr fun _ _ ↦ by simp only [ContMDiffMap.compRightAlgHom_apply, eq_comm]

/-- The identity smooth map is a smooth Poisson map. -/
theorem isPoissonSmoothMap_id (B_M : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) :
    IsPoissonSmoothMap B_M B_M (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) := by
  change IsPoissonAlgHom B_M B_M _
  rw [ContMDiffMap.compRightAlgHom_id]; exact isPoissonAlgHom_id B_M

/-- Composition of smooth Poisson maps is a smooth Poisson map. -/
theorem IsPoissonSmoothMap.comp
    {B_M : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    {B_N : C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯}
    {B_P : C^∞⟮K, P; ℝ⟯ →ₗ[ℝ] C^∞⟮K, P; ℝ⟯ →ₗ[ℝ] C^∞⟮K, P; ℝ⟯}
    {φ : C^∞⟮J, N; I, M⟯} {ψ : C^∞⟮K, P; J, N⟯}
    (hφ : IsPoissonSmoothMap B_M B_N φ) (hψ : IsPoissonSmoothMap B_N B_P ψ) :
    IsPoissonSmoothMap B_M B_P (φ.comp ψ) := by
  change IsPoissonAlgHom B_M B_P _
  rw [ContMDiffMap.compRightAlgHom_comp]; exact IsPoissonAlgHom.comp hψ hφ

section Criteria
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N]
  {B_M : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
  {B_N : C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯}

/-- `φ` is a smooth Poisson map iff `mfderiv J I φ y (X_{f ∘ φ}(y)) = X_f(φ y)` for all `f, y`. -/
theorem IsPoissonBracket.isPoissonSmoothMap_iff_mfderiv_hamiltonianVectorField
    (hB_M : B_M.IsPoissonBracket) (hB_N : B_N.IsPoissonBracket) (φ : C^∞⟮J, N; I, M⟯) :
    IsPoissonSmoothMap B_M B_N φ ↔ ∀ (f : C^∞⟮I, M; ℝ⟯) (y : N),
      mfderiv J I φ y (hB_N.hamiltonianVectorField (f.comp φ) y) =
        hB_M.hamiltonianVectorField f (φ y) := by
  rw [isPoissonSmoothMap_iff]; constructor
  · intro h f y; apply tangentToPointDerivation_injective (φ y); ext (g : C^∞⟮I, M; ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      hB_M.mvfderiv_hamiltonianVectorField]
    have hchain := mvfderiv_comp y (g.contMDiff.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))
    have happ := congrArg (· (hB_N.hamiltonianVectorField (f.comp φ) y)) hchain.symm
    rw [ContinuousLinearMap.comp_apply, show ⇑g ∘ ⇑φ = ⇑(g.comp φ) from rfl,
      hB_N.mvfderiv_hamiltonianVectorField] at happ
    exact happ.trans (congrArg (· y) (h f g))
  · intro h f g; ext y
    have hchain := mvfderiv_comp y (g.contMDiff.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))
    calc B_N (f.comp φ) (g.comp φ) y
        = mvfderiv J (g.comp φ) y (hB_N.hamiltonianVectorField (f.comp φ) y) :=
            (hB_N.mvfderiv_hamiltonianVectorField (f.comp φ) (g.comp φ) y).symm
      _ = mvfderiv I g (φ y) (mfderiv J I φ y (hB_N.hamiltonianVectorField (f.comp φ) y)) := by
            rw [show ⇑(g.comp φ) = ⇑g ∘ ⇑φ from rfl, hchain, ContinuousLinearMap.comp_apply]
      _ = B_M f g (φ y) := by rw [h f y, hB_M.mvfderiv_hamiltonianVectorField]

/-- `φ` is a smooth Poisson map iff `mfderiv J I φ y` intertwines `sharpAt` at every `y : N`. -/
theorem IsPoissonBracket.isPoissonSmoothMap_iff_sharpAt
    (hB_M : B_M.IsPoissonBracket) (hB_N : B_N.IsPoissonBracket) (φ : C^∞⟮J, N; I, M⟯) :
    IsPoissonSmoothMap B_M B_N φ ↔ ∀ (y : N) (α : TangentSpace I (φ y) →L[ℝ] ℝ),
      mfderiv J I φ y (hB_N.sharpAt y (α.comp (mfderiv J I φ y))) = hB_M.sharpAt (φ y) α := by
  rw [hB_M.isPoissonSmoothMap_iff_mfderiv_hamiltonianVectorField hB_N φ]; constructor
  · intro h y α; obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) (φ y) (0 : ℝ) α
    have hchain := mvfderiv_comp y (f.contMDiff.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))
    rw [← hchain, show ⇑f ∘ ⇑φ = ⇑(f.comp φ) from rfl, hB_N.sharpAt_mvfderiv,
      hB_M.sharpAt_mvfderiv]; exact h f y
  · intro h f y
    have hchain := mvfderiv_comp y (f.contMDiff.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))
    rw [← hB_N.sharpAt_mvfderiv, ← hB_M.sharpAt_mvfderiv, show ⇑(f.comp φ) = ⇑f ∘ ⇑φ from rfl,
      hchain]; exact h y (mvfderiv I f (φ y))

/-- **Smooth Poisson map criteria (`List.TFAE`)**: equivalence of bracket pullback,
`mfderiv`-relatedness of Hamiltonian vector fields, and covariance of `sharpAt`. -/
theorem IsPoissonBracket.isPoissonSmoothMap_tfae
    (hB_M : B_M.IsPoissonBracket) (hB_N : B_N.IsPoissonBracket) (φ : C^∞⟮J, N; I, M⟯) :
    [IsPoissonSmoothMap B_M B_N φ, ∀ (f : C^∞⟮I, M; ℝ⟯) (y : N),
        mfderiv J I φ y (hB_N.hamiltonianVectorField (f.comp φ) y) =
          hB_M.hamiltonianVectorField f (φ y), ∀ (y : N) (α : TangentSpace I (φ y) →L[ℝ] ℝ),
        mfderiv J I φ y (hB_N.sharpAt y (α.comp (mfderiv J I φ y))) =
          hB_M.sharpAt (φ y) α].TFAE := by
  tfae_have 1 ↔ 2 := hB_M.isPoissonSmoothMap_iff_mfderiv_hamiltonianVectorField hB_N φ
  tfae_have 1 ↔ 3 := hB_M.isPoissonSmoothMap_iff_sharpAt hB_N φ
  tfae_finish

end Criteria

end PoissonSmoothMaps

end LinearMap

namespace TauCeti.SmoothTwoForm

section SymplecticBridge
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Bundled `ℝ`-bilinear Poisson bracket on `C^∞⟮I, M; ℝ⟯` of a nondegenerate two-form `σ`. -/
noncomputable def symplecticPoissonBracket (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦ ⟨σ.poissonBracket f g, hσ.contMDiff_poissonBracket le_rfl
        (f.contMDiff.of_le (by simp)) (g.contMDiff.of_le (by simp))⟩
      map_add' := fun g₁ g₂ ↦ ContMDiffMap.ext fun x ↦ σ.poissonBracket_add_right
        (g₁.contMDiff.mdifferentiableAt (by simp)) (g₂.contMDiff.mdifferentiableAt (by simp))
      map_smul' := fun r g ↦ ContMDiffMap.ext fun x ↦ σ.poissonBracket_const_smul_right r x }
  map_add' f₁ f₂ := LinearMap.ext fun _ ↦ ContMDiffMap.ext fun x ↦ σ.poissonBracket_add_left
    (f₁.contMDiff.mdifferentiableAt (by simp)) (f₂.contMDiff.mdifferentiableAt (by simp))
  map_smul' r _ := LinearMap.ext fun _ ↦ ContMDiffMap.ext fun x ↦
    σ.poissonBracket_const_smul_left r x

/-- Pointwise evaluation formula `symplecticPoissonBracket σ hσ f g x = σ.poissonBracket f g x`. -/
@[simp, grind =] theorem symplecticPoissonBracket_apply (σ : SmoothTwoForm I M)
    (hσ : σ.IsNondegenerate) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    symplecticPoissonBracket σ hσ f g x = σ.poissonBracket f g x := by rfl

/-- Every closed nondegenerate smooth two-form `σ` induces a Poisson bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem isPoissonBracket_symplecticPoissonBracket (σ : SmoothTwoForm I M)
    (hσ_closed : σ.IsClosed) (hσ_nondeg : σ.IsNondegenerate) :
    (symplecticPoissonBracket σ hσ_nondeg).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ ContMDiffMap.ext (σ.poissonBracket_self f),
    fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · have hgh : ⇑(symplecticPoissonBracket σ hσ_nondeg g h) = σ.poissonBracket g h := rfl
    have hhf : ⇑(symplecticPoissonBracket σ hσ_nondeg h f) = σ.poissonBracket h f := rfl
    have hfg : ⇑(symplecticPoissonBracket σ hσ_nondeg f g) = σ.poissonBracket f g := rfl
    rw [ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply, Pi.add_apply,
      symplecticPoissonBracket_apply, symplecticPoissonBracket_apply,
      symplecticPoissonBracket_apply, hgh, hhf, hfg, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact hσ_nondeg.poissonBracket_jacobi hσ_closed (f.contMDiff.of_le (by simp))
      (g.contMDiff.of_le (by simp)) (h.contMDiff.of_le (by simp)) x
  · rw [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.mul_apply, Pi.mul_apply, symplecticPoissonBracket_apply, symplecticPoissonBracket_apply,
      symplecticPoissonBracket_apply, σ.poissonBracket_eq_neg_mvfderiv,
      σ.poissonBracket_eq_neg_mvfderiv, σ.poissonBracket_eq_neg_mvfderiv,
      ContMDiffMap.coe_mul, mvfderiv_mul (g.contMDiff.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- On a Hausdorff boundaryless manifold, the Poisson-algebra Hamiltonian vector field of
`symplecticPoissonBracket σ hσ_nondeg` is `-σ.hamiltonianVectorField f`. -/
theorem hamiltonianVectorField_symplecticPoissonBracket [T2Space M] [BoundarylessManifold I M]
    (σ : SmoothTwoForm I M) (hσ_closed : σ.IsClosed) (hσ_nondeg : σ.IsNondegenerate)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (isPoissonBracket_symplecticPoissonBracket σ hσ_closed hσ_nondeg).hamiltonianVectorField f x =
      -σ.hamiltonianVectorField f x := by
  apply tangentToPointDerivation_injective x; ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    LinearMap.IsPoissonBracket.mvfderiv_hamiltonianVectorField, map_neg,
    symplecticPoissonBracket_apply, σ.poissonBracket_eq_neg_mvfderiv]

/-- Canonical Lie `ℝ`-algebra isomorphism between the algebraic Poisson Lie algebra of
`symplecticPoissonBracket σ hσ.isNondegenerate` and `σ.PoissonLieAlgebra hσ`. -/
noncomputable def symplecticPoissonLieEquiv (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    (isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
        hσ.isNondegenerate).PoissonLieAlgebra ≃ₗ⁅ℝ⁆ σ.PoissonLieAlgebra hσ :=
  { (isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
        hσ.isNondegenerate).poissonLieAlgebraEquiv.trans (σ.poissonLieAlgebraEquiv hσ).symm with
    map_lie' := fun {f g} ↦ SmoothTwoForm.PoissonLieAlgebra.ext fun x ↦ by
      simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        LinearMap.IsPoissonBracket.poissonLieAlgebraEquiv_lie, poissonLieAlgebraEquiv_lie_apply,
        symplecticPoissonBracket_apply] }

/-- `symplecticPoissonLieEquiv σ hσ` preserves the underlying smooth function in `C^∞⟮I, M; ℝ⟯`. -/
@[simp, grind =] theorem poissonLieAlgebraEquiv_symplecticPoissonLieEquiv
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (f : (isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
      hσ.isNondegenerate).PoissonLieAlgebra) :
    σ.poissonLieAlgebraEquiv hσ (symplecticPoissonLieEquiv σ hσ f) =
      (isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
        hσ.isNondegenerate).poissonLieAlgebraEquiv f :=
  (σ.poissonLieAlgebraEquiv hσ).apply_symm_apply
    ((isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
      hσ.isNondegenerate).poissonLieAlgebraEquiv f)

/-- `(symplecticPoissonLieEquiv σ hσ).symm` preserves the underlying smooth function in
`C^∞⟮I, M; ℝ⟯`. -/
@[simp, grind =] theorem symplecticPoissonLieEquiv_symm_apply (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) (f : σ.PoissonLieAlgebra hσ) :
    (isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
        hσ.isNondegenerate).poissonLieAlgebraEquiv ((symplecticPoissonLieEquiv σ hσ).symm f) =
      σ.poissonLieAlgebraEquiv hσ f := by
  rw [← poissonLieAlgebraEquiv_symplecticPoissonLieEquiv, LieEquiv.apply_symm_apply]

end SymplecticBridge

end TauCeti.SmoothTwoForm

/-! ### Darboux on `ℝ²` versus `𝔰𝔬(3)*` Lie–Poisson on `ℝ³` separation witnesses -/

namespace EuclideanSpace

section SeparationWitnesses

/-- Standard Darboux Poisson bracket `{f, g}_Dar = ∂_q f ∂_p g - ∂_p f ∂_q g` on `ℝ²`. -/
noncomputable def darbouxPoissonBracket :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
  LinearMap.wedgeBiderivation
    (lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1))
    (lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0))

/-- Expansion of `darbouxPoissonBracket f g` in terms of coordinate directional derivations. -/
theorem darbouxPoissonBracket_def
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯) :
    darbouxPoissonBracket f g = lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) f *
          lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) g -
        lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) f *
          lineDerivation ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) g :=
  LinearMap.wedgeBiderivation_apply _ _ f g

/-- Pointwise evaluation formula for `darbouxPoissonBracket f g x` via Fréchet derivatives. -/
@[simp, grind =] theorem darbouxPoissonBracket_apply
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
    (x : EuclideanSpace ℝ (Fin 2)) : darbouxPoissonBracket f g x =
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ 0) *
          fderiv ℝ g x (EuclideanSpace.basisFun (Fin 2) ℝ 1) -
        fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ 1) *
          fderiv ℝ g x (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  rw [darbouxPoissonBracket_def, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, lineDerivation_apply_apply,
    lineDerivation_apply_apply, lineDerivation_apply_apply, lineDerivation_apply_apply]
  simp only [OrthonormalBasis.coe_toBasis]

/-- `darbouxPoissonBracket` is a Poisson bracket on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPoissonBracket_darbouxPoissonBracket : darbouxPoissonBracket.IsPoissonBracket :=
  LinearMap.isPoissonBracket_wedgeBiderivation _ _ (commute_lineDerivation _ _)

/-- The Darboux Poisson bracket on `EuclideanSpace ℝ (Fin 2)` is nonzero (`{q, p} = 1`). -/
theorem darbouxPoissonBracket_ne_zero : darbouxPoissonBracket ≠ 0 := by
  intro h0; let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hqp : darbouxPoissonBracket (b.smoothCoord 0) (b.smoothCoord 1) = 1 := by
    rw [darbouxPoissonBracket_def, show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis = b from rfl,
      b.lineDerivation_smoothCoord 0 0, b.lineDerivation_smoothCoord 1 1,
      b.lineDerivation_smoothCoord 1 0, b.lineDerivation_smoothCoord 0 1]
    simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero]; ring
  have h1 := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hqp
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
    ContMDiffMap.coe_one, Pi.one_apply] at h1
  exact zero_ne_one h1

/-- On `EuclideanSpace ℝ (Fin 2)`, `characteristicDist` of `darbouxPoissonBracket` is `⊤`. -/
theorem characteristicDist_darbouxPoissonBracket (x : EuclideanSpace ℝ (Fin 2)) :
    isPoissonBracket_darbouxPoissonBracket.characteristicDist x = ⊤ := by
  rw [eq_top_iff]; intro v _
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let hD := isPoissonBracket_darbouxPoissonBracket
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := b 0
  let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := b 1
  have hX0 : hD.hamiltonianVectorField (b.smoothCoord 0) x = e1 := by
    apply tangentToPointDerivation_injective x
    ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      hD.mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply]
    have hd : darbouxPoissonBracket (b.smoothCoord 0) g = lineDerivation ℝ (b 1) g := by
      rw [darbouxPoissonBracket_def, show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis = b from rfl,
        b.lineDerivation_smoothCoord 0 0, b.lineDerivation_smoothCoord 1 0]
      simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_mul, zero_mul, sub_zero]
    rw [hd, lineDerivation_apply_apply]
  have hX1 : hD.hamiltonianVectorField (-b.smoothCoord 1) x = e0 := by
    apply tangentToPointDerivation_injective x
    ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      hD.mvfderiv_hamiltonianVectorField, mvfderiv_eq_fderiv_apply, map_neg, LinearMap.neg_apply,
      ContMDiffMap.coe_neg, Pi.neg_apply]
    have hd : darbouxPoissonBracket (b.smoothCoord 1) g = -lineDerivation ℝ (b 0) g := by
      rw [darbouxPoissonBracket_def, show (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis = b from rfl,
        b.lineDerivation_smoothCoord 0 1, b.lineDerivation_smoothCoord 1 1]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, one_mul, zero_sub]
    rw [hd, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg, lineDerivation_apply_apply]
  have hv : v = b.repr v 0 • e0 + b.repr v 1 • e1 := by
    change (v : EuclideanSpace ℝ (Fin 2)) = b.repr v 0 • b 0 + b.repr v 1 • b 1
    conv_lhs => rw [← b.sum_repr v]
    exact Fin.sum_univ_two _
  have hmem : ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      (∃ f, hD.hamiltonianVectorField f x = w) → w ∈ hD.characteristicDist x :=
    fun _ ↦ hD.mem_characteristicDist_iff_exists_hamiltonianVectorField.mpr
  rw [hv]; exact add_mem (Submodule.smul_mem _ _ (hmem e0 ⟨-b.smoothCoord 1, hX1⟩))
    (Submodule.smul_mem _ _ (hmem e1 ⟨b.smoothCoord 0, hX0⟩))

/-- The Poisson center of `darbouxPoissonBracket` consists solely of constant functions. -/
theorem poissonCenter_darbouxPoissonBracket :
    (isPoissonBracket_darbouxPoissonBracket.poissonCenter :
      Set C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯) =
      Set.range (algebraMap ℝ _) := by
  ext f; simp only [SetLike.mem_coe,
    isPoissonBracket_darbouxPoissonBracket.mem_poissonCenter_iff_characteristicDist_le_ker,
    characteristicDist_darbouxPoissonBracket, top_le_iff]
  refine ⟨fun hf ↦ ⟨f 0, ContMDiffMap.ext fun x ↦ ?_⟩, ?_⟩
  · rw [ContMDiffMap.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    refine (f.contMDiff.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero (fun y ↦ ?_) 0 x
    rw [← mvfderiv_eq_zero_iff]; ext w
    exact LinearMap.congr_fun (LinearMap.ker_eq_top.mp (hf y)) w
  · rintro ⟨r, rfl⟩ x; rw [LinearMap.ker_eq_top]; ext w
    have hc : ⇑(algebraMap ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ r) = fun _ ↦ r := rfl
    simp [hc, mvfderiv_const]

/-- Linear `𝔰𝔬(3)*` Lie–Poisson bracket on `EuclideanSpace ℝ (Fin 3)` with cyclic relations
`{x₀, x₁} = x₂`, `{x₁, x₂} = x₀`, `{x₂, x₀} = x₁`. -/
noncomputable def so3LiePoissonBracket :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let c := b.smoothCoord
  let d (i : Fin 3) := lineDerivation ℝ (b i)
  c 2 • (LinearMap.wedgeBiderivation (d 1) (d 0)).restrictScalars ℝ +
    c 0 • (LinearMap.wedgeBiderivation (d 2) (d 1)).restrictScalars ℝ +
    c 1 • (LinearMap.wedgeBiderivation (d 0) (d 2)).restrictScalars ℝ

/-- Expansion of `so3LiePoissonBracket f g` in terms of coordinate functions and derivations. -/
theorem so3LiePoissonBracket_def
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) :
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let c := b.smoothCoord
    let d (i : Fin 3) := lineDerivation ℝ (b i)
    so3LiePoissonBracket f g =
      c 2 * (d 0 f * d 1 g - d 1 f * d 0 g) + c 0 * (d 1 f * d 2 g - d 2 f * d 1 g) +
        c 1 * (d 2 f * d 0 g - d 0 f * d 2 g) := by
  simp only [so3LiePoissonBracket, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.restrictScalars_apply, LinearMap.wedgeBiderivation_apply, smul_eq_mul]

/-- Quadratic Casimir function `C(x) = x₀² + x₁² + x₂²` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def so3QuadraticCasimir :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  b.smoothCoord 0 ^ 2 + b.smoothCoord 1 ^ 2 + b.smoothCoord 2 ^ 2

/-- `so3LiePoissonBracket` is a Poisson bracket on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPoissonBracket_so3LiePoissonBracket : so3LiePoissonBracket.IsPoissonBracket := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hcomm : ∀ i j : Fin 3, ∀ f, lineDerivation ℝ (b i) (lineDerivation ℝ (b j) f) =
      lineDerivation ℝ (b j) (lineDerivation ℝ (b i) f) :=
    fun i j f ↦ LinearMap.congr_fun (commute_lineDerivation (b i) (b j)) f
  have hdc := b.lineDerivation_smoothCoord
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by rw [so3LiePoissonBracket_def]; ring, fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [so3LiePoissonBracket_def, show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b
      from rfl, map_add, map_sub, Derivation.leibniz, smul_eq_mul, hdc, ↓reduceIte, Fin.isValue,
      Fin.zero_ne_one, one_ne_zero, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    simp only [hcomm 1 0, hcomm 2 0, hcomm 2 1]; ring
  · simp only [so3LiePoissonBracket_def, Derivation.leibniz, smul_eq_mul]; ring

/-- `so3LiePoissonBracket` on `EuclideanSpace ℝ (Fin 3)` is nonzero (`{x₀, x₁}(e₂) = 1 ≠ 0`). -/
theorem so3LiePoissonBracket_ne_zero : so3LiePoissonBracket ≠ 0 := by
  intro h0; let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h01 : so3LiePoissonBracket (b.smoothCoord 0) (b.smoothCoord 1) = b.smoothCoord 2 := by
    have hb := b.lineDerivation_smoothCoord
    rw [so3LiePoissonBracket_def]; dsimp only
    rw [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl,
      hb 0 0, hb 1 1, hb 0 1, hb 1 0, hb 2 0, hb 2 1]
    simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
  have heval := congrArg (· (b 2)) h01
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at heval
  have hb2 : b.smoothCoord 2 (b 2) = 1 := by
    rw [b.smoothCoord_apply, b.coord_apply, b.repr_self]; simp
  exact zero_ne_one (heval.trans hb2)

/-- `so3QuadraticCasimir` (`x₀² + x₁² + x₂²`) lies in `so3LiePoissonBracket.poissonCenter`. -/
theorem so3QuadraticCasimir_mem_poissonCenter :
    so3QuadraticCasimir ∈ isPoissonBracket_so3LiePoissonBracket.poissonCenter := by
  rw [isPoissonBracket_so3LiePoissonBracket.mem_poissonCenter_iff]; intro g
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hd : ∀ i j : Fin 3, lineDerivation ℝ (b i) (b.smoothCoord j ^ 2) =
      if j = i then 2 * b.smoothCoord j else 0 := fun i j ↦ by
    rw [sq, Derivation.leibniz, b.lineDerivation_smoothCoord i j]
    simp only [smul_eq_mul]; split_ifs <;> ring
  rw [so3QuadraticCasimir, so3LiePoissonBracket_def]; dsimp only
  simp only [show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl, map_add, hd,
    ↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring

/-- `so3QuadraticCasimir` is nonconstant (`so3QuadraticCasimir ∉ Set.range (algebraMap ℝ _)`). -/
theorem so3QuadraticCasimir_notMem_range_algebraMap : so3QuadraticCasimir ∉ Set.range (algebraMap ℝ
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) := by
  rintro ⟨r, hr⟩; let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h0 : so3QuadraticCasimir 0 = r := by simpa using congrArg (· 0) hr.symm
  have h1 : so3QuadraticCasimir (b 0) = r := by simpa using congrArg (· (b 0)) hr.symm
  have hc0 : so3QuadraticCasimir 0 = 0 := by simp [so3QuadraticCasimir]
  have hc1 : so3QuadraticCasimir (b 0) = 1 := by
    have hval : so3QuadraticCasimir (b 0) =
        (b.smoothCoord 0 (b 0)) ^ 2 + (b.smoothCoord 1 (b 0)) ^ 2 +
          (b.smoothCoord 2 (b 0)) ^ 2 := rfl
    rw [hval, b.smoothCoord_apply, b.smoothCoord_apply, b.smoothCoord_apply,
      b.coord_apply, b.coord_apply, b.coord_apply, b.repr_self]; simp
  linarith

/-- At `0 : EuclideanSpace ℝ (Fin 3)`, `characteristicDist 0 = ⊥` for `so3LiePoissonBracket`. -/
theorem characteristicDist_so3LiePoissonBracket_zero :
    isPoissonBracket_so3LiePoissonBracket.characteristicDist 0 = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
  obtain ⟨f, rfl⟩ :=
    (isPoissonBracket_so3LiePoissonBracket.mem_characteristicDist_iff_exists_hamiltonianVectorField
      (x := 0) (v := v)).mp hv
  apply tangentToPointDerivation_injective 0
  ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, map_zero,
    isPoissonBracket_so3LiePoissonBracket.mvfderiv_hamiltonianVectorField]
  simpa using congrArg (· (0 : EuclideanSpace ℝ (Fin 3))) (so3LiePoissonBracket_def f g)

/-- Non-vacuity and non-tautology witness for `IsPoissonSmoothMap` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isPoissonSmoothMap_and_exists_not_isPoissonSmoothMap :
    (∃ φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2);
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯,
        LinearMap.IsPoissonSmoothMap darbouxPoissonBracket darbouxPoissonBracket φ) ∧
      ∃ φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2);
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯,
        ¬ LinearMap.IsPoissonSmoothMap darbouxPoissonBracket 0 φ := by
  refine ⟨⟨ContMDiffMap.id, LinearMap.isPoissonSmoothMap_id darbouxPoissonBracket⟩,
    ⟨ContMDiffMap.id, fun h ↦ darbouxPoissonBracket_ne_zero ?_⟩⟩
  ext f g x; exact (congrArg (· x) ((LinearMap.isPoissonSmoothMap_iff darbouxPoissonBracket 0
    ContMDiffMap.id).mp h f g)).symm

end SeparationWitnesses

end EuclideanSpace
