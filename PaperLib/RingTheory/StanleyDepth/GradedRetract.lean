module

public import PaperLib.RingTheory.StanleyDepth.ZGrading
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Graded Algebra Retracts and Their Classifications

Genuine $G$-graded $K$-algebra retracts `GradedAlgRetract`, dedicated pullback module carrier
`GradedAlgRetract.RetractModule`, quotient identification `retractModuleLinearEquivQuotient`,
external section-retraction constructor `GradedAlgRetract.ofSectionRetraction`, coordinate retracts
`coordGradedAlgRetract`, and full classifications of $\mathbb{Z}^\sigma$-graded and
$\mathbb{Z}$-graded retracts over a field together with their graded depths and Hilbert functions.

## Main declarations

- `MvPolynomial.GradedAlgRetract`, `MvPolynomial.GradedAlgRetract.RetractModule`,
  `MvPolynomial.retractModuleLinearEquivQuotient`,
  `MvPolynomial.GradedAlgRetract.ofSectionRetraction`, `MvPolynomial.coordGradedAlgRetract`:
  graded $K$-algebra retracts, pullback module carrier, quotient isomorphism, section-retraction
  constructor, and coordinate retracts.
- `MvPolynomial.mvPolyGradedDepth_quotient_coordVarIdeal_compl`,
  `MvPolynomial.mvPolyGradedDepth_coordGradedAlgRetract`: exact graded depth of coordinate
  prime quotients and coordinate retract modules.
- `MvPolynomial.GradedAlgRetract.endomorphism_X_eq_zero_or_self`,
  `MvPolynomial.GradedAlgRetract.eq_coordGradedAlgRetract`,
  `MvPolynomial.GradedAlgRetract.mvPolyGradedDepth_retractModule_multigradedPiece`: classification
  and graded depth of $\mathbb{Z}^\sigma$-graded $K$-algebra retracts.
- `MvPolynomial.GradedAlgRetract.exists_zGradedAlgEquiv_coordGradedAlgRetract`,
  `MvPolynomial.GradedAlgRetract.mvPolyGradedDepth_retractModule_zGradedPiece`,
  `MvPolynomial.GradedAlgRetract.finrank_piece_zGradedPiece`: classification, graded depth, and
  graded piece dimensions of $\mathbb{Z}$-graded $K$-algebra retracts.

## References

* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

@[expose] public section

open DirectSum CategoryTheory
open scoped Pointwise

namespace MvPolynomial

/-! ### 1. Graded $K$-algebra retracts and `RetractModule` -/

/-- A $G$-graded $K$-algebra retract of `MvPolynomial σ K` with respect to a grading `ℛ`,
represented by an idempotent degree-preserving $K$-algebra endomorphism. -/
@[ext] structure GradedAlgRetract {K σ G : Type*} [CommSemiring K] [AddCommMonoid G]
    (ℛ : G → Submodule K (MvPolynomial σ K)) where
  /-- Underlying idempotent $K$-algebra endomorphism of `MvPolynomial σ K`. -/
  endomorphism : MvPolynomial σ K →ₐ[K] MvPolynomial σ K
  /-- Idempotence `endomorphism.comp endomorphism = endomorphism`. -/
  idem : endomorphism.comp endomorphism = endomorphism
  /-- Degree preservation on every homogeneous piece `ℛ g`. -/
  map_mem : ∀ (g : G) ⦃x : MvPolynomial σ K⦄, x ∈ ℛ g → endomorphism x ∈ ℛ g

namespace GradedAlgRetract

section Semiring
variable {K σ G : Type*} [CommSemiring K] [AddCommMonoid G]
  {ℛ : G → Submodule K (MvPolynomial σ K)}

@[simp, grind =] theorem endomorphism_endomorphism (ρ : GradedAlgRetract ℛ)
    (f : MvPolynomial σ K) : ρ.endomorphism (ρ.endomorphism f) = ρ.endomorphism f :=
  AlgHom.congr_fun ρ.idem f

/-- Image subalgebra `ρ.endomorphism.range` of a graded algebra retract `ρ`. -/
noncomputable def subalgebra (ρ : GradedAlgRetract ℛ) : Subalgebra K (MvPolynomial σ K) :=
  ρ.endomorphism.range

/-- Definitional unfolding of `MvPolynomial.GradedAlgRetract.subalgebra`. -/
lemma subalgebra_def (ρ : GradedAlgRetract ℛ) : ρ.subalgebra = ρ.endomorphism.range := rfl

@[simp, grind =] theorem mem_subalgebra_iff {ρ : GradedAlgRetract ℛ} {x : MvPolynomial σ K} :
    x ∈ ρ.subalgebra ↔ ρ.endomorphism x = x := by
  rw [subalgebra_def, AlgHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ ρ.endomorphism_endomorphism y, fun hx ↦ ⟨x, hx⟩⟩

@[simp, grind =] theorem endomorphism_coe_subalgebra (ρ : GradedAlgRetract ℛ)
    (x : ρ.subalgebra) : ρ.endomorphism (x : MvPolynomial σ K) = x :=
        mem_subalgebra_iff.mp x.property

/-- Construct a `GradedAlgRetract ℛ` from an external $G$-graded $K$-algebra `(A, 𝒜)` equipped with
homogeneous section `ι` and retraction `π` satisfying `π.comp ι = AlgHom.id K A`. -/
noncomputable def ofSectionRetraction {A : Type*} [CommSemiring A] [Algebra K A]
    {𝒜 : G → Submodule K A} (ι : A →ₐ[K] MvPolynomial σ K) (π : MvPolynomial σ K →ₐ[K] A)
    (hπι : π.comp ι = AlgHom.id K A)
    (hι : ∀ (g : G) ⦃a : A⦄, a ∈ 𝒜 g → ι a ∈ ℛ g)
    (hπ : ∀ (g : G) ⦃x : MvPolynomial σ K⦄, x ∈ ℛ g → π x ∈ 𝒜 g) : GradedAlgRetract ℛ where
  endomorphism := ι.comp π
  idem := AlgHom.ext fun x ↦ by
    change ι ((π.comp ι) (π x)) = ι (π x); rw [hπι, AlgHom.id_apply]
  map_mem g _ hx := hι g (hπ g hx)

/-- `K`-algebra isomorphism between `A` and `(ofSectionRetraction ...).subalgebra`. -/
noncomputable def subalgebraEquivOfSectionRetraction {A : Type*} [CommSemiring A] [Algebra K A]
    {𝒜 : G → Submodule K A} (ι : A →ₐ[K] MvPolynomial σ K) (π : MvPolynomial σ K →ₐ[K] A)
    (hπι : π.comp ι = AlgHom.id K A)
    (hι : ∀ (g : G) ⦃a : A⦄, a ∈ 𝒜 g → ι a ∈ ℛ g)
    (hπ : ∀ (g : G) ⦃x : MvPolynomial σ K⦄, x ∈ ℛ g → π x ∈ 𝒜 g) :
    A ≃ₐ[K] (ofSectionRetraction ι π hπι hι hπ).subalgebra where
  toFun a := ⟨ι a, mem_subalgebra_iff.mpr <| by
    change ι ((π.comp ι) a) = ι a; rw [hπι, AlgHom.id_apply]⟩
  invFun y := π (y : MvPolynomial σ K)
  left_inv a := AlgHom.congr_fun hπι a
  right_inv y := Subtype.ext (mem_subalgebra_iff.mp y.property)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)
  map_add' _ _ := Subtype.ext (map_add ι _ _)
  map_smul' c a := Subtype.ext (map_smul ι c a)

/-- Coarsen a $\mathbb{Z}^\sigma$-graded algebra retract to a $\mathbb{Z}$-graded retract. -/
noncomputable def coarsen (ρ : GradedAlgRetract (multigradedPiece K σ)) :
    GradedAlgRetract (zGradedPiece K σ) where
  endomorphism := ρ.endomorphism
  idem := ρ.idem
  map_mem d x hx := by
    rw [← coarsenMultigradedPiece_multigradedPiece K σ] at hx ⊢
    exact TauCeti.coarsenGrading_induction hx
      (fun a ha _ hy ↦ ha ▸ TauCeti.mem_coarsenGrading_of_mem totalIntDegree (ρ.map_mem a hy))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

end Semiring

section RetractModule
variable {K σ G : Type*} [CommRing K] [AddCommMonoid G]
  {ℛ : G → Submodule K (MvPolynomial σ K)}

/-- Dedicated module carrier for `ρ.subalgebra` equipped with the pullback `MvPolynomial σ K`-action
along `ρ.endomorphism`. -/
@[ext] structure RetractModule (ρ : GradedAlgRetract ℛ) where
  /-- Underlying element of `ρ.subalgebra`. -/
  val : ↥ρ.subalgebra

/-- Zero element of `ρ.RetractModule`. -/
noncomputable instance instZeroRetractModule (ρ : GradedAlgRetract ℛ) : Zero ρ.RetractModule :=
  ⟨⟨0⟩⟩

/-- Addition on `ρ.RetractModule`. -/
noncomputable instance instAddRetractModule (ρ : GradedAlgRetract ℛ) : Add ρ.RetractModule :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `ρ.RetractModule`. -/
noncomputable instance instNegRetractModule (ρ : GradedAlgRetract ℛ) : Neg ρ.RetractModule :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `ρ.RetractModule`. -/
noncomputable instance instSubRetractModule (ρ : GradedAlgRetract ℛ) : Sub ρ.RetractModule :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- `ℕ`-action on `ρ.RetractModule`. -/
noncomputable instance instSMulNatRetractModule (ρ : GradedAlgRetract ℛ) :
    SMul ℕ ρ.RetractModule := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- `ℤ`-action on `ρ.RetractModule`. -/
noncomputable instance instSMulIntRetractModule (ρ : GradedAlgRetract ℛ) :
    SMul ℤ ρ.RetractModule := ⟨fun z x ↦ ⟨z • x.val⟩⟩

/-- `AddCommGroup` structure on `ρ.RetractModule`. -/
noncomputable instance instAddCommGroupRetractModule (ρ : GradedAlgRetract ℛ) :
    AddCommGroup ρ.RetractModule :=
  Function.Injective.addCommGroup RetractModule.val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg RetractModule.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem val_zero (ρ : GradedAlgRetract ℛ) : (0 : ρ.RetractModule).val = 0 := rfl

@[simp, grind =] theorem val_add (ρ : GradedAlgRetract ℛ) (x y : ρ.RetractModule) :
    (x + y).val = x.val + y.val := rfl

/-- Base-ring `Module K` structure on `ρ.RetractModule`. -/
noncomputable instance instModuleKRetractModule (ρ : GradedAlgRetract ℛ) :
    Module K ρ.RetractModule where
  smul c y := ⟨c • y.val⟩
  one_smul y := RetractModule.ext (one_smul K y.val)
  mul_smul a b y := RetractModule.ext (mul_smul a b y.val)
  smul_zero _ := RetractModule.ext (smul_zero _)
  smul_add c x y := RetractModule.ext (smul_add c x.val y.val)
  add_smul a b y := RetractModule.ext (add_smul a b y.val)
  zero_smul y := RetractModule.ext (zero_smul K y.val)

/-- Pullback `Module (MvPolynomial σ K)` structure on `ρ.RetractModule`. -/
noncomputable instance instModuleMvPolynomialRetractModule (ρ : GradedAlgRetract ℛ) :
    Module (MvPolynomial σ K) ρ.RetractModule where
  smul f y := ⟨⟨ρ.endomorphism f * (y.val : MvPolynomial σ K),
    ρ.subalgebra.mul_mem ⟨f, rfl⟩ y.val.property⟩⟩
  one_smul y := RetractModule.ext <| Subtype.ext <| by
    change ρ.endomorphism 1 * (y.val : MvPolynomial σ K) = y.val; simp
  mul_smul f g y := RetractModule.ext <| Subtype.ext <| by
    change ρ.endomorphism (f * g) * (y.val : MvPolynomial σ K) =
      ρ.endomorphism f * (ρ.endomorphism g * (y.val : MvPolynomial σ K))
    simp [mul_assoc]
  smul_zero f := RetractModule.ext <| Subtype.ext <| by
    change ρ.endomorphism f * (0 : MvPolynomial σ K) = 0; simp
  smul_add f x y := RetractModule.ext <| Subtype.ext <| by
    change ρ.endomorphism f * ((x.val : MvPolynomial σ K) + (y.val : MvPolynomial σ K)) =
      ρ.endomorphism f * (x.val : MvPolynomial σ K) +
        ρ.endomorphism f * (y.val : MvPolynomial σ K)
    simp [mul_add]
  add_smul f g y := RetractModule.ext <| Subtype.ext <| by
    change ρ.endomorphism (f + g) * (y.val : MvPolynomial σ K) =
      ρ.endomorphism f * (y.val : MvPolynomial σ K) +
        ρ.endomorphism g * (y.val : MvPolynomial σ K)
    simp [add_mul]
  zero_smul y := RetractModule.ext <| Subtype.ext <| by
    change ρ.endomorphism 0 * (y.val : MvPolynomial σ K) = 0; simp

@[simp, grind =] theorem val_smul_base (ρ : GradedAlgRetract ℛ) (c : K) (y : ρ.RetractModule) :
    (c • y).val = c • y.val := rfl

@[simp, grind =] theorem val_smul_poly (ρ : GradedAlgRetract ℛ) (f : MvPolynomial σ K)
    (y : ρ.RetractModule) :
    ((f • y).val : MvPolynomial σ K) = ρ.endomorphism f * (y.val : MvPolynomial σ K) := rfl

/-- Scalar tower `IsScalarTower K (MvPolynomial σ K) ρ.RetractModule`. -/
instance instIsScalarTowerRetractModule (ρ : GradedAlgRetract ℛ) :
    IsScalarTower K (MvPolynomial σ K) ρ.RetractModule where
  smul_assoc c f y := RetractModule.ext <| Subtype.ext <| by
    rw [val_smul_poly, val_smul_base, Subalgebra.coe_smul, val_smul_poly, map_smul, smul_mul_assoc]

/-- Canonical injective `K`-linear embedding `ρ.RetractModule →ₗ[K] MvPolynomial σ K`. -/
noncomputable def valLinearMap (ρ : GradedAlgRetract ℛ) :
    ρ.RetractModule →ₗ[K] MvPolynomial σ K where
  toFun y := (y.val : MvPolynomial σ K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem valLinearMap_apply (ρ : GradedAlgRetract ℛ) (y : ρ.RetractModule) :
    ρ.valLinearMap y = (y.val : MvPolynomial σ K) := rfl

/-- Homogeneous piece of degree `g : G` in `ρ.RetractModule`. -/
noncomputable def piece (ρ : GradedAlgRetract ℛ) (g : G) : Submodule K ρ.RetractModule :=
  (ℛ g).comap ρ.valLinearMap

/-- Definitional unfolding of `MvPolynomial.GradedAlgRetract.piece`. -/
lemma piece_def (ρ : GradedAlgRetract ℛ) (g : G) : ρ.piece g = (ℛ g).comap ρ.valLinearMap := rfl

@[simp, grind =] theorem mem_piece_iff {ρ : GradedAlgRetract ℛ} {g : G} {y : ρ.RetractModule} :
    y ∈ ρ.piece g ↔ (y.val : MvPolynomial σ K) ∈ ℛ g := by simp [piece_def]

/-- Graded scalar action of `(MvPolynomial σ K, ℛ)` on `(ρ.RetractModule, ρ.piece)`. -/
instance instGradedSMulPiece [SetLike.GradedMonoid ℛ] (ρ : GradedAlgRetract ℛ) :
    SetLike.GradedSMul ℛ ρ.piece where
  smul_mem g₁ _ _ _ hf hy := by
    rw [mem_piece_iff, val_smul_poly, vadd_eq_add]
    exact SetLike.mul_mem_graded (ρ.map_mem g₁ hf) (mem_piece_iff.mp hy)

/-- `DirectSum.Decomposition` on `ρ.piece` inherited from `[DirectSum.Decomposition ℛ]`. -/
noncomputable instance instDecompositionPiece [DecidableEq G] [DirectSum.Decomposition ℛ]
    (ρ : GradedAlgRetract ℛ) : DirectSum.Decomposition ρ.piece :=
  TauCeti.DirectSum.Decomposition.restrict ℛ ρ.piece ρ.valLinearMap
    (fun _ _ h ↦ RetractModule.ext (Subtype.ext h)) (fun _ _ ↦ mem_piece_iff) fun g y ↦ by
      let c : MvPolynomial σ K := (DirectSum.decompose ℛ (ρ.valLinearMap y) g : _)
      have hc : ρ.endomorphism c = c := by
        have hshift := DirectSum.map_decompose_shift ℛ ℛ ρ.endomorphism.toAddMonoidHom id
          Function.injective_id (fun h _ hz ↦ ρ.map_mem h hz) g (ρ.valLinearMap y)
        simpa [c, ρ.endomorphism_coe_subalgebra y.val] using hshift
      exact ⟨⟨⟨c, mem_subalgebra_iff.mpr hc⟩⟩, rfl⟩

end RetractModule
end GradedAlgRetract

section QuotientEquiv
variable {K σ G : Type*} [CommRing K] [AddCommMonoid G]
  {ℛ : G → Submodule K (MvPolynomial σ K)}

/-- Canonical `MvPolynomial σ K`-linear map `MvPolynomial σ K →ₗ[MvPolynomial σ K] ρ.RetractModule`.
-/
noncomputable def toRetractModuleLinearMap (ρ : GradedAlgRetract ℛ) :
    MvPolynomial σ K →ₗ[MvPolynomial σ K] ρ.RetractModule where
  toFun f := ⟨⟨ρ.endomorphism f, ⟨f, rfl⟩⟩⟩
  map_add' f g := GradedAlgRetract.RetractModule.ext <| Subtype.ext (map_add ρ.endomorphism f g)
  map_smul' p f := GradedAlgRetract.RetractModule.ext <| Subtype.ext <| by
    rw [RingHom.id_apply, GradedAlgRetract.val_smul_poly]; exact map_mul ρ.endomorphism p f

/-- Canonical `MvPolynomial σ K`-linear isomorphism identifying `ρ.RetractModule` with
`MvPolynomial σ K ⧸ RingHom.ker (ρ.endomorphism : MvPolynomial σ K →+* MvPolynomial σ K)`. -/
noncomputable def retractModuleLinearEquivQuotient (ρ : GradedAlgRetract ℛ) :
    ρ.RetractModule ≃ₗ[MvPolynomial σ K]
      MvPolynomial σ K ⧸ RingHom.ker (ρ.endomorphism : MvPolynomial σ K →+* MvPolynomial σ K) := by
  have hsurj : Function.Surjective (toRetractModuleLinearMap ρ) := fun y ↦
    ⟨(y.val : MvPolynomial σ K), GradedAlgRetract.RetractModule.ext <|
      Subtype.ext (ρ.endomorphism_coe_subalgebra y.val)⟩
  have hker : LinearMap.ker (toRetractModuleLinearMap ρ) =
      RingHom.ker (ρ.endomorphism : MvPolynomial σ K →+* MvPolynomial σ K) := by
    ext f
    rw [LinearMap.mem_ker, RingHom.mem_ker, GradedAlgRetract.RetractModule.ext_iff,
      Subtype.ext_iff]
    rfl
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    ((toRetractModuleLinearMap ρ).quotKerEquivOfSurjective hsurj)).symm

@[simp, grind =] theorem retractModuleLinearEquivQuotient_symm_mk (ρ : GradedAlgRetract ℛ)
    (f : MvPolynomial σ K) :
    (retractModuleLinearEquivQuotient ρ).symm
      (Ideal.Quotient.mk (RingHom.ker (ρ.endomorphism : MvPolynomial σ K →+* MvPolynomial σ K)) f) =
      ⟨⟨ρ.endomorphism f, ⟨f, rfl⟩⟩⟩ := rfl

@[simp, grind =] theorem retractModuleLinearEquivQuotient_apply (ρ : GradedAlgRetract ℛ)
    (y : ρ.RetractModule) :
    retractModuleLinearEquivQuotient ρ y =
      Ideal.Quotient.mk (RingHom.ker (ρ.endomorphism : MvPolynomial σ K →+* MvPolynomial σ K))
        (y.val : MvPolynomial σ K) := by
  apply (retractModuleLinearEquivQuotient ρ).symm.injective
  rw [LinearEquiv.symm_apply_apply, retractModuleLinearEquivQuotient_symm_mk]
  exact GradedAlgRetract.RetractModule.ext <| Subtype.ext <|
    (ρ.endomorphism_coe_subalgebra y.val).symm

end QuotientEquiv

section CoordRetract

/-- Every monomial term of `p ∈ weightedHomogeneousSubmodule K w g` stays in the same piece. -/
theorem monomial_coeff_mem_weightedHomogeneousSubmodule {K σ G : Type*} [CommSemiring K]
    [AddCommMonoid G] {w : σ → G} (g : G) ⦃p : MvPolynomial σ K⦄
    (hp : p ∈ weightedHomogeneousSubmodule K w g) (α : σ →₀ ℕ) :
    monomial α (p.coeff α) ∈ weightedHomogeneousSubmodule K w g := by
  classical
  rw [mem_weightedHomogeneousSubmodule] at hp ⊢; intro β hβ
  rw [coeff_monomial] at hβ
  by_cases hβα : β = α
  · subst hβα; exact hp (by simpa using hβ)
  · simp [hβα] at hβ

/-- Monomial-term closure for `multigradedPiece K σ`. -/
theorem monomial_coeff_mem_multigradedPiece {K σ : Type*} [CommSemiring K]
    (a : σ →₀ ℤ) ⦃p : MvPolynomial σ K⦄ (hp : p ∈ multigradedPiece K σ a) (α : σ →₀ ℕ) :
    monomial α (p.coeff α) ∈ multigradedPiece K σ a :=
  monomial_coeff_mem_weightedHomogeneousSubmodule a hp α

/-- Monomial-term closure for `zGradedPiece K σ`. -/
theorem monomial_coeff_mem_zGradedPiece {K σ : Type*} [CommSemiring K]
    (d : ℤ) ⦃p : MvPolynomial σ K⦄ (hp : p ∈ zGradedPiece K σ d) (α : σ →₀ ℕ) :
    monomial α (p.coeff α) ∈ zGradedPiece K σ d :=
  monomial_coeff_mem_weightedHomogeneousSubmodule d hp α

private lemma aeval_coord_monomial {K σ : Type*} [CommSemiring K] (Z : Finset σ)
    (α : σ →₀ ℕ) (c : K) :
    aeval (fun i : σ ↦ @ite _ (i ∈ Z) (Classical.propDecidable _) (X i : MvPolynomial σ K) 0)
      (monomial α c) =
      @ite _ ((α.support : Set σ) ⊆ (Z : Set σ)) (Classical.propDecidable _) (monomial α c) 0 := by
  classical
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  by_cases hsub : (α.support : Set σ) ⊆ (Z : Set σ)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsub hnot]
    have hp : (∏ i ∈ α.support,
        (@ite _ (i ∈ Z) (Classical.propDecidable _) (X i : MvPolynomial σ K) 0) ^ α i) =
        ∏ i ∈ α.support, (X i : MvPolynomial σ K) ^ α i :=
      Finset.prod_congr rfl fun i hi ↦ by have hiZ : i ∈ Z := hsub hi; simp [hiZ]
    rw [hp, prod_X_pow_eq_monomial, C_mul_monomial, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    obtain ⟨i, hi, hiZ⟩ := Set.not_subset.mp hsub
    have hiZ' : i ∉ Z := hiZ
    have h0 : (@ite _ (i ∈ Z) (Classical.propDecidable _)
        (X i : MvPolynomial σ K) 0) ^ α i = 0 := by
      simp [hiZ', zero_pow (Finsupp.mem_support_iff.mp hi)]
    rw [Finset.prod_eq_zero hi h0, mul_zero]

/-- Coordinate graded $K$-algebra retract sending `X i ↦ X i` for `i ∈ Z` and `X i ↦ 0` for
`i ∉ Z`, valid for both `multigradedPiece K σ` and `zGradedPiece K σ`. -/
noncomputable def coordGradedAlgRetract (K : Type*) [CommSemiring K] {σ G : Type*}
    [AddCommMonoid G] (ℛ : G → Submodule K (MvPolynomial σ K))
    (hℛ : ∀ (g : G) ⦃p : MvPolynomial σ K⦄, p ∈ ℛ g → ∀ α : σ →₀ ℕ, monomial α (p.coeff α) ∈ ℛ g)
    (Z : Finset σ) : GradedAlgRetract ℛ where
  endomorphism := aeval fun i : σ ↦ @ite _ (i ∈ Z) (Classical.propDecidable _) (X i) 0
  idem := algHom_ext fun i ↦ by classical by_cases hi : i ∈ Z <;> simp [hi]
  map_mem g p hp := by
    have hpeq : p = ∑ α ∈ p.support, monomial α (p.coeff α) := (support_sum_monomial_coeff p).symm
    conv in (occs := 1) p => rw [hpeq]
    rw [map_sum]; refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [aeval_coord_monomial]; split_ifs
    · exact hℛ g hp α
    · exact (ℛ g).zero_mem

@[simp, grind =] theorem coordGradedAlgRetract_X_of_mem {K σ G : Type*} [CommSemiring K]
    [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    (hℛ : ∀ (g : G) ⦃p : MvPolynomial σ K⦄, p ∈ ℛ g → ∀ α : σ →₀ ℕ, monomial α (p.coeff α) ∈ ℛ g)
    {Z : Finset σ} {i : σ} (hi : i ∈ Z) :
    (coordGradedAlgRetract K ℛ hℛ Z).endomorphism (X i) = X i := by simp [coordGradedAlgRetract, hi]

@[simp, grind =] theorem coordGradedAlgRetract_X_of_notMem {K σ G : Type*} [CommSemiring K]
    [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    (hℛ : ∀ (g : G) ⦃p : MvPolynomial σ K⦄, p ∈ ℛ g → ∀ α : σ →₀ ℕ, monomial α (p.coeff α) ∈ ℛ g)
    {Z : Finset σ} {i : σ} (hi : i ∉ Z) :
    (coordGradedAlgRetract K ℛ hℛ Z).endomorphism (X i) = 0 := by simp [coordGradedAlgRetract, hi]

/-- Kernel of `coordGradedAlgRetract` is `coordVarIdeal K ((Z : Set σ)ᶜ)`. -/
theorem ker_coordGradedAlgRetract_endomorphism {K σ G : Type*} [CommRing K] [AddCommMonoid G]
    {ℛ : G → Submodule K (MvPolynomial σ K)}
    (hℛ : ∀ (g : G) ⦃p : MvPolynomial σ K⦄, p ∈ ℛ g → ∀ α : σ →₀ ℕ, monomial α (p.coeff α) ∈ ℛ g)
    (Z : Finset σ) :
    RingHom.ker (coordGradedAlgRetract K ℛ hℛ Z).endomorphism.toRingHom =
      coordVarIdeal K ((Z : Set σ)ᶜ) := by
  classical
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := (coordGradedAlgRetract K ℛ hℛ Z).endomorphism
  refine le_antisymm (fun p hp ↦ (mem_coordVarIdeal_iff K).mpr fun α hα ↦ ?_) ?_
  · by_contra! hall
    have hsub : (α.support : Set σ) ⊆ (Z : Set σ) := fun i hi ↦ by
      by_contra hiZ; exact Finsupp.mem_support_iff.mp hi (hall i hiZ)
    have hpeq : p = ∑ β ∈ p.support, monomial β (p.coeff β) := (support_sum_monomial_coeff p).symm
    have hφ_mon (β : σ →₀ ℕ) : φ (monomial β (p.coeff β)) =
        @ite _ ((β.support : Set σ) ⊆ (Z : Set σ)) (Classical.propDecidable _)
          (monomial β (p.coeff β)) 0 := aeval_coord_monomial Z β (p.coeff β)
    have hc : (φ p).coeff α = p.coeff α := by
      conv_lhs => rw [hpeq, map_sum, coeff_sum]
      rw [Finset.sum_eq_single α]
      · rw [hφ_mon α, ite_eq_left_iff.mpr fun hnot ↦ absurd hsub hnot, coeff_monomial,
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      · intro β _ hβα; rw [hφ_mon β]; split_ifs
        · rw [coeff_monomial, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hβα]
        · simp
      · exact fun hnot ↦ absurd hα hnot
    have hp0 : φ p = 0 := RingHom.mem_ker.mp hp
    have hc0 : (φ p).coeff α = 0 := by rw [hp0]; rfl
    exact mem_support_iff.mp hα (hc.symm.trans hc0)
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩; exact coordGradedAlgRetract_X_of_notMem hℛ hi

end CoordRetract

/-! ### 2. Graded depths and classifications of graded algebra retracts -/

section CoordDepth
universe u v

private lemma mvPolyGradedDepth_quotient_map_coordVarIdeal_compl {K : Type u} {σ : Type v}
    {τ : Type*} [Field K] (Φ : MvPolynomial τ K ≃ₐ[K] MvPolynomial σ K)
    (h𝔪 : (coordVarIdeal K (Set.univ : Set τ)).map Φ.toRingHom =
      coordVarIdeal K (Set.univ : Set σ)) (Z : Finset τ) :
    mvPolyGradedDepth K σ
      (MvPolynomial σ K ⧸ (coordVarIdeal K ((Z : Set τ)ᶜ)).map Φ.toRingHom) = (Z.card : ℕ∞) := by
  classical
  let S := MvPolynomial σ K; let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  let IOf : Set τ → Ideal S := fun A ↦ (coordVarIdeal K A).map Φ.toRingHom
  have hmem_iff (A : Set τ) (x : MvPolynomial τ K) : Φ x ∈ IOf A ↔ x ∈ coordVarIdeal K A := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ Ideal.mem_map_of_mem Φ.toRingHom hx⟩
    have hle : IOf A ≤ (coordVarIdeal K A).comap Φ.symm.toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun y hy ↦ by simp [hy]
    simpa using hle hx
  have hstep (A : Set τ) (t : τ) (ht : t ∉ A) :
      mvPolyGradedDepth K σ (S ⧸ IOf A) = mvPolyGradedDepth K σ (S ⧸ IOf (insert t A)) + 1 := by
    let r : S := Φ (X t)
    have hr𝔪 : r ∈ 𝔪 := by
      change r ∈ coordVarIdeal K (Set.univ : Set σ); rw [← h𝔪]
      exact Ideal.mem_map_of_mem Φ.toRingHom
        (by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨t, Set.mem_univ t, rfl⟩)
    have hXt_not : (X t : MvPolynomial τ K) ∉ coordVarIdeal K A := by
      rw [mem_coordVarIdeal_iff]; push Not
      refine ⟨Finsupp.single t 1, ?_,
        fun j hjA ↦ Finsupp.single_eq_of_ne (fun hjt ↦ ht (hjt ▸ hjA))⟩
      rw [X, mem_support_iff, coeff_monomial]; simp
    have hreg : IsSMulRegular (S ⧸ IOf A) r := fun q₁ q₂ hq ↦ by
      induction q₁ using Submodule.Quotient.induction_on with | H p₁ => ?_
      induction q₂ using Submodule.Quotient.induction_on with | H p₂ => ?_
      rw [Submodule.Quotient.eq]
      have hmul : r * (p₁ - p₂) ∈ IOf A := mul_sub r p₁ p₂ ▸ (Submodule.Quotient.eq (IOf A)).mp hq
      have hpre : X t * Φ.symm (p₁ - p₂) ∈ coordVarIdeal K A :=
        (hmem_iff A _).mp (by simpa [r, map_mul] using hmul)
      simpa using (hmem_iff A (Φ.symm (p₁ - p₂))).mpr
        (((isPrime_coordVarIdeal K A).mem_or_mem hpre).resolve_left hXt_not)
    have hsup : IOf (insert t A) = Ideal.span {r} ⊔ IOf A := by
      change (coordVarIdeal K (insert t A)).map Φ.toRingHom = _
      rw [Set.insert_eq, coordVarIdeal_union, Ideal.map_sup, coordVarIdeal_def, Set.image_singleton,
        Ideal.map_span, Set.image_singleton]; rfl
    let π : (S ⧸ IOf A) →ₗ[S] (S ⧸ IOf (insert t A)) :=
      Submodule.factor (Ideal.map_mono (coordVarIdeal_mono K (Set.subset_insert t A)))
    have hker : LinearMap.ker π = r • (⊤ : Submodule S (S ⧸ IOf A)) := by
      ext q; induction q using Submodule.Quotient.induction_on with | H p => ?_
      change Submodule.Quotient.mk p = (0 : S ⧸ IOf (insert t A)) ↔ _
      rw [Submodule.Quotient.mk_eq_zero, hsup, Submodule.mem_sup]
      refine ⟨fun ⟨y, hy, h, hh, hp⟩ ↦ ?_, ?_⟩
      · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨Submodule.Quotient.mk a, trivial, ?_⟩
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm, Submodule.Quotient.eq, ← hp]
        simpa [sub_eq_add_neg] using (IOf A).neg_mem hh
      · rintro ⟨x, -, hq⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hdiff : r * a - p ∈ IOf A := (Submodule.Quotient.eq _).mp hq
        refine ⟨a * r, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩, p - a * r, ?_, add_sub_cancel _ _⟩
        simpa [mul_comm, sub_eq_add_neg] using (IOf A).neg_mem hdiff
    let eQ : QuotSMulTop r (S ⧸ IOf A) ≃ₗ[S] (S ⧸ IOf (insert t A)) :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        (π.quotKerEquivOfSurjective (Submodule.factor_surjective _))
    rw [mvPolyGradedDepth_def, ← 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S (S ⧸ IOf A))
      hr𝔪 hreg, 𝔪.depth_eq_of_linearEquiv eQ, ← mvPolyGradedDepth_def]
  induction Z using Finset.induction_on with
  | empty =>
    have huniv : IOf (((∅ : Finset τ) : Set τ)ᶜ) = 𝔪 := by
      change (coordVarIdeal K (((∅ : Finset τ) : Set τ)ᶜ)).map Φ.toRingHom =
        coordVarIdeal K (Set.univ : Set σ)
      simpa using h𝔪
    rw [Finset.card_empty, Nat.cast_zero, mvPolyGradedDepth_def,
      𝔪.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ huniv),
      Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    refine ⟨Submodule.Quotient.mk (1 : S), ?_, ?_⟩
    · rw [Submodule.mem_torsionBySet_iff]; rintro ⟨a, ha⟩
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact ha
    · rw [Ne, Submodule.Quotient.mk_eq_zero, mem_coordVarIdeal_univ_iff_coeff_zero]; simp
  | insert t Z' htZ ih =>
    have hcompl : insert t (((insert t Z' : Finset τ) : Set τ)ᶜ) = ((Z' : Set τ)ᶜ) := by
      ext j; simp only [Set.mem_insert_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert]
      by_cases hjt : j = t <;> simp [hjt, htZ]
    rw [hstep _ t (by simp), hcompl, ih, Finset.card_insert_of_notMem htZ, Nat.cast_add,
      Nat.cast_one]

/-- Over a field `K`, `MvPolynomial σ K ⧸ coordVarIdeal K ((Z : Set σ)ᶜ)` has graded depth `Z.card`.
-/
theorem mvPolyGradedDepth_quotient_coordVarIdeal_compl {K : Type u} {σ : Type v} [Field K]
    (Z : Finset σ) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ coordVarIdeal K ((Z : Set σ)ᶜ)) = (Z.card : ℕ∞) := by
  let Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K := AlgEquiv.refl
  have hid : (coordVarIdeal K ((Z : Set σ)ᶜ)).map Φ.toRingHom = coordVarIdeal K ((Z : Set σ)ᶜ) :=
    Ideal.map_id _
  have h0 := mvPolyGradedDepth_quotient_map_coordVarIdeal_compl Φ (Ideal.map_id _) Z
  exact (mvPolyGradedDepth_congr (Submodule.quotEquivOfEq _ _ hid)).symm.trans h0

/-- Over a field `K`, `(coordGradedAlgRetract K ℛ hℛ Z).RetractModule` has graded depth `Z.card`.
-/
theorem mvPolyGradedDepth_coordGradedAlgRetract {K : Type u} {σ : Type v} {G : Type*} [Field K]
    [AddCommMonoid G] {ℛ : G → Submodule K (MvPolynomial σ K)}
    (hℛ : ∀ (g : G) ⦃p : MvPolynomial σ K⦄, p ∈ ℛ g → ∀ α : σ →₀ ℕ, monomial α (p.coeff α) ∈ ℛ g)
    (Z : Finset σ) :
    mvPolyGradedDepth K σ (coordGradedAlgRetract K ℛ hℛ Z).RetractModule = (Z.card : ℕ∞) := by
  let ρ := coordGradedAlgRetract K ℛ hℛ Z
  rw [mvPolyGradedDepth_congr ((retractModuleLinearEquivQuotient ρ).trans
    (Submodule.quotEquivOfEq _ _ (ker_coordGradedAlgRetract_endomorphism hℛ Z))),
    mvPolyGradedDepth_quotient_coordVarIdeal_compl]

end CoordDepth

namespace GradedAlgRetract

section MultigradedClassification
universe u v
variable {K : Type u} {σ : Type v} [Field K]

/-- Every $\mathbb{Z}^\sigma$-graded $K$-algebra retract of `MvPolynomial σ K` sends each variable
`X i` to `0` or `X i`. -/
theorem endomorphism_X_eq_zero_or_self (ρ : GradedAlgRetract (multigradedPiece K σ)) (i : σ) :
    ρ.endomorphism (X i) = 0 ∨ ρ.endomorphism (X i) = X i := by
  classical
  have hmem : ρ.endomorphism (X i) ∈
      multigradedPiece K σ (natToIntMultigrade (Finsupp.single i 1)) := by
    simpa [natToIntMultigrade_single] using
      ρ.map_mem (Finsupp.single i 1) (X_mem_multigradedPiece i)
  let c : K := (ρ.endomorphism (X i)).coeff (Finsupp.single i 1)
  have hmon : ρ.endomorphism (X i) = c • X i := by
    have h1 := eq_monomial_of_mem_multigradedPiece hmem
    change ρ.endomorphism (X i) = monomial (Finsupp.single i 1) c at h1
    rw [h1, X, smul_monomial, smul_eq_mul, mul_one]
  have hidem : (c * c) • (X i : MvPolynomial σ K) = c • X i := by
    calc (c * c) • (X i : MvPolynomial σ K) = c • ρ.endomorphism (X i) := by rw [hmon, smul_smul]
      _ = ρ.endomorphism (ρ.endomorphism (X i)) := by rw [← map_smul, ← hmon]
      _ = c • X i := by rw [ρ.endomorphism_endomorphism, hmon]
  have hc_eq : c * c = c := by
    have hcoeff := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single i 1)) hidem
    simpa [X, coeff_monomial] using hcoeff
  have hmul : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc_eq, sub_self]
  rcases mul_eq_zero.mp hmul with hc0 | hc1
  · left; rw [hmon, hc0, zero_smul]
  · right; rw [hmon, sub_eq_zero.mp hc1, one_smul]

/-- Finite set of variables fixed by `ρ` when `[Finite σ]`. -/
noncomputable def supportVars {G : Type*} [AddCommMonoid G]
    {ℛ : G → Submodule K (MvPolynomial σ K)} (ρ : GradedAlgRetract ℛ) [Finite σ] : Finset σ :=
  {i : σ | ρ.endomorphism (X i) ≠ 0}.toFinite.toFinset

@[simp, grind =] theorem mem_supportVars_iff {G : Type*} [AddCommMonoid G]
    {ℛ : G → Submodule K (MvPolynomial σ K)} {ρ : GradedAlgRetract ℛ} [Finite σ] {i : σ} :
    i ∈ ρ.supportVars ↔ ρ.endomorphism (X i) ≠ 0 := by simp [supportVars]

/-- Over `[Finite σ]`, every `ρ : GradedAlgRetract (multigradedPiece K σ)` equals the coordinate
retract onto `ρ.supportVars`. -/
theorem eq_coordGradedAlgRetract_supportVars [Finite σ]
    (ρ : GradedAlgRetract (multigradedPiece K σ)) :
    ρ = coordGradedAlgRetract K (multigradedPiece K σ)
      monomial_coeff_mem_multigradedPiece ρ.supportVars := by
  ext1; refine algHom_ext fun i ↦ ?_
  rcases ρ.endomorphism_X_eq_zero_or_self i with h0 | hX
  · rw [h0, coordGradedAlgRetract_X_of_notMem _ (by simp [h0])]
  · rw [hX, coordGradedAlgRetract_X_of_mem _ (by simp [hX, X_ne_zero i])]

/-- Over `[Fintype σ]`, every `ρ : GradedAlgRetract (multigradedPiece K σ)` equals
`coordGradedAlgRetract` on `Finset.univ.filter fun i ↦ ρ.endomorphism (X i) ≠ 0`. -/
theorem eq_coordGradedAlgRetract [Fintype σ] (ρ : GradedAlgRetract (multigradedPiece K σ))
    [DecidablePred fun i : σ ↦ ρ.endomorphism (X i) ≠ 0] :
    ρ = coordGradedAlgRetract K (multigradedPiece K σ) monomial_coeff_mem_multigradedPiece
      (Finset.univ.filter fun i ↦ ρ.endomorphism (X i) ≠ 0) := by
  convert ρ.eq_coordGradedAlgRetract_supportVars using 2; ext i; simp

/-- Graded depth of a multigraded retract module equals `ρ.supportVars.card`. -/
theorem mvPolyGradedDepth_retractModule_multigradedPiece_supportVars [Finite σ]
    (ρ : GradedAlgRetract (multigradedPiece K σ)) :
    mvPolyGradedDepth K σ ρ.RetractModule = (ρ.supportVars.card : ℕ∞) := by
  conv_lhs => rw [ρ.eq_coordGradedAlgRetract_supportVars]
  exact mvPolyGradedDepth_coordGradedAlgRetract monomial_coeff_mem_multigradedPiece ρ.supportVars

/-- Over `[Fintype σ]`, `mvPolyGradedDepth K σ ρ.RetractModule` equals the number of variables not
annihilated by `ρ.endomorphism`. -/
theorem mvPolyGradedDepth_retractModule_multigradedPiece [Fintype σ]
    (ρ : GradedAlgRetract (multigradedPiece K σ))
    [DecidablePred fun i : σ ↦ ρ.endomorphism (X i) ≠ 0] :
    mvPolyGradedDepth K σ ρ.RetractModule =
      ((Finset.univ.filter fun i ↦ ρ.endomorphism (X i) ≠ 0).card : ℕ∞) := by
  rw [ρ.mvPolyGradedDepth_retractModule_multigradedPiece_supportVars]; congr 2; ext i; simp

end MultigradedClassification

section ZGradedClassification
universe u v

/-- Restriction of `ρ : GradedAlgRetract (zGradedPiece K σ)` to an idempotent `K`-linear
endomorphism of `zGradedPiece K σ 1`. -/
noncomputable def linearPart {K σ : Type*} [CommSemiring K]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) : zGradedPiece K σ 1 →ₗ[K] zGradedPiece K σ 1 :=
  (ρ.endomorphism.toLinearMap.comp (zGradedPiece K σ 1).subtype).codRestrict
    (zGradedPiece K σ 1) fun x ↦ ρ.map_mem 1 x.property

@[simp, grind =] theorem coe_linearPart_apply {K σ : Type*} [CommSemiring K]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) (x : zGradedPiece K σ 1) :
    (ρ.linearPart x : MvPolynomial σ K) = ρ.endomorphism (x : MvPolynomial σ K) := rfl

/-- `ρ.linearPart` is idempotent: `ρ.linearPart ∘ₗ ρ.linearPart = ρ.linearPart`. -/
theorem linearPart_comp_self {K σ : Type*} [CommSemiring K]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) : ρ.linearPart ∘ₗ ρ.linearPart = ρ.linearPart :=
  LinearMap.ext fun x ↦ Subtype.ext (ρ.endomorphism_endomorphism x.val)

/-- Rank `Module.finrank K (LinearMap.range ρ.linearPart)` of a $\mathbb{Z}$-graded retract `ρ`. -/
noncomputable def zRank {K σ : Type*} [CommSemiring K]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) : ℕ :=
  Module.finrank K (LinearMap.range ρ.linearPart)

/-- Definitional unfolding of `MvPolynomial.GradedAlgRetract.zRank`. -/
lemma zRank_def {K σ : Type*} [CommSemiring K] (ρ : GradedAlgRetract (zGradedPiece K σ)) :
    ρ.zRank = Module.finrank K (LinearMap.range ρ.linearPart) := rfl

/-- Over `[CommRing K]`, `zGradedPiece K σ 1` decomposes as `range ρ.linearPart ⊕ ker ρ.linearPart`.
-/
theorem isCompl_range_ker_linearPart {K σ : Type*} [CommRing K]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) :
    IsCompl (LinearMap.range ρ.linearPart) (LinearMap.ker ρ.linearPart) :=
  LinearMap.IsIdempotentElem.isCompl ρ.linearPart_comp_self

variable {K : Type u} {σ : Type v} [Field K]

/-- For `[Fintype σ]`, `ρ.zRank ≤ Fintype.card σ`. -/
theorem zRank_le_card [Fintype σ] (ρ : GradedAlgRetract (zGradedPiece K σ)) :
    ρ.zRank ≤ Fintype.card σ := by
  have h := LinearMap.finrank_range_add_finrank_ker ρ.linearPart
  rw [finrank_zGradedPiece_one, ← zRank_def] at h; omega

/-- Every `ℤ`-graded retract `ρ` over `[Field K] [Fintype σ]` is conjugated by a `ℤ`-graded
`K`-algebra equivalence `Φ : MvPolynomial (Fin ρ.zRank ⊕ Fin (Fintype.card σ - ρ.zRank)) K ≃ₐ[K]
MvPolynomial σ K` (preserving `zGradedPiece` and `coordVarIdeal K Set.univ`) to the coordinate
retract onto `Finset.univ.map Function.Embedding.inl`. -/
theorem exists_zGradedAlgEquiv_coordGradedAlgRetract [Fintype σ]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) :
    ∃ Φ : MvPolynomial (Fin ρ.zRank ⊕ Fin (Fintype.card σ - ρ.zRank)) K ≃ₐ[K] MvPolynomial σ K,
      (∀ (d : ℤ) (p : MvPolynomial (Fin ρ.zRank ⊕ Fin (Fintype.card σ - ρ.zRank)) K),
        p ∈ zGradedPiece K _ d ↔ Φ p ∈ zGradedPiece K σ d) ∧
      (coordVarIdeal K Set.univ).map Φ.toRingHom = coordVarIdeal K (Set.univ : Set σ) ∧
      ρ.endomorphism.comp Φ.toAlgHom =
        Φ.toAlgHom.comp (coordGradedAlgRetract K (zGradedPiece K _)
          monomial_coeff_mem_zGradedPiece
          (Finset.univ.map Function.Embedding.inl)).endomorphism := by
  let R₁ := zGradedPiece K σ 1
  let τ := Fin ρ.zRank ⊕ Fin (Fintype.card σ - ρ.zRank)
  have hker_dim : Module.finrank K (LinearMap.ker ρ.linearPart) = Fintype.card σ - ρ.zRank := by
    have h := LinearMap.finrank_range_add_finrank_ker ρ.linearPart
    rw [finrank_zGradedPiece_one, ← zRank_def] at h; omega
  let bIm := Module.finBasisOfFinrankEq K (LinearMap.range ρ.linearPart) (rfl : _ = ρ.zRank)
  let bKer := Module.finBasisOfFinrankEq K (LinearMap.ker ρ.linearPart) hker_dim
  let bR₁ : Module.Basis τ K R₁ :=
    (bIm.prod bKer).map (Submodule.prodEquivOfIsCompl _ _ ρ.isCompl_range_ker_linearPart)
  let bτ : Module.Basis τ K (zGradedPiece K τ 1) := zGradedPieceOneBasis K τ
  let bσ : Module.Basis σ K R₁ := zGradedPieceOneBasis K σ
  let L : zGradedPiece K τ 1 ≃ₗ[K] R₁ := bτ.equiv bR₁ (Equiv.refl τ)
  let φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K := aeval fun t : τ ↦ (bR₁ t : MvPolynomial σ K)
  let ψ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
    aeval fun i : σ ↦ (L.symm (bσ i) : MvPolynomial τ K)
  have hφ_R₁ (u : zGradedPiece K τ 1) : φ (u : MvPolynomial τ K) = (L u : MvPolynomial σ K) := by
    refine LinearMap.congr_fun (f := φ.toLinearMap.comp (zGradedPiece K τ 1).subtype)
      (g := R₁.subtype.comp L.toLinearMap) (bτ.ext fun t ↦ ?_) u
    change φ (bτ t : MvPolynomial τ K) = (L (bτ t) : MvPolynomial σ K)
    rw [zGradedPieceOneBasis_apply, aeval_X, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hψ_R₁ (v : R₁) : ψ (v : MvPolynomial σ K) = (L.symm v : MvPolynomial τ K) := by
    refine LinearMap.congr_fun (f := ψ.toLinearMap.comp R₁.subtype)
      (g := (zGradedPiece K τ 1).subtype.comp L.symm.toLinearMap) (bσ.ext fun i ↦ ?_) v
    change ψ (bσ i : MvPolynomial σ K) = (L.symm (bσ i) : MvPolynomial τ K)
    rw [zGradedPieceOneBasis_apply, aeval_X]
  let Φ : MvPolynomial τ K ≃ₐ[K] MvPolynomial σ K :=
    AlgEquiv.ofAlgHom φ ψ
      (algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        rw [← zGradedPieceOneBasis_apply (K := K) (σ := σ) i, hψ_R₁ (bσ i),
          hφ_R₁ (L.symm (bσ i)), L.apply_symm_apply])
      (algHom_ext fun t ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        rw [← zGradedPieceOneBasis_apply (K := K) (σ := τ) t, hφ_R₁ (bτ t),
          hψ_R₁ (L (bτ t)), L.symm_apply_apply])
  have hΦ_deg (d : ℤ) (p : MvPolynomial τ K) :
      p ∈ zGradedPiece K τ d ↔ Φ p ∈ zGradedPiece K σ d := by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rw [zGradedPiece_def, mem_weightedHomogeneousSubmodule] at hp ⊢
      exact IsWeightedHomogeneous.aeval hp fun t ↦
        (mem_weightedHomogeneousSubmodule K _ _ _).mp ((bR₁ t).property)
    · have hp' : Φ.symm (Φ p) ∈ zGradedPiece K τ d := by
        rw [zGradedPiece_def, mem_weightedHomogeneousSubmodule] at hp ⊢
        exact IsWeightedHomogeneous.aeval hp fun i ↦
          (mem_weightedHomogeneousSubmodule K _ _ _).mp (L.symm (bσ i)).property
      simpa using hp'
  have hΦ_𝔪 : (coordVarIdeal K (Set.univ : Set τ)).map Φ.toRingHom =
      coordVarIdeal K (Set.univ : Set σ) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨t, -, rfl⟩
      change Φ (X t) ∈ coordVarIdeal K (Set.univ : Set σ)
      rw [mem_coordVarIdeal_univ_iff_coeff_zero]
      have h1 : Φ (X t) ∈ zGradedPiece K σ 1 := (hΦ_deg 1 (X t)).mp (X_mem_zGradedPiece t)
      by_contra hc; have := mem_zGradedPiece_iff.mp h1 hc; simp at this
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      have h1 : Φ.symm (X i) ∈ coordVarIdeal K (Set.univ : Set τ) := by
        rw [mem_coordVarIdeal_univ_iff_coeff_zero]
        have hm : Φ.symm (X i) ∈ zGradedPiece K τ 1 :=
          (hΦ_deg 1 _).mpr (by simpa using X_mem_zGradedPiece i)
        by_contra hc; have := mem_zGradedPiece_iff.mp hm hc; simp at this
      simpa using Ideal.mem_map_of_mem Φ.toRingHom h1
  refine ⟨Φ, hΦ_deg, hΦ_𝔪, algHom_ext fun t ↦ ?_⟩
  change ρ.endomorphism (Φ (X t)) =
    Φ ((coordGradedAlgRetract K (zGradedPiece K τ) monomial_coeff_mem_zGradedPiece
      (Finset.univ.map Function.Embedding.inl)).endomorphism (X t))
  have hΦX : ∀ s : τ, Φ (X s) = ((bR₁ s : R₁) : MvPolynomial σ K) := fun s ↦ aeval_X _ s
  cases t with
  | inl j =>
    have hb : bR₁ (Sum.inl j) = (bIm j : R₁) := by
      change Submodule.prodEquivOfIsCompl _ _ ρ.isCompl_range_ker_linearPart
          ((bIm.prod bKer) (Sum.inl j)) = (bIm j : R₁)
      rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    obtain ⟨w, hw⟩ := (bIm j).property
    have hfix : ρ.endomorphism ((bIm j : R₁) : MvPolynomial σ K) = (bIm j : R₁) := by
      change (ρ.linearPart (bIm j : R₁) : MvPolynomial σ K) = (bIm j : R₁)
      rw [← hw]; exact congrArg Subtype.val (LinearMap.congr_fun ρ.linearPart_comp_self w)
    have hmem_inl : (Sum.inl j : τ) ∈ Finset.univ.map Function.Embedding.inl := by simp
    rw [coordGradedAlgRetract_X_of_mem _ hmem_inl, hΦX, hb, hfix]
  | inr j =>
    have hb : bR₁ (Sum.inr j) = (bKer j : R₁) := by
      change Submodule.prodEquivOfIsCompl _ _ ρ.isCompl_range_ker_linearPart
          ((bIm.prod bKer) (Sum.inr j)) = (bKer j : R₁)
      rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
        Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
    have hzero : ρ.endomorphism ((bKer j : R₁) : MvPolynomial σ K) = 0 := by
      change (ρ.linearPart (bKer j : R₁) : MvPolynomial σ K) = 0
      rw [LinearMap.mem_ker.mp (bKer j).property, Submodule.coe_zero]
    have hnot_inr : (Sum.inr j : τ) ∉ Finset.univ.map Function.Embedding.inl := by simp
    rw [coordGradedAlgRetract_X_of_notMem _ hnot_inr, map_zero, hΦX, hb, hzero]

/-- Over `[Field K] [Finite σ]`, the graded depth of `ρ.RetractModule` for any `ℤ`-graded retract
`ρ` equals `(ρ.zRank : ℕ∞)`. -/
@[simp, grind =] theorem mvPolyGradedDepth_retractModule_zGradedPiece [Finite σ]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) :
    mvPolyGradedDepth K σ ρ.RetractModule = (ρ.zRank : ℕ∞) := by
  cases nonempty_fintype σ
  obtain ⟨Φ, _, hΦ_𝔪, hconj⟩ := ρ.exists_zGradedAlgEquiv_coordGradedAlgRetract
  let Z_inl : Finset (Fin ρ.zRank ⊕ Fin (Fintype.card σ - ρ.zRank)) :=
    Finset.univ.map Function.Embedding.inl
  let ρ₀ := coordGradedAlgRetract K (zGradedPiece K _) monomial_coeff_mem_zGradedPiece Z_inl
  have hker : RingHom.ker ρ.endomorphism.toRingHom =
      (coordVarIdeal K ((Z_inl : Set _)ᶜ)).map Φ.toRingHom := by
    rw [← ker_coordGradedAlgRetract_endomorphism monomial_coeff_mem_zGradedPiece Z_inl]
    ext p
    rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective]
    refine ⟨fun hp ↦ ⟨Φ.symm p, RingHom.mem_ker.mpr <| Φ.injective ?_, Φ.apply_symm_apply p⟩, ?_⟩
    · have hc : ρ.endomorphism (Φ (Φ.symm p)) = Φ (ρ₀.endomorphism (Φ.symm p)) :=
        AlgHom.congr_fun hconj (Φ.symm p)
      rw [Φ.apply_symm_apply] at hc
      change ρ.endomorphism p = 0 at hp
      rw [hp] at hc; exact hc.symm.trans (map_zero Φ).symm
    · rintro ⟨q, hq, rfl⟩
      have hc : ρ.endomorphism (Φ q) = Φ (ρ₀.endomorphism q) := AlgHom.congr_fun hconj q
      have hq0 : ρ₀.endomorphism q = 0 := RingHom.mem_ker.mp hq
      change ρ.endomorphism (Φ q) = 0
      rw [hc, hq0, map_zero]
  have hcard : Z_inl.card = ρ.zRank := by simp [Z_inl]
  rw [mvPolyGradedDepth_congr ((retractModuleLinearEquivQuotient ρ).trans
    (Submodule.quotEquivOfEq _ _ hker)),
    mvPolyGradedDepth_quotient_map_coordVarIdeal_compl Φ hΦ_𝔪 Z_inl, hcard]

/-- Over `[Finite σ]`, every graded piece `ρ.piece d` of a `ℤ`-graded retract is finite-dimensional
over `K`. -/
instance instModuleFinitePieceZGraded [Finite σ] (ρ : GradedAlgRetract (zGradedPiece K σ))
    (d : ℤ) : Module.Finite K (ρ.piece d) :=
  Module.Finite.of_injective
    ((ρ.valLinearMap.comp (ρ.piece d).subtype).codRestrict (zGradedPiece K σ d) fun y ↦
      mem_piece_iff.mp y.property)
    fun _ _ h ↦ by
      have hv := congrArg Subtype.val h
      exact Subtype.ext (RetractModule.ext (Subtype.ext hv))

/-- Over `[Field K] [Finite σ]`, `Module.finrank K (ρ.piece d)` equals `Nat.card` of the exponent
tuples in `Fin ρ.zRank →₀ ℕ` summing to `d`. -/
theorem finrank_piece_zGradedPiece [Finite σ] (ρ : GradedAlgRetract (zGradedPiece K σ)) (d : ℤ) :
    Module.finrank K (ρ.piece d) =
      Nat.card {α : Fin ρ.zRank →₀ ℕ // (∑ i : Fin ρ.zRank, α i : ℤ) = d} := by
  cases nonempty_fintype σ
  obtain ⟨Φ, hΦ_deg, _, hconj⟩ := ρ.exists_zGradedAlgEquiv_coordGradedAlgRetract
  let τ := Fin ρ.zRank ⊕ Fin (Fintype.card σ - ρ.zRank)
  let Z_inl : Finset τ := Finset.univ.map Function.Embedding.inl
  let ρ₀ := coordGradedAlgRetract K (zGradedPiece K τ) monomial_coeff_mem_zGradedPiece Z_inl
  let ι : MvPolynomial (Fin ρ.zRank) K →ₐ[K] MvPolynomial τ K :=
    aeval fun j ↦ (X (Sum.inl j) : MvPolynomial τ K)
  let π : MvPolynomial τ K →ₐ[K] MvPolynomial (Fin ρ.zRank) K :=
    aeval (Sum.elim (X : Fin ρ.zRank → MvPolynomial (Fin ρ.zRank) K) 0)
  have hιπ : ι.comp π = ρ₀.endomorphism := algHom_ext fun t ↦ by
    cases t with
    | inl j =>
      simp [ι, π, ρ₀, coordGradedAlgRetract_X_of_mem _ (by simp [Z_inl] : Sum.inl j ∈ Z_inl)]
    | inr j =>
      simp [ι, π, ρ₀, coordGradedAlgRetract_X_of_notMem _ (by simp [Z_inl] : Sum.inr j ∉ Z_inl)]
  have hπι : π.comp ι = AlgHom.id K _ := algHom_ext fun j ↦ by simp [ι, π]
  have hπ_deg (q : MvPolynomial τ K) (hq : q ∈ zGradedPiece K τ d) :
      π q ∈ zGradedPiece K (Fin ρ.zRank) d := by
    rw [zGradedPiece_def, mem_weightedHomogeneousSubmodule] at hq ⊢
    exact IsWeightedHomogeneous.aeval hq fun t ↦ by
      cases t with
      | inl j => exact (mem_weightedHomogeneousSubmodule K _ _ _).mp (X_mem_zGradedPiece j)
      | inr _ => exact (mem_weightedHomogeneousSubmodule K _ _ _).mp (zGradedPiece K _ 1).zero_mem
  have hι_deg (p : MvPolynomial (Fin ρ.zRank) K) (hp : p ∈ zGradedPiece K (Fin ρ.zRank) d) :
      Φ (ι p) ∈ zGradedPiece K σ d := (hΦ_deg d (ι p)).mp <| by
    rw [zGradedPiece_def, mem_weightedHomogeneousSubmodule] at hp ⊢
    exact IsWeightedHomogeneous.aeval hp fun j ↦
      (mem_weightedHomogeneousSubmodule K _ _ _).mp (X_mem_zGradedPiece (Sum.inl j))
  have hsub (p : MvPolynomial (Fin ρ.zRank) K) : Φ (ι p) ∈ ρ.subalgebra := by
    rw [mem_subalgebra_iff]
    have hc : ρ.endomorphism (Φ (ι p)) = Φ (ρ₀.endomorphism (ι p)) := AlgHom.congr_fun hconj (ι p)
    have hρ₀ : ρ₀.endomorphism (ι p) = ι p := by
      rw [← hιπ, AlgHom.comp_apply, show π (ι p) = p from AlgHom.congr_fun hπι p]
    rw [hc, hρ₀]
  let e : zGradedPiece K (Fin ρ.zRank) d ≃ₗ[K] ρ.piece d :=
    { toFun := fun p ↦ ⟨⟨⟨Φ (ι p.val), hsub p.val⟩⟩, mem_piece_iff.mpr (hι_deg p.val p.property)⟩
      invFun := fun y ↦ ⟨π (Φ.symm y.val.val.val), hπ_deg _
        ((hΦ_deg d _).mpr (by rw [Φ.apply_symm_apply]; exact mem_piece_iff.mp y.property))⟩
      left_inv := fun p ↦ Subtype.ext <| by
        change π (Φ.symm (Φ (ι p.val))) = p.val
        rw [Φ.symm_apply_apply]; exact AlgHom.congr_fun hπι p.val
      right_inv := fun y ↦ Subtype.ext <| RetractModule.ext <| Subtype.ext <| by
        have hy_fix : ρ.endomorphism y.val.val.val = y.val.val.val :=
            ρ.endomorphism_coe_subalgebra y.val.val
        have hc : ρ.endomorphism (Φ (Φ.symm y.val.val.val)) =
            Φ (ρ₀.endomorphism (Φ.symm y.val.val.val)) :=
          AlgHom.congr_fun hconj (Φ.symm y.val.val.val)
        change Φ ((ι.comp π) (Φ.symm y.val.val.val)) = y.val.val.val
        rw [hιπ, ← hc, Φ.apply_symm_apply, hy_fix]
      map_add' := fun p q ↦ Subtype.ext <| RetractModule.ext <| Subtype.ext <|
        map_add (Φ.toAlgHom.comp ι) p.val q.val
      map_smul' := fun c p ↦ Subtype.ext <| RetractModule.ext <| Subtype.ext <|
        map_smul (Φ.toAlgHom.comp ι) c p.val }
  rw [← e.finrank_eq, finrank_zGradedPiece_eq_natCard]

end ZGradedClassification
end GradedAlgRetract

end MvPolynomial
