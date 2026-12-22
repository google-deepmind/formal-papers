module

public import PaperLib.Algebra.NonAssociative.Leibniz.CentralSeries
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Automorphisms, Characteristic Ideals, Stabilizers, and Matrix Representations

This module develops the automorphism group theory of left Leibniz algebras over arbitrary
commutative rings: basis criteria for bracket preservation, promotion of bijective homomorphisms
to equivalences, the group and faithful distributive action structure on `LeftLeibnizAlgebra.Aut`,
isomorphism transport and characteristic invariance of the Leibniz kernel, derived ideal,
one-sided and two-sided centers, and transfinite/finite central series, elementwise and subset
pointwise stabilizers, canonical injective matrix representations into `Matrix n n R` and
`Matrix.GeneralLinearGroup n R` with image characterizations, and the explicit non-abelian
automorphism group of the two-dimensional cyclic non-Lie left Leibniz algebra `CyclicLeibniz R`.

## Main declarations

- `LeibnizHom.map_lie_iff_basis`, `LeibnizHom.mkOfBasis`: basis criterion and constructor for
  left Leibniz algebra homomorphisms.
- `LeibnizEquiv.ofBijective`, `LeibnizEquiv.mkOfBasis`: promotion of bijective homomorphisms and
  basis constructor for left Leibniz algebra equivalences.
- `LeibnizEquiv.instGroup`, `LeibnizEquiv.instDistribMulAction`,
  `LeftLeibnizAlgebra.Aut`: automorphism group structure and faithful `R`-linear action on `L`.
- `LeftLeibnizAlgebra.map_leibnizKernel`, `LeftLeibnizAlgebra.map_derivedIdeal`,
  `LeftLeibnizAlgebra.map_leftCenter`, `LeftLeibnizAlgebra.map_rightCenter`,
  `LeftLeibnizAlgebra.map_center`, `LeftLeibnizAlgebra.map_lowerCentralSeries`,
  `LeftLeibnizAlgebra.map_upperCentralSeries`: transport of canonical ideals, subalgebras, and
  central series along `LeibnizEquiv`, together with characteristic specializations under `Aut`.
- `LeftLeibnizAlgebra.Aut.stabilizer`, `LeftLeibnizAlgebra.Aut.fixingSubgroup`,
  `LeftLeibnizAlgebra.Aut.fixingSubgroup_span_singleton`: elementwise and pointwise centralizer
  subgroups in `Aut R L`.
- `LeftLeibnizAlgebra.Aut.toLinearEquivMonoidHom`,
  `LeftLeibnizAlgebra.Aut.toMatrixMonoidHom`, `LeftLeibnizAlgebra.Aut.toGLMonoidHom`,
  `LeftLeibnizAlgebra.Aut.mem_range_toGLMonoidHom_iff`,
  `LeftLeibnizAlgebra.Aut.mem_range_toMatrixMonoidHom_iff`,
  `LeftLeibnizAlgebra.Aut.mulEquivRangeGL`: canonical matrix representations and image
  characterizations with respect to a finite basis.
- `CyclicLeibniz.basis`, `CyclicLeibniz.autOfUnits`,
  `CyclicLeibniz.mem_range_toGLMonoidHom_basis_iff`,
  `CyclicLeibniz.exists_aut_mul_ne_mul_rat`: basis and full matrix-group determination of
  `Aut R (CyclicLeibniz R)`, witnessing non-commutativity over `ℚ`.

## References

* Leonid A. Kurdachenko, Oleksandr O. Pypka, Igor Ya. Subbotin, *Some three-dimensional
  non-nilpotent Leibniz algebras: automorphism groups*, arXiv:2407.14692 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u v w w₁

/-! ### Basis criteria for homomorphisms and equivalences -/

namespace LeibnizHom

section Basis

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {ι : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Given an `R`-basis `b` of `L₁`, an `R`-linear map `f : L₁ →ₗ[R] L₂` preserves all brackets on
`L₁` if and only if it preserves brackets on pairs of basis elements `b i, b j`. -/
theorem map_lie_iff_basis (b : Module.Basis ι R L₁) (f : L₁ →ₗ[R] L₂) :
    (∀ x y : L₁, f ⁅x, y⁆ = ⁅f x, f y⁆) ↔ ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆ := by
  refine ⟨fun h i j ↦ h (b i) (b j), fun h x y ↦ ?_⟩
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  have hy : y ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨i, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv => rcases hv with ⟨j, rfl⟩; exact h i j
    | zero => simp
    | add v₁ v₂ _ _ hv₁ hv₂ => simp [hv₁, hv₂]
    | smul s v _ hv => simp [hv]
  | zero => simp
  | add u₁ u₂ _ _ hu₁ hu₂ => simp [hu₁, hu₂]
  | smul r u _ hu => simp [hu]

/-- Constructs a left Leibniz algebra homomorphism `LeibnizHom R L₁ L₂` from an `R`-linear map
preserving brackets on an `R`-basis `b` of `L₁`. -/
def mkOfBasis (b : Module.Basis ι R L₁) (f : L₁ →ₗ[R] L₂)
    (hf : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆) : LeibnizHom R L₁ L₂ where
  toLinearMap := f
  map_lie' := (map_lie_iff_basis b f).mpr hf

@[simp, grind =] theorem mkOfBasis_apply (b : Module.Basis ι R L₁) (f : L₁ →ₗ[R] L₂)
    (hf : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆) (x : L₁) :
    mkOfBasis b f hf x = f x := rfl

@[simp] theorem toLinearMap_mkOfBasis (b : Module.Basis ι R L₁) (f : L₁ →ₗ[R] L₂)
    (hf : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆) :
    (mkOfBasis b f hf : L₁ →ₗ[R] L₂) = f := rfl

end Basis

end LeibnizHom

/-! ### Bijective promotion, basis constructor, and automorphism group on `LeibnizEquiv` -/

namespace LeibnizEquiv

section Constructors

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {ι : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Every left Leibniz algebra equivalence is bijective. -/
protected theorem bijective (e : LeibnizEquiv R L₁ L₂) : Function.Bijective e :=
  e.toLinearEquiv.bijective

/-- Every left Leibniz algebra equivalence is injective. -/
protected theorem injective (e : LeibnizEquiv R L₁ L₂) : Function.Injective e :=
  e.toLinearEquiv.injective

/-- Every left Leibniz algebra equivalence is surjective. -/
protected theorem surjective (e : LeibnizEquiv R L₁ L₂) : Function.Surjective e :=
  e.toLinearEquiv.surjective

/-- Promotes a bijective left Leibniz algebra homomorphism `f : LeibnizHom R L₁ L₂` to a
`LeibnizEquiv R L₁ L₂`. -/
noncomputable def ofBijective (f : LeibnizHom R L₁ L₂) (hf : Function.Bijective f) :
    LeibnizEquiv R L₁ L₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_lie' := f.map_lie'

@[simp, grind =] theorem ofBijective_apply (f : LeibnizHom R L₁ L₂) (hf : Function.Bijective f)
    (x : L₁) : ofBijective f hf x = f x := rfl

@[simp] theorem ofBijective_toLinearEquiv (f : LeibnizHom R L₁ L₂) (hf : Function.Bijective f) :
    (ofBijective f hf : L₁ ≃ₗ[R] L₂) = LinearEquiv.ofBijective f.toLinearMap hf := rfl

@[simp] theorem toLeibnizHom_ofBijective (f : LeibnizHom R L₁ L₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toLeibnizHom = f := by ext x; rfl

/-- Constructs a left Leibniz algebra equivalence `LeibnizEquiv R L₁ L₂` from an `R`-linear
equivalence `e : L₁ ≃ₗ[R] L₂` preserving brackets on an `R`-basis `b` of `L₁`. -/
def mkOfBasis (b : Module.Basis ι R L₁) (e : L₁ ≃ₗ[R] L₂)
    (he : ∀ i j : ι, e ⁅b i, b j⁆ = ⁅e (b i), e (b j)⁆) : LeibnizEquiv R L₁ L₂ where
  toLinearEquiv := e
  map_lie' := (LeibnizHom.map_lie_iff_basis b e.toLinearMap).mpr he

@[simp, grind =] theorem mkOfBasis_apply (b : Module.Basis ι R L₁) (e : L₁ ≃ₗ[R] L₂)
    (he : ∀ i j : ι, e ⁅b i, b j⁆ = ⁅e (b i), e (b j)⁆) (x : L₁) :
    mkOfBasis b e he x = e x := rfl

@[simp] theorem mkOfBasis_symm_apply (b : Module.Basis ι R L₁) (e : L₁ ≃ₗ[R] L₂)
    (he : ∀ i j : ι, e ⁅b i, b j⁆ = ⁅e (b i), e (b j)⁆) (y : L₂) :
    (mkOfBasis b e he).symm y = e.symm y := rfl

@[simp] theorem mkOfBasis_toLinearEquiv (b : Module.Basis ι R L₁) (e : L₁ ≃ₗ[R] L₂)
    (he : ∀ i j : ι, e ⁅b i, b j⁆ = ⁅e (b i), e (b j)⁆) :
    (mkOfBasis b e he : L₁ ≃ₗ[R] L₂) = e := rfl

end Constructors

section AutomorphismGroup

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Group structure on `LeibnizEquiv R L L` under composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (LeibnizEquiv R L L) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := ext e.symm_apply_apply

/-- The multiplicative identity `1` on `LeibnizEquiv R L L` is `LeibnizEquiv.refl`. -/
theorem one_eq_refl : (1 : LeibnizEquiv R L L) = refl := rfl

/-- Multiplication in `LeibnizEquiv R L L` is reverse `trans` (`e₁ * e₂ = e₂.trans e₁`). -/
theorem mul_eq_trans (e₁ e₂ : LeibnizEquiv R L L) : e₁ * e₂ = e₂.trans e₁ := rfl

/-- Inversion in `LeibnizEquiv R L L` is `LeibnizEquiv.symm`. -/
theorem inv_eq_symm (e : LeibnizEquiv R L L) : e⁻¹ = e.symm := rfl

/-- `(1 : LeibnizEquiv R L L)` acts as the identity on `L`. -/
instance instIsOneApplyEqSelf : IsOneApplyEqSelf (LeibnizEquiv R L L) where

/-- `(e₁ * e₂) x = e₁ (e₂ x)` on `LeibnizEquiv R L L`. -/
instance instIsMulApplyEqComp : IsMulApplyEqComp (LeibnizEquiv R L L) where

@[simp] theorem coe_inv (e : LeibnizEquiv R L L) : ⇑e⁻¹ = ⇑e.symm := rfl

@[simp] theorem toLinearEquiv_one : ((1 : LeibnizEquiv R L L) : L ≃ₗ[R] L) = 1 := rfl

@[simp] theorem toLinearEquiv_mul (e₁ e₂ : LeibnizEquiv R L L) :
    ((e₁ * e₂ : LeibnizEquiv R L L) : L ≃ₗ[R] L) = (e₁ : L ≃ₗ[R] L) * e₂ := rfl

@[simp] theorem toLinearEquiv_inv (e : LeibnizEquiv R L L) :
    ((e⁻¹ : LeibnizEquiv R L L) : L ≃ₗ[R] L) = (e : L ≃ₗ[R] L)⁻¹ := rfl

/-- Tautological distributive multiplicative action of `LeibnizEquiv R L L` on `L`. -/
instance instDistribMulAction : DistribMulAction (LeibnizEquiv R L L) L where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero := map_zero
  smul_add := map_add

@[simp, grind =] theorem smul_def (e : LeibnizEquiv R L L) (x : L) : e • x = e x := rfl

/-- The action of `LeibnizEquiv R L L` on `L` is faithful. -/
instance instFaithfulSMul : FaithfulSMul (LeibnizEquiv R L L) L where
  eq_of_smul_eq_smul := ext

/-- Scalar multiplication by `R` commutes with the action of `LeibnizEquiv R L L` on `L`. -/
instance instSMulCommClass : SMulCommClass R (LeibnizEquiv R L L) L where
  smul_comm r e x := (map_smul e r x).symm

/-- The action of `LeibnizEquiv R L L` commutes with scalar multiplication by `R` on `L`. -/
instance instSMulCommClass' : SMulCommClass (LeibnizEquiv R L L) R L :=
  SMulCommClass.symm _ _ _

end AutomorphismGroup

end LeibnizEquiv

/-! ### Automorphism group abbreviation and characteristic invariance -/

namespace LeftLeibnizAlgebra

/-- The automorphism group `Aut(L)` of a left Leibniz `R`-algebra `L`. -/
abbrev Aut (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    Type v :=
  LeibnizEquiv R L L

section EquivInvariance

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

private lemma map_submodule_eq_of_mem_iff (e : LeibnizEquiv R L₁ L₂)
    {M₁ : Submodule R L₁} {M₂ : Submodule R L₂} (h : ∀ x : L₁, e x ∈ M₂ ↔ x ∈ M₁) :
    M₁.map e.toLinearEquiv.toLinearMap = M₂ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map]
  exact ⟨fun ⟨z, hz, hze⟩ ↦ (h x).mpr (e.injective hze ▸ hz), fun hx ↦ ⟨x, (h x).mp hx, rfl⟩⟩

private lemma map_mem_iff_of_map_submodule_eq (e : LeibnizEquiv R L₁ L₂)
    {M₁ : Submodule R L₁} {M₂ : Submodule R L₂}
    (h : M₁.map e.toLinearEquiv.toLinearMap = M₂) {x : L₁} :
    e x ∈ M₂ ↔ x ∈ M₁ := by
  rw [← h, Submodule.mem_map]
  exact ⟨fun ⟨z, hz, hze⟩ ↦ e.injective hze ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma map_ideal_eq_of_map_toSubmodule_eq (e : LeibnizEquiv R L₁ L₂)
    {I₁ : LeftLeibnizIdeal R L₁} {I₂ : LeftLeibnizIdeal R L₂}
    (h : I₁.toSubmodule.map e.toLinearEquiv.toLinearMap = I₂.toSubmodule) :
    I₁.map e.toLeibnizHom = I₂ :=
  LeftLeibnizIdeal.toSubmodule_injective <|
    (I₁.map_toSubmodule_of_surjective e.surjective).trans h

/-- A left Leibniz algebra homomorphism maps `bracketSubmodule R L₁ U V` onto the bracket of the
image submodules. -/
theorem map_bracketSubmodule (f : LeibnizHom R L₁ L₂) (U V : Submodule R L₁) :
    (bracketSubmodule R L₁ U V).map f.toLinearMap =
      bracketSubmodule R L₂ (U.map f.toLinearMap) (V.map f.toLinearMap) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
    intro u hu v hv
    rw [Submodule.mem_comap, LeibnizHom.coe_toLinearMap, f.map_lie]
    exact lie_mem_bracketSubmodule (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  · rw [bracketSubmodule_le_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    change ⁅f u, f v⁆ ∈ (bracketSubmodule R L₁ U V).map f.toLinearMap
    rw [← f.map_lie]
    exact Submodule.mem_map_of_mem (lie_mem_bracketSubmodule hu hv)

/-- Every left Leibniz algebra equivalence maps `leibnizKernel R L₁` onto `leibnizKernel R L₂`. -/
theorem map_leibnizKernel (e : LeibnizEquiv R L₁ L₂) :
    (leibnizKernel R L₁).map e.toLinearEquiv.toLinearMap = leibnizKernel R L₂ := by
  rw [leibnizKernel_def, leibnizKernel_def, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (e.map_lie x x).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective u
    exact ⟨⁅x, x⁆, ⟨x, rfl⟩, e.map_lie x x⟩

/-- Every left Leibniz algebra equivalence maps `leibnizKernelIdeal R L₁` onto
`leibnizKernelIdeal R L₂`. -/
theorem map_leibnizKernelIdeal (e : LeibnizEquiv R L₁ L₂) :
    (leibnizKernelIdeal R L₁).map e.toLeibnizHom = leibnizKernelIdeal R L₂ :=
  map_ideal_eq_of_map_toSubmodule_eq e (map_leibnizKernel e)

@[simp, grind =] theorem map_mem_leibnizKernel_iff (e : LeibnizEquiv R L₁ L₂) {x : L₁} :
    e x ∈ leibnizKernel R L₂ ↔ x ∈ leibnizKernel R L₁ :=
  map_mem_iff_of_map_submodule_eq e (map_leibnizKernel e)

/-- Every left Leibniz algebra equivalence maps `(derivedIdeal R L₁).toSubmodule` onto
`(derivedIdeal R L₂).toSubmodule`. -/
theorem map_derivedIdeal_toSubmodule (e : LeibnizEquiv R L₁ L₂) :
    (derivedIdeal R L₁).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (derivedIdeal R L₂).toSubmodule := by
  have htop : (⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)
  change (derivedIdeal R L₁).toSubmodule.map e.toLeibnizHom.toLinearMap = _
  rw [derivedIdeal_toSubmodule, derivedIdeal_toSubmodule, map_bracketSubmodule]
  change bracketSubmodule R L₂ ((⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap)
    ((⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap) = _
  rw [htop]

/-- Every left Leibniz algebra equivalence maps `derivedIdeal R L₁` onto `derivedIdeal R L₂`. -/
theorem map_derivedIdeal (e : LeibnizEquiv R L₁ L₂) :
    (derivedIdeal R L₁).map e.toLeibnizHom = derivedIdeal R L₂ :=
  map_ideal_eq_of_map_toSubmodule_eq e (map_derivedIdeal_toSubmodule e)

@[simp, grind =] theorem map_mem_derivedIdeal_iff (e : LeibnizEquiv R L₁ L₂) {x : L₁} :
    e x ∈ derivedIdeal R L₂ ↔ x ∈ derivedIdeal R L₁ :=
  map_mem_iff_of_map_submodule_eq e (map_derivedIdeal_toSubmodule e)

/-- Membership transport along `e : LeibnizEquiv R L₁ L₂` for `leftCenter`. -/
@[grind =] theorem map_mem_leftCenter_iff (e : LeibnizEquiv R L₁ L₂) {x : L₁} :
    e x ∈ leftCenter R L₂ ↔ x ∈ leftCenter R L₁ := by
  rw [mem_leftCenter_iff, mem_leftCenter_iff]
  refine ⟨fun h y ↦ e.injective ?_, fun h u ↦ ?_⟩
  · rw [e.map_lie, h (e y), map_zero]
  · obtain ⟨y, rfl⟩ := e.surjective u
    rw [← e.map_lie, h y, map_zero]

/-- Every left Leibniz algebra equivalence maps `(leftCenter R L₁).toSubmodule` onto
`(leftCenter R L₂).toSubmodule`. -/
theorem map_leftCenter_toSubmodule (e : LeibnizEquiv R L₁ L₂) :
    (leftCenter R L₁).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (leftCenter R L₂).toSubmodule :=
  map_submodule_eq_of_mem_iff e fun _ ↦ map_mem_leftCenter_iff e

/-- Every left Leibniz algebra equivalence maps `leftCenter R L₁` onto `leftCenter R L₂`. -/
theorem map_leftCenter (e : LeibnizEquiv R L₁ L₂) :
    (leftCenter R L₁).map e.toLeibnizHom = leftCenter R L₂ :=
  map_ideal_eq_of_map_toSubmodule_eq e (map_leftCenter_toSubmodule e)

/-- Membership transport along `e : LeibnizEquiv R L₁ L₂` for `rightCenter`. -/
@[grind =] theorem map_mem_rightCenter_iff (e : LeibnizEquiv R L₁ L₂) {x : L₁} :
    e x ∈ rightCenter R L₂ ↔ x ∈ rightCenter R L₁ := by
  rw [mem_rightCenter_iff, mem_rightCenter_iff]
  refine ⟨fun h y ↦ e.injective ?_, fun h u ↦ ?_⟩
  · rw [e.map_lie, h (e y), map_zero]
  · obtain ⟨y, rfl⟩ := e.surjective u
    rw [← e.map_lie, h y, map_zero]

/-- Every left Leibniz algebra equivalence maps `(rightCenter R L₁).toSubmodule` onto
`(rightCenter R L₂).toSubmodule`. -/
theorem map_rightCenter_toSubmodule (e : LeibnizEquiv R L₁ L₂) :
    (rightCenter R L₁).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (rightCenter R L₂).toSubmodule :=
  map_submodule_eq_of_mem_iff e fun _ ↦ map_mem_rightCenter_iff e

/-- Every left Leibniz algebra equivalence maps `rightCenter R L₁` onto `rightCenter R L₂`. -/
theorem map_rightCenter (e : LeibnizEquiv R L₁ L₂) :
    (rightCenter R L₁).map e.toLeibnizHom = rightCenter R L₂ :=
  LeftLeibnizSubalgebra.toSubmodule_injective (map_rightCenter_toSubmodule e)

/-- Membership transport along `e : LeibnizEquiv R L₁ L₂` for `center`. -/
@[grind =] theorem map_mem_center_iff (e : LeibnizEquiv R L₁ L₂) {x : L₁} :
    e x ∈ center R L₂ ↔ x ∈ center R L₁ := by
  rw [mem_center_iff, mem_center_iff]
  exact and_congr (by rw [← mem_leftCenter_iff (R := R), ← mem_leftCenter_iff (R := R)]; exact
    map_mem_leftCenter_iff e)
    (by rw [← mem_rightCenter_iff (R := R), ← mem_rightCenter_iff (R := R)]; exact
      map_mem_rightCenter_iff e)

/-- Every left Leibniz algebra equivalence maps `(center R L₁).toSubmodule` onto
`(center R L₂).toSubmodule`. -/
theorem map_center_toSubmodule (e : LeibnizEquiv R L₁ L₂) :
    (center R L₁).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (center R L₂).toSubmodule :=
  map_submodule_eq_of_mem_iff e fun _ ↦ map_mem_center_iff e

/-- Every left Leibniz algebra equivalence maps `center R L₁` onto `center R L₂`. -/
theorem map_center (e : LeibnizEquiv R L₁ L₂) :
    (center R L₁).map e.toLeibnizHom = center R L₂ :=
  map_ideal_eq_of_map_toSubmodule_eq e (map_center_toSubmodule e)

/-- Every left Leibniz algebra equivalence maps `lowerCentralSeries R L₁ n` onto
`lowerCentralSeries R L₂ n` for every natural number `n`. -/
theorem map_lowerCentralSeries_nat (e : LeibnizEquiv R L₁ L₂) (n : ℕ) :
    (lowerCentralSeries R L₁ (n : ℕ)).map e.toLinearEquiv.toLinearMap =
      lowerCentralSeries R L₂ (n : ℕ) := by
  have htop : (⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, lowerCentralSeries_zero, lowerCentralSeries_zero, htop]
  | succ k ih =>
    rcases k with _ | k
    · rw [zero_add, Nat.cast_one, Nat.cast_one, lowerCentralSeries_one, lowerCentralSeries_one,
        htop]
    · have h1v : (1 : Ordinal.{v}) ≤ ((k + 1 : ℕ) : Ordinal.{v}) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have h1w : (1 : Ordinal.{w}) ≤ ((k + 1 : ℕ) : Ordinal.{w}) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      rw [Nat.cast_add_one (k + 1), Nat.cast_add_one (k + 1),
        lowerCentralSeries_add_one h1v, lowerCentralSeries_add_one h1w]
      change (bracketSubmodule R L₁ ⊤ _).map e.toLeibnizHom.toLinearMap = _
      rw [map_bracketSubmodule]
      change bracketSubmodule R L₂ ((⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap)
        ((lowerCentralSeries R L₁ ((k + 1 : ℕ) : Ordinal.{v})).map
          e.toLinearEquiv.toLinearMap) = _
      rw [htop, ih]

/-- Membership transport along `e : LeibnizEquiv R L₁ L₂` for `lowerCentralSeries` at finite
index `n : ℕ`. -/
theorem map_mem_lowerCentralSeries_nat_iff (e : LeibnizEquiv R L₁ L₂) (n : ℕ) {x : L₁} :
    e x ∈ lowerCentralSeries R L₂ (n : ℕ) ↔ x ∈ lowerCentralSeries R L₁ (n : ℕ) :=
  map_mem_iff_of_map_submodule_eq e (map_lowerCentralSeries_nat e n)

/-- Membership transport along `e : LeibnizEquiv R L₁ L₂` for `upperCentralSeries` at finite
index `n : ℕ`. -/
theorem map_mem_upperCentralSeries_nat_iff (e : LeibnizEquiv R L₁ L₂) (n : ℕ) {x : L₁} :
    e x ∈ upperCentralSeries R L₂ (n : ℕ) ↔ x ∈ upperCentralSeries R L₁ (n : ℕ) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, upperCentralSeries_zero, upperCentralSeries_zero,
      LeftLeibnizIdeal.mem_bot, LeftLeibnizIdeal.mem_bot]
    exact map_eq_zero_iff e e.injective
  | succ n ih =>
    rw [Nat.cast_add_one, Nat.cast_add_one, mem_upperCentralSeries_add_one_iff,
      mem_upperCentralSeries_add_one_iff]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun y ↦ (ih (x := ⁅y, x⁆)).mp ?_, fun y ↦ (ih (x := ⁅x, y⁆)).mp ?_⟩
      · rw [e.map_lie]; exact hL (e y)
      · rw [e.map_lie]; exact hR (e y)
    · rintro ⟨hL, hR⟩
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := e.surjective u
        rw [← e.map_lie]; exact (ih (x := ⁅y, x⁆)).mpr (hL y)
      · obtain ⟨y, rfl⟩ := e.surjective u
        rw [← e.map_lie]; exact (ih (x := ⁅x, y⁆)).mpr (hR y)

/-- Every left Leibniz algebra equivalence maps `(upperCentralSeries R L₁ n).toSubmodule` onto
`(upperCentralSeries R L₂ n).toSubmodule` for every `n : ℕ`. -/
theorem map_upperCentralSeries_nat_toSubmodule (e : LeibnizEquiv R L₁ L₂) (n : ℕ) :
    (upperCentralSeries R L₁ (n : ℕ)).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (upperCentralSeries R L₂ (n : ℕ)).toSubmodule :=
  map_submodule_eq_of_mem_iff e fun _ ↦ map_mem_upperCentralSeries_nat_iff e n

/-- Every left Leibniz algebra equivalence maps `upperCentralSeries R L₁ n` onto
`upperCentralSeries R L₂ n` for every `n : ℕ`. -/
theorem map_upperCentralSeries_nat (e : LeibnizEquiv R L₁ L₂) (n : ℕ) :
    (upperCentralSeries R L₁ (n : ℕ)).map e.toLeibnizHom = upperCentralSeries R L₂ (n : ℕ) :=
  map_ideal_eq_of_map_toSubmodule_eq e (map_upperCentralSeries_nat_toSubmodule e n)

end EquivInvariance

section TransfiniteEquivInvariance

variable {R : Type u} {L₁ L₂ : Type v} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Every left Leibniz algebra equivalence in a common universe maps `lowerCentralSeries R L₁ ν`
onto `lowerCentralSeries R L₂ ν` for every ordinal `ν`. -/
theorem map_lowerCentralSeries (e : LeibnizEquiv R L₁ L₂) (ν : Ordinal.{v}) :
    (lowerCentralSeries R L₁ ν).map e.toLinearEquiv.toLinearMap = lowerCentralSeries R L₂ ν := by
  have htop : (⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap = ⊤ :=
    (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)
  induction ν using Ordinal.limitRecOn with
  | zero => rw [lowerCentralSeries_zero, lowerCentralSeries_zero, htop]
  | add_one o ih =>
    by_cases ho : o = 0
    · subst ho; rw [zero_add, lowerCentralSeries_one, lowerCentralSeries_one, htop]
    · have h1 := Order.one_le_iff_ne_zero.mpr ho
      rw [lowerCentralSeries_add_one h1, lowerCentralSeries_add_one h1]
      change (bracketSubmodule R L₁ ⊤ _).map e.toLeibnizHom.toLinearMap = _
      rw [map_bracketSubmodule]
      change bracketSubmodule R L₂ ((⊤ : Submodule R L₁).map e.toLinearEquiv.toLinearMap)
        ((lowerCentralSeries R L₁ o).map e.toLinearEquiv.toLinearMap) = _
      rw [htop, ih]
  | limit o ho ih =>
    rw [lowerCentralSeries_def, lowerCentralSeries_def,
      lowerDCentralSeries_limit L₁ (adSubalgebra R L₁) ho,
      lowerDCentralSeries_limit L₂ (adSubalgebra R L₂) ho]
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Submodule.mem_map, Submodule.mem_iInf]
    constructor
    · rintro ⟨z, hz, hze⟩ μ
      have hzx : z = x := e.injective hze
      subst hzx
      rw [← lowerCentralSeries_def, ← ih μ.val μ.property]
      exact Submodule.mem_map_of_mem (hz μ)
    · intro hx
      refine ⟨x, fun μ ↦ ?_, rfl⟩
      have hμ := hx μ
      rw [← lowerCentralSeries_def, ← ih μ.val μ.property, Submodule.mem_map] at hμ
      obtain ⟨z, hz, hze⟩ := hμ
      exact e.injective hze ▸ hz

@[simp, grind =] theorem map_mem_lowerCentralSeries_iff (e : LeibnizEquiv R L₁ L₂)
    (ν : Ordinal.{v}) {x : L₁} :
    e x ∈ lowerCentralSeries R L₂ ν ↔ x ∈ lowerCentralSeries R L₁ ν :=
  map_mem_iff_of_map_submodule_eq e (map_lowerCentralSeries e ν)

@[simp, grind =] theorem map_mem_upperCentralSeries_iff (e : LeibnizEquiv R L₁ L₂)
    (ν : Ordinal.{v}) {x : L₁} :
    e x ∈ upperCentralSeries R L₂ ν ↔ x ∈ upperCentralSeries R L₁ ν := by
  induction ν using Ordinal.limitRecOn generalizing x with
  | zero =>
    rw [upperCentralSeries_zero, upperCentralSeries_zero, LeftLeibnizIdeal.mem_bot,
      LeftLeibnizIdeal.mem_bot]
    exact map_eq_zero_iff e e.injective
  | add_one o ih =>
    rw [mem_upperCentralSeries_add_one_iff, mem_upperCentralSeries_add_one_iff]
    constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun y ↦ (ih (x := ⁅y, x⁆)).mp ?_, fun y ↦ (ih (x := ⁅x, y⁆)).mp ?_⟩
      · rw [e.map_lie]; exact hL (e y)
      · rw [e.map_lie]; exact hR (e y)
    · rintro ⟨hL, hR⟩
      refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := e.surjective u
        rw [← e.map_lie]; exact (ih (x := ⁅y, x⁆)).mpr (hL y)
      · obtain ⟨y, rfl⟩ := e.surjective u
        rw [← e.map_lie]; exact (ih (x := ⁅x, y⁆)).mpr (hR y)
  | limit o ho ih =>
    rw [upperCentralSeries_def, upperCentralSeries_def,
      mem_upperDCentralSeries_limit_iff L₂ (adSubalgebra R L₂) le_rfl ho,
      mem_upperDCentralSeries_limit_iff L₁ (adSubalgebra R L₁) le_rfl ho]
    exact exists_congr fun μ ↦ and_congr_right fun hμ ↦ ih μ hμ

/-- Every left Leibniz algebra equivalence in a common universe maps
`(upperCentralSeries R L₁ ν).toSubmodule` onto `(upperCentralSeries R L₂ ν).toSubmodule` for every
ordinal `ν`. -/
theorem map_upperCentralSeries_toSubmodule (e : LeibnizEquiv R L₁ L₂) (ν : Ordinal.{v}) :
    (upperCentralSeries R L₁ ν).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (upperCentralSeries R L₂ ν).toSubmodule :=
  map_submodule_eq_of_mem_iff e fun _ ↦ map_mem_upperCentralSeries_iff e ν

/-- Every left Leibniz algebra equivalence in a common universe maps `upperCentralSeries R L₁ ν`
onto `upperCentralSeries R L₂ ν` for every ordinal `ν`. -/
theorem map_upperCentralSeries (e : LeibnizEquiv R L₁ L₂) (ν : Ordinal.{v}) :
    (upperCentralSeries R L₁ ν).map e.toLeibnizHom = upperCentralSeries R L₂ ν :=
  map_ideal_eq_of_map_toSubmodule_eq e (map_upperCentralSeries_toSubmodule e ν)

end TransfiniteEquivInvariance

/-! ### Characteristic ideals, stabilizers, and matrix representations of `Aut R L` -/

namespace Aut

section CharacteristicInvariance

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- `leibnizKernel R L` is characteristic (`Aut R L`-invariant). -/
theorem map_leibnizKernel (f : Aut R L) :
    (leibnizKernel R L).map f.toLinearEquiv.toLinearMap = leibnizKernel R L :=
  LeftLeibnizAlgebra.map_leibnizKernel f

/-- Membership in `leibnizKernel R L` is invariant under `f : Aut R L`. -/
theorem apply_mem_leibnizKernel_iff (f : Aut R L) {x : L} :
    f x ∈ leibnizKernel R L ↔ x ∈ leibnizKernel R L :=
  LeftLeibnizAlgebra.map_mem_leibnizKernel_iff f

/-- `derivedIdeal R L` is a characteristic two-sided ideal of `L`. -/
theorem map_derivedIdeal (f : Aut R L) :
    (derivedIdeal R L).map f.toLeibnizHom = derivedIdeal R L :=
  LeftLeibnizAlgebra.map_derivedIdeal f

/-- `(derivedIdeal R L).toSubmodule` is invariant under `f : Aut R L`. -/
theorem map_derivedIdeal_toSubmodule (f : Aut R L) :
    (derivedIdeal R L).toSubmodule.map f.toLinearEquiv.toLinearMap =
      (derivedIdeal R L).toSubmodule :=
  LeftLeibnizAlgebra.map_derivedIdeal_toSubmodule f

/-- Membership in `derivedIdeal R L` is invariant under `f : Aut R L`. -/
theorem apply_mem_derivedIdeal_iff (f : Aut R L) {x : L} :
    f x ∈ derivedIdeal R L ↔ x ∈ derivedIdeal R L :=
  LeftLeibnizAlgebra.map_mem_derivedIdeal_iff f

/-- `leftCenter R L` is a characteristic two-sided ideal of `L`. -/
theorem map_leftCenter (f : Aut R L) :
    (leftCenter R L).map f.toLeibnizHom = leftCenter R L :=
  LeftLeibnizAlgebra.map_leftCenter f

/-- `(leftCenter R L).toSubmodule` is invariant under `f : Aut R L`. -/
theorem map_leftCenter_toSubmodule (f : Aut R L) :
    (leftCenter R L).toSubmodule.map f.toLinearEquiv.toLinearMap = (leftCenter R L).toSubmodule :=
  LeftLeibnizAlgebra.map_leftCenter_toSubmodule f

/-- Membership in `leftCenter R L` is invariant under `f : Aut R L`. -/
theorem apply_mem_leftCenter_iff (f : Aut R L) {x : L} :
    f x ∈ leftCenter R L ↔ x ∈ leftCenter R L :=
  LeftLeibnizAlgebra.map_mem_leftCenter_iff f

/-- `rightCenter R L` is a characteristic subalgebra of `L`. -/
theorem map_rightCenter (f : Aut R L) :
    (rightCenter R L).map f.toLeibnizHom = rightCenter R L :=
  LeftLeibnizAlgebra.map_rightCenter f

/-- `(rightCenter R L).toSubmodule` is invariant under `f : Aut R L`. -/
theorem map_rightCenter_toSubmodule (f : Aut R L) :
    (rightCenter R L).toSubmodule.map f.toLinearEquiv.toLinearMap =
      (rightCenter R L).toSubmodule :=
  LeftLeibnizAlgebra.map_rightCenter_toSubmodule f

/-- Membership in `rightCenter R L` is invariant under `f : Aut R L`. -/
theorem apply_mem_rightCenter_iff (f : Aut R L) {x : L} :
    f x ∈ rightCenter R L ↔ x ∈ rightCenter R L :=
  LeftLeibnizAlgebra.map_mem_rightCenter_iff f

/-- `center R L` is a characteristic two-sided ideal of `L`. -/
theorem map_center (f : Aut R L) :
    (center R L).map f.toLeibnizHom = center R L :=
  LeftLeibnizAlgebra.map_center f

/-- `(center R L).toSubmodule` is invariant under `f : Aut R L`. -/
theorem map_center_toSubmodule (f : Aut R L) :
    (center R L).toSubmodule.map f.toLinearEquiv.toLinearMap = (center R L).toSubmodule :=
  LeftLeibnizAlgebra.map_center_toSubmodule f

/-- Membership in `center R L` is invariant under `f : Aut R L`. -/
theorem apply_mem_center_iff (f : Aut R L) {x : L} :
    f x ∈ center R L ↔ x ∈ center R L :=
  LeftLeibnizAlgebra.map_mem_center_iff f

/-- Every ordinal (and natural-number) term `lowerCentralSeries R L ν` is characteristic in `L`. -/
theorem map_lowerCentralSeries (f : Aut R L) (ν : Ordinal.{v}) :
    (lowerCentralSeries R L ν).map f.toLinearEquiv.toLinearMap = lowerCentralSeries R L ν :=
  LeftLeibnizAlgebra.map_lowerCentralSeries f ν

/-- Membership in `lowerCentralSeries R L ν` is invariant under `f : Aut R L`. -/
theorem apply_mem_lowerCentralSeries_iff (f : Aut R L) (ν : Ordinal.{v}) {x : L} :
    f x ∈ lowerCentralSeries R L ν ↔ x ∈ lowerCentralSeries R L ν :=
  LeftLeibnizAlgebra.map_mem_lowerCentralSeries_iff f ν

/-- Every ordinal (and natural-number) term `upperCentralSeries R L ν` is characteristic in `L`. -/
theorem map_upperCentralSeries (f : Aut R L) (ν : Ordinal.{v}) :
    (upperCentralSeries R L ν).map f.toLeibnizHom = upperCentralSeries R L ν :=
  LeftLeibnizAlgebra.map_upperCentralSeries f ν

/-- `(upperCentralSeries R L ν).toSubmodule` is invariant under `f : Aut R L`. -/
theorem map_upperCentralSeries_toSubmodule (f : Aut R L) (ν : Ordinal.{v}) :
    (upperCentralSeries R L ν).toSubmodule.map f.toLinearEquiv.toLinearMap =
      (upperCentralSeries R L ν).toSubmodule :=
  LeftLeibnizAlgebra.map_upperCentralSeries_toSubmodule f ν

/-- Membership in `upperCentralSeries R L ν` is invariant under `f : Aut R L`. -/
theorem apply_mem_upperCentralSeries_iff (f : Aut R L) (ν : Ordinal.{v}) {x : L} :
    f x ∈ upperCentralSeries R L ν ↔ x ∈ upperCentralSeries R L ν :=
  LeftLeibnizAlgebra.map_mem_upperCentralSeries_iff f ν

end CharacteristicInvariance

section Stabilizers

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The elementwise stabilizer subgroup `C_{Aut(L)}(x) = {f ∈ Aut R L | f x = x}`. -/
def stabilizer (x : L) : Subgroup (Aut R L) := MulAction.stabilizer (Aut R L) x

/-- Definitional identity `stabilizer R L x = MulAction.stabilizer (Aut R L) x`. -/
theorem stabilizer_def (x : L) : stabilizer R L x = MulAction.stabilizer (Aut R L) x := rfl

/-- The pointwise centralizer (fixing) subgroup `C_{Aut(L)}(S) = {f ∈ Aut R L | ∀ x ∈ S, f x = x}`
of a subset `S : Set L`. -/
def fixingSubgroup (S : Set L) : Subgroup (Aut R L) := _root_.fixingSubgroup (Aut R L) S

/-- Definitional identity `fixingSubgroup R L S = _root_.fixingSubgroup (Aut R L) S`. -/
theorem fixingSubgroup_def (S : Set L) :
    fixingSubgroup R L S = _root_.fixingSubgroup (Aut R L) S := rfl

variable {R L}

@[simp, grind =] theorem mem_stabilizer_iff {x : L} {f : Aut R L} :
    f ∈ stabilizer R L x ↔ f x = x := Iff.rfl

@[simp, grind =] theorem mem_fixingSubgroup_iff {S : Set L} {f : Aut R L} :
    f ∈ fixingSubgroup R L S ↔ ∀ x ∈ S, f x = x :=
  _root_.mem_fixingSubgroup_iff (Aut R L)

/-- Fixing the `R`-linear span of a subset `S` pointwise in `Aut R L` is equivalent to fixing `S`
pointwise. -/
theorem fixingSubgroup_span (S : Set L) :
    fixingSubgroup R L (Submodule.span R S : Set L) = fixingSubgroup R L S := by
  ext f
  simp only [mem_fixingSubgroup_iff, SetLike.mem_coe]
  refine ⟨fun h x hx ↦ h x (Submodule.subset_span hx), fun h x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact map_zero f
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, hy]

@[simp] theorem fixingSubgroup_singleton (v : L) :
    fixingSubgroup R L ({v} : Set L) = stabilizer R L v := by
  ext f; simp

/-- The pointwise centralizer in `Aut R L` of the cyclic `R`-submodule `R · v` equals the
elementwise stabilizer of `v`. -/
theorem fixingSubgroup_span_singleton (v : L) :
    fixingSubgroup R L (Submodule.span R ({v} : Set L) : Set L) = stabilizer R L v := by
  rw [fixingSubgroup_span, fixingSubgroup_singleton]

end Stabilizers

section MatrixRepresentations

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The canonical forgetful group homomorphism `Aut R L →* (L ≃ₗ[R] L)`. -/
def toLinearEquivMonoidHom : Aut R L →* (L ≃ₗ[R] L) where
  toFun f := f.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional evaluation formula for `toLinearEquivMonoidHom R L`. -/
theorem toLinearEquivMonoidHom_def (f : Aut R L) :
    toLinearEquivMonoidHom R L f = (f : L ≃ₗ[R] L) := rfl

@[simp, grind =] theorem toLinearEquivMonoidHom_apply (f : Aut R L) :
    toLinearEquivMonoidHom R L f = (f : L ≃ₗ[R] L) := rfl

/-- The forgetful homomorphism `toLinearEquivMonoidHom R L` is injective. -/
theorem toLinearEquivMonoidHom_injective : Function.Injective (toLinearEquivMonoidHom R L) :=
  fun _ _ h ↦ LeibnizEquiv.ext fun x ↦ LinearEquiv.congr_fun h x

variable {R L}
variable {n : Type w} [Fintype n] [DecidableEq n]

/-- Canonical matrix representation `Aut R L →* Matrix n n R` sending `f` to its matrix in a
finite `R`-basis `b`. -/
noncomputable def toMatrixMonoidHom (b : Module.Basis n R L) : Aut R L →* Matrix n n R where
  toFun f := LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap
  map_one' := LinearMap.toMatrix_id b
  map_mul' f g := by
    have hcomp : (f * g).toLinearEquiv.toLinearMap =
        f.toLinearEquiv.toLinearMap.comp g.toLinearEquiv.toLinearMap := rfl
    rw [hcomp, LinearMap.toMatrix_comp b b b]

/-- Definitional expression for `toMatrixMonoidHom b f` via `LinearMap.toMatrix b b`. -/
theorem toMatrixMonoidHom_def (b : Module.Basis n R L) (f : Aut R L) :
    toMatrixMonoidHom b f = LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap := rfl

@[simp, grind =] theorem toMatrixMonoidHom_apply (b : Module.Basis n R L) (f : Aut R L)
    (i j : n) : toMatrixMonoidHom b f i j = b.repr (f (b j)) i :=
  LinearMap.toMatrix_apply b b f.toLinearEquiv.toLinearMap i j

@[simp] theorem toLin_toMatrixMonoidHom (b : Module.Basis n R L) (f : Aut R L) :
    Matrix.toLin b b (toMatrixMonoidHom b f) = f.toLinearEquiv.toLinearMap :=
  Matrix.toLin_toMatrix b b f.toLinearEquiv.toLinearMap

/-- Applying `Matrix.toLin b b (toMatrixMonoidHom b f)` to `x` recovers `f x`. -/
theorem toLin_toMatrixMonoidHom_apply (b : Module.Basis n R L) (f : Aut R L) (x : L) :
    Matrix.toLin b b (toMatrixMonoidHom b f) x = f x := by
  rw [toLin_toMatrixMonoidHom]; rfl

/-- The matrix representation `toMatrixMonoidHom b : Aut R L →* Matrix n n R` is injective. -/
theorem toMatrixMonoidHom_injective (b : Module.Basis n R L) :
    Function.Injective (toMatrixMonoidHom b) := fun f g h ↦ by
  apply toLinearEquivMonoidHom_injective R L
  apply LinearEquiv.toLinearMap_injective
  exact (LinearMap.toMatrix b b).injective h

/-- Canonical general-linear matrix representation `Aut R L →* Matrix.GeneralLinearGroup n R`
associated to a finite `R`-basis `b` of `L`. -/
noncomputable def toGLMonoidHom (b : Module.Basis n R L) :
    Aut R L →* Matrix.GeneralLinearGroup n R where
  toFun f :=
    { val := toMatrixMonoidHom b f
      inv := toMatrixMonoidHom b f⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := Units.ext (map_one (toMatrixMonoidHom b))
  map_mul' f g := Units.ext (map_mul (toMatrixMonoidHom b) f g)

@[simp] theorem coe_toGLMonoidHom (b : Module.Basis n R L) (f : Aut R L) :
    ((toGLMonoidHom b f : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      toMatrixMonoidHom b f := rfl

@[simp] theorem coe_toGLMonoidHom_inv (b : Module.Basis n R L) (f : Aut R L) :
    (((toGLMonoidHom b f)⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      toMatrixMonoidHom b f⁻¹ := rfl

/-- The general-linear matrix representation `toGLMonoidHom b` is injective. -/
theorem toGLMonoidHom_injective (b : Module.Basis n R L) :
    Function.Injective (toGLMonoidHom b) := fun _ _ h ↦
  toMatrixMonoidHom_injective b (congrArg Units.val h)

/-- Image characterization for `toGLMonoidHom b`: an invertible matrix `M ∈ GL n R` lies in
`(toGLMonoidHom b).range` if and only if its linear endomorphism `Matrix.toLin b b M` preserves
brackets on the basis `b`. -/
theorem mem_range_toGLMonoidHom_iff (b : Module.Basis n R L)
    {M : Matrix.GeneralLinearGroup n R} :
    M ∈ (toGLMonoidHom b).range ↔
      ∀ i j : n,
        Matrix.toLin b b (M : Matrix n n R) ⁅b i, b j⁆ =
          ⁅Matrix.toLin b b (M : Matrix n n R) (b i),
            Matrix.toLin b b (M : Matrix n n R) (b j)⁆ := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨f, rfl⟩ i j
    rw [coe_toGLMonoidHom, toLin_toMatrixMonoidHom]
    exact f.map_lie (b i) (b j)
  · intro h
    let e : L ≃ₗ[R] L := Matrix.toLinOfInv b b M.val_inv M.inv_val
    refine ⟨LeibnizEquiv.mkOfBasis b e h, Units.ext ?_⟩
    rw [coe_toGLMonoidHom, toMatrixMonoidHom_def]
    exact LinearMap.toMatrix_toLin b b (M : Matrix n n R)

/-- Image characterization for `toMatrixMonoidHom b` in `Matrix n n R`: a square matrix `M` lies
in `Set.range (toMatrixMonoidHom b)` if and only if `IsUnit M.det` and `Matrix.toLin b b M`
preserves brackets on the basis `b`. -/
theorem mem_range_toMatrixMonoidHom_iff (b : Module.Basis n R L) {M : Matrix n n R} :
    M ∈ Set.range (toMatrixMonoidHom b) ↔
      IsUnit M.det ∧
        ∀ i j : n,
          Matrix.toLin b b M ⁅b i, b j⁆ =
            ⁅Matrix.toLin b b M (b i), Matrix.toLin b b M (b j)⁆ := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp (toGLMonoidHom b f).isUnit, fun i j ↦ ?_⟩
    rw [toLin_toMatrixMonoidHom]
    exact f.map_lie (b i) (b j)
  · rintro ⟨hdet, hbr⟩
    obtain ⟨u, hu⟩ : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
    have hbru : ∀ i j : n,
        Matrix.toLin b b (u : Matrix n n R) ⁅b i, b j⁆ =
          ⁅Matrix.toLin b b (u : Matrix n n R) (b i),
            Matrix.toLin b b (u : Matrix n n R) (b j)⁆ := by
      rw [hu]; exact hbr
    obtain ⟨f, hf⟩ := (mem_range_toGLMonoidHom_iff b (M := u)).mpr hbru
    exact ⟨f, by rw [← coe_toGLMonoidHom, hf, hu]⟩

/-- Submonoid range characterization for `toMatrixMonoidHom b`. -/
theorem mem_mrange_toMatrixMonoidHom_iff (b : Module.Basis n R L) {M : Matrix n n R} :
    M ∈ MonoidHom.mrange (toMatrixMonoidHom b) ↔
      IsUnit M.det ∧
        ∀ i j : n,
          Matrix.toLin b b M ⁅b i, b j⁆ =
            ⁅Matrix.toLin b b M (b i), Matrix.toLin b b M (b j)⁆ :=
  MonoidHom.mem_mrange.trans (mem_range_toMatrixMonoidHom_iff b)

/-- Canonical group isomorphism `Aut R L ≃* (toGLMonoidHom b).range` onto the matrix group of `L`
in basis `b`. -/
noncomputable def mulEquivRangeGL (b : Module.Basis n R L) :
    Aut R L ≃* (toGLMonoidHom b).range where
  toFun := (toGLMonoidHom b).rangeRestrict
  invFun M :=
    LeibnizEquiv.mkOfBasis b (Matrix.toLinOfInv b b M.val.val_inv M.val.inv_val)
      ((mem_range_toGLMonoidHom_iff b).mp M.property)
  left_inv f := by
    ext x
    change Matrix.toLin b b (toMatrixMonoidHom b f) x = f x
    exact toLin_toMatrixMonoidHom_apply b f x
  right_inv M := Subtype.ext <| Units.ext <| LinearMap.toMatrix_toLin b b (M.val : Matrix n n R)
  map_mul' f g := map_mul (toGLMonoidHom b).rangeRestrict f g

@[simp] theorem mulEquivRangeGL_apply (b : Module.Basis n R L) (f : Aut R L) :
    (mulEquivRangeGL b f : Matrix.GeneralLinearGroup n R) = toGLMonoidHom b f := rfl

@[simp] theorem mulEquivRangeGL_symm_apply (b : Module.Basis n R L)
    (M : (toGLMonoidHom b).range) (x : L) :
    (mulEquivRangeGL b).symm M x = Matrix.toLin b b (M.val : Matrix n n R) x := rfl

@[simp] theorem toGLMonoidHom_mulEquivRangeGL_symm (b : Module.Basis n R L)
    (M : (toGLMonoidHom b).range) :
    toGLMonoidHom b ((mulEquivRangeGL b).symm M) = M.val :=
  congrArg Subtype.val ((mulEquivRangeGL b).apply_symm_apply M)

end MatrixRepresentations

end Aut

end LeftLeibnizAlgebra

/-! ### Explicit automorphism group of the cyclic non-Lie left Leibniz algebra -/

namespace CyclicLeibniz

section AutomorphismGroup

variable (R : Type u) [CommRing R]

/-- Canonical `R`-basis `(mk 1 0, mk 0 1)` of `CyclicLeibniz R` indexed by `Fin 2`. -/
noncomputable def basis : Module.Basis (Fin 2) R (CyclicLeibniz R) :=
  Module.Basis.finTwoProd R

@[simp] theorem basis_zero : basis R 0 = mk 1 0 := Module.Basis.finTwoProd_zero R

@[simp] theorem basis_one : basis R 1 = mk 0 1 := Module.Basis.finTwoProd_one R

variable {R}

@[simp] theorem repr_basis_zero (x : CyclicLeibniz R) : (basis R).repr x 0 = x.1 := rfl

@[simp] theorem repr_basis_one (x : CyclicLeibniz R) : (basis R).repr x 1 = x.2 := rfl

private lemma add_fst (x y : CyclicLeibniz R) : (x + y).1 = x.1 + y.1 := rfl

private lemma add_snd (x y : CyclicLeibniz R) : (x + y).2 = x.2 + y.2 := rfl

private lemma smul_fst (r : R) (x : CyclicLeibniz R) : (r • x).1 = r * x.1 := rfl

private lemma smul_snd (r : R) (x : CyclicLeibniz R) : (r • x).2 = r * x.2 := rfl

/-- Explicit action of `Matrix.toLin (basis R) (basis R) M` on `x : CyclicLeibniz R`. -/
theorem toLin_basis_apply (M : Matrix (Fin 2) (Fin 2) R) (x : CyclicLeibniz R) :
    Matrix.toLin (basis R) (basis R) M x =
      mk (M 0 0 * x.1 + M 0 1 * x.2) (M 1 0 * x.1 + M 1 1 * x.2) := by
  rw [Matrix.toLin_apply, Fin.sum_univ_two, basis_zero, basis_one]
  exact Prod.ext
    (by simp [add_fst, smul_fst, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [add_snd, smul_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- Explicit automorphism `(a, b) ↦ (u * a, c * a + u ^ 2 * b)` of `CyclicLeibniz R` associated
to `u : Rˣ` and `c : R`. -/
def autOfUnits (u : Rˣ) (c : R) : LeftLeibnizAlgebra.Aut R (CyclicLeibniz R) where
  toLinearEquiv :=
    { toFun := fun x ↦ mk ((u : R) * x.1) (c * x.1 + (u : R) ^ 2 * x.2)
      invFun := fun y ↦
        mk ((↑u⁻¹ : R) * y.1) (-(c * (↑u⁻¹ : R) ^ 3) * y.1 + (↑u⁻¹ : R) ^ 2 * y.2)
      map_add' := fun x y ↦ Prod.ext (mul_add _ _ _) <| by
        change c * (x.1 + y.1) + (u : R) ^ 2 * (x.2 + y.2) =
          (c * x.1 + (u : R) ^ 2 * x.2) + (c * y.1 + (u : R) ^ 2 * y.2)
        ring
      map_smul' := fun r x ↦ Prod.ext (mul_left_comm _ _ _) <| by
        change c * (r * x.1) + (u : R) ^ 2 * (r * x.2) =
          r * (c * x.1 + (u : R) ^ 2 * x.2)
        ring
      left_inv := fun x ↦ by
        have hu : (↑u⁻¹ : R) * (u : R) = 1 := u.inv_val
        refine Prod.ext
          (by change (↑u⁻¹ : R) * ((u : R) * x.1) = x.1; rw [← mul_assoc, hu, one_mul]) ?_
        change -(c * (↑u⁻¹ : R) ^ 3) * ((u : R) * x.1) +
            (↑u⁻¹ : R) ^ 2 * (c * x.1 + (u : R) ^ 2 * x.2) = x.2
        have h1 : -(c * (↑u⁻¹ : R) ^ 3) * ((u : R) * x.1) +
            (↑u⁻¹ : R) ^ 2 * (c * x.1 + (u : R) ^ 2 * x.2) =
          -c * (↑u⁻¹ : R) ^ 2 * ((↑u⁻¹ : R) * (u : R)) * x.1 +
            c * (↑u⁻¹ : R) ^ 2 * x.1 + ((↑u⁻¹ : R) * (u : R)) ^ 2 * x.2 := by ring
        rw [h1, hu]; ring
      right_inv := fun y ↦ by
        have hu : (u : R) * (↑u⁻¹ : R) = 1 := u.val_inv
        refine Prod.ext
          (by change (u : R) * ((↑u⁻¹ : R) * y.1) = y.1; rw [← mul_assoc, hu, one_mul]) ?_
        change c * ((↑u⁻¹ : R) * y.1) +
            (u : R) ^ 2 * (-(c * (↑u⁻¹ : R) ^ 3) * y.1 + (↑u⁻¹ : R) ^ 2 * y.2) = y.2
        have h1 : c * ((↑u⁻¹ : R) * y.1) +
            (u : R) ^ 2 * (-(c * (↑u⁻¹ : R) ^ 3) * y.1 + (↑u⁻¹ : R) ^ 2 * y.2) =
          c * (↑u⁻¹ : R) * y.1 -
            c * ((u : R) * (↑u⁻¹ : R)) ^ 2 * (↑u⁻¹ : R) * y.1 +
            ((u : R) * (↑u⁻¹ : R)) ^ 2 * y.2 := by ring
        rw [h1, hu]; ring }
  map_lie' x y := Prod.ext (mul_zero (u : R)) <| by
    change c * 0 + (u : R) ^ 2 * (x.1 * y.1) = ((u : R) * x.1) * ((u : R) * y.1)
    ring

@[simp, grind =] theorem autOfUnits_apply (u : Rˣ) (c : R) (a b : R) :
    autOfUnits u c (mk a b) = mk ((u : R) * a) (c * a + (u : R) ^ 2 * b) := rfl

/-- The matrix of `autOfUnits u c` in `basis R` equals
`Matrix.of ![![(u : R), 0], ![c, (u : R) ^ 2]]`. -/
theorem toMatrixMonoidHom_autOfUnits (u : Rˣ) (c : R) :
    LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis R) (autOfUnits u c) =
      Matrix.of ![![(u : R), 0], ![c, (u : R) ^ 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Full characterization of `(Aut.toGLMonoidHom (CyclicLeibniz.basis R)).range`: an invertible
`2 × 2` matrix over `R` represents an automorphism of `CyclicLeibniz R` if and only if it has the
form `Matrix.of ![![(u : R), 0], ![c, (u : R) ^ 2]]` with `u : Rˣ` and `c : R`. -/
theorem mem_range_toGLMonoidHom_basis_iff {M : Matrix.GeneralLinearGroup (Fin 2) R} :
    M ∈ (LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis R)).range ↔
      ∃ (u : Rˣ) (c : R),
        (M : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![(u : R), 0], ![c, (u : R) ^ 2]] := by
  constructor
  · intro hM
    have h00 := ((LeftLeibnizAlgebra.Aut.mem_range_toGLMonoidHom_iff (basis R)).mp hM) 0 0
    rw [basis_zero, mk_lie_mk, mul_one, toLin_basis_apply, toLin_basis_apply, fst_mk, snd_mk,
      mk_lie_mk] at h00
    have hb0 : M 0 1 = 0 := by simpa using congrArg Prod.fst h00
    have hd : M 1 1 = M 0 0 ^ 2 := by simpa [sq] using congrArg Prod.snd h00
    have hdet_unit : IsUnit (M : Matrix (Fin 2) (Fin 2) R).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
    rw [Matrix.det_fin_two] at hdet_unit
    change IsUnit (M 0 0 * M 1 1 - M 0 1 * M 1 0) at hdet_unit
    rw [hb0, hd, zero_mul, sub_zero] at hdet_unit
    obtain ⟨w, hw⟩ := hdet_unit.exists_right_inv
    obtain ⟨u, hu⟩ : IsUnit (M 0 0) :=
      IsUnit.of_mul_eq_one (M 0 0 ^ 2 * w) (by rwa [← mul_assoc])
    refine ⟨u, M 1 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · exact hu.symm
    · exact hb0
    · rfl
    · change M 1 1 = (u : R) ^ 2; rw [hd, ← hu]
  · rintro ⟨u, c, hM⟩
    refine ⟨autOfUnits u c, Units.ext ?_⟩
    rw [LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, toMatrixMonoidHom_autOfUnits, hM]

/-- Full characterization of `Set.range (Aut.toMatrixMonoidHom (CyclicLeibniz.basis R))` in
`Matrix (Fin 2) (Fin 2) R`. -/
theorem mem_range_toMatrixMonoidHom_basis_iff {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ Set.range (LeftLeibnizAlgebra.Aut.toMatrixMonoidHom (basis R)) ↔
      ∃ (u : Rˣ) (c : R), M = Matrix.of ![![(u : R), 0], ![c, (u : R) ^ 2]] := by
  constructor
  · rintro ⟨f, rfl⟩
    exact (mem_range_toGLMonoidHom_basis_iff
      (M := LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis R) f)).mp ⟨f, rfl⟩
  · rintro ⟨u, c, rfl⟩
    exact ⟨autOfUnits u c, toMatrixMonoidHom_autOfUnits u c⟩

/-- Over `ℚ`, the automorphism group `Aut ℚ (CyclicLeibniz ℚ)` is non-abelian. -/
theorem exists_aut_mul_ne_mul_rat :
    ∃ f g : LeftLeibnizAlgebra.Aut ℚ (CyclicLeibniz ℚ), f * g ≠ g * f := by
  let f : LeftLeibnizAlgebra.Aut ℚ (CyclicLeibniz ℚ) :=
    autOfUnits (Units.mk0 (2 : ℚ) (by norm_num)) 0
  let g : LeftLeibnizAlgebra.Aut ℚ (CyclicLeibniz ℚ) := autOfUnits 1 1
  refine ⟨f, g, fun h ↦ ?_⟩
  have hval := congrArg Prod.snd (DFunLike.congr_fun h (mk 1 0))
  simp only [f, g, mul_apply_eq_comp, autOfUnits_apply, snd_mk] at hval
  norm_num at hval

end AutomorphismGroup

end CyclicLeibniz
