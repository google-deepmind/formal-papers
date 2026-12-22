module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Basic

import TauCeti.Data.ZMod.Two

/-!
# Projective Equivalence Invariants, Matrix Conjugacy, and Projective Schur's Lemma

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule` and
`TauCeti.RepresentationTheory.ProjectiveRepresentation`, this module establishes the factor-set,
Schur-multiplier, and `PGL(ι, k)` matrix-conjugacy invariants of projective equivalence, transports
irreducibility across projective equivalences, central linearizations, and `twistedMonoidAlgebra`
modules, and proves projective Schur's lemma over arbitrary rings, commutative rings, and
algebraically closed fields.

1. **Factor-set and Schur-multiplier invariants
   ( (iii))**:
   `TauCeti.IsProjectiveRep.factorSet_eq_of_equiv_smul` shows that a projective equivalence `(e, c)`
   shifts factor sets by the multiplicative coboundary of `c`, and
   `TauCeti.IsProjectiveRep.cohomologyClass_eq_of_areProjectivelyEquiv` deduces equality of
   cohomology classes in `TauCeti.schurMultiplier k G`.
2. **`PGL(ι, k)` matrix conjugacy ( (iv))**:
   `TauCeti.IsProjectiveRep.areProjectivelyEquiv_iff_exists_pgl_conj` characterizes
   `AreProjectivelyEquiv ρ₁ ρ₂` on finite free modules with `ι`-indexed bases `b₁` and `b₂` by
   conjugacy `P * hρ₁.toPGL b₁ g * P⁻¹ = hρ₂.toPGL b₂ g` in `PGL(ι, k)`, including empty `ι`.
3. **Irreducibility transport, linearization, and twisted modules
   ( (i))**: transport of `IsIrreducibleProjectiveRep`
   along `ProjectiveLinearEquiv`, `IsLinearlyProjectiveEquiv`, and `AreProjectivelyEquiv`,
   order-simplicity equivalence with `Subrepresentation (hρ.linearizationRepresentation htriv)` and
   `Representation.IsIrreducible`, and simplicity equivalence with `twistedMonoidAlgebra k G α`
   modules (`IsSimpleOrder` over `CommSemiring` and `IsSimpleModule` over `CommRing`).
4. **Projective Schur's lemma ( (ii)–(iii))**: injectivity,
   surjectivity, bijectivity, and `ProjectiveLinearEquiv` promotion
   (`projectiveLinearEquivOfNeZero`) of nonzero intertwiners over `Ring k`, `DivisionRing`
   structures on `projectiveIntertwiningEndSubring ρ` and `projectiveIntertwiningEndSubalgebra ρ`,
   and over algebraically closed fields on finite-dimensional modules, unique scalar rigidity
   (`existsUnique_eq_smul_id`), the canonical `k`-algebra isomorphism `endSubalgebraAlgEquiv`, and
   uniqueness up to a unit scalar (`existsUnique_unit_smul_projectiveLinearEquiv`).
5. **`[Nontrivial]` separation witnesses**: concrete `ℚ` and `ℚ × ℚ` representations of
   `Multiplicative (ZMod 2)` separating `IsIrreducibleProjectiveRep` from reducibility and
   `AreProjectivelyEquiv` from both `IsLinearlyProjectiveEquiv` and projective inequivalence.

## Main declarations

* `TauCeti.IsProjectiveRep.factorSet_eq_of_equiv_smul`,
  `TauCeti.IsProjectiveRep.cohomologyClass_eq_of_areProjectivelyEquiv`.
* `TauCeti.IsProjectiveRep.areProjectivelyEquiv_iff_exists_pgl_conj`.
* `TauCeti.ProjectiveLinearEquiv.isIrreducibleProjectiveRep`,
  `TauCeti.ProjectiveLinearEquiv.isIrreducibleProjectiveRep_iff`,
  `TauCeti.IsLinearlyProjectiveEquiv.isIrreducibleProjectiveRep_iff`,
  `TauCeti.AreProjectivelyEquiv.isIrreducibleProjectiveRep_iff`,
  `TauCeti.IsProjectiveRep.isIrreducibleProjectiveRep_iff_isSimpleOrder_linearization`,
  `TauCeti.IsProjectiveRep.isIrreducibleProjectiveRep_iff_linearizationRepresentation`,
  `TauCeti.IsProjectiveRep.isIrreducibleProjectiveRep_iff_isSimpleOrder_twistedSubmodule`,
  `TauCeti.IsProjectiveRep.isIrreducibleProjectiveRep_iff_isSimpleModule`.
* `TauCeti.IsIrreducibleProjectiveRep.injective_of_ne_zero`,
  `TauCeti.IsIrreducibleProjectiveRep.surjective_of_ne_zero`,
  `TauCeti.IsIrreducibleProjectiveRep.bijective_of_ne_zero`,
  `TauCeti.IsIrreducibleProjectiveRep.projectiveLinearEquivOfNeZero`,
  `TauCeti.IsIrreducibleProjectiveRep.isProjectiveIntertwining_symm_projectiveLinearEquivOfNeZero`,
  `TauCeti.IsIrreducibleProjectiveRep.isUnit_endSubring_of_ne_zero`,
  `TauCeti.IsIrreducibleProjectiveRep.divisionRingEndSubring`,
  `TauCeti.IsIrreducibleProjectiveRep.isUnit_endSubalgebra_of_ne_zero`,
  `TauCeti.IsIrreducibleProjectiveRep.divisionRingEndSubalgebra`.
* `TauCeti.IsIrreducibleProjectiveRep.algebraMap_endSubalgebra_bijective`,
  `TauCeti.IsIrreducibleProjectiveRep.exists_eq_smul_id`,
  `TauCeti.IsIrreducibleProjectiveRep.existsUnique_eq_smul_id`,
  `TauCeti.IsIrreducibleProjectiveRep.endSubalgebraAlgEquiv`,
  `TauCeti.IsIrreducibleProjectiveRep.existsUnique_unit_smul_projectiveLinearEquiv`,
  `TauCeti.IsIrreducibleProjectiveRep.exists_unit_smul_projectiveLinearEquiv`.
* `TauCeti.exists_nontrivial_isIrreducibleProjectiveRep_and_not`,
  `TauCeti.exists_nontrivial_areProjectivelyEquiv_and_not`.

## References

* B. V. Rajarama Bhat, Purbayan Chakraborty, Uwe Franz, *Error Basis and Quantum Channel*,
  arXiv:2305.14274 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open scoped MatrixGroups

/-! ### 1. Factor-Set and Schur-Multiplier Invariants of Projective Equivalence -/

section FactorSetOfProjectiveEquiv

variable {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] [FaithfulSMul kˣ V₂]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {α₁ α₂ : G → G → kˣ}

/-- **Coboundary transformation of factor sets under projective equivalence**: if `e : V₁ ≃ₗ[k] V₂`
and normalized scalars `c : G → kˣ` (`c 1 = 1`) satisfy `e (ρ₁ g x) = c g • ρ₂ g (e x)` for all `g`
and `x`, and `kˣ` acts faithfully on `V₂`, then `α₁` differs from `α₂` by the multiplicative
coboundary `g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹`. -/
theorem IsProjectiveRep.factorSet_eq_of_equiv_smul (hρ₁ : IsProjectiveRep ρ₁ α₁)
    (hρ₂ : IsProjectiveRep ρ₂ α₂) (e : V₁ ≃ₗ[k] V₂) (c : G → kˣ) (hc1 : c 1 = 1)
    (he : ∀ (g : G) (x : V₁), e (ρ₁ g x) = (c g : k) • ρ₂ g (e x)) :
    α₁ = fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * α₂ g₁ g₂ :=
  let e' : ProjectiveLinearEquiv ρ₁ (fun g ↦ (ρ₂ g).trans (LinearEquiv.smulOfUnit (c g))) :=
    { toLinearEquiv := e
      map_apply' g x := by simpa [LinearEquiv.smulOfUnit_apply] using he g x }
  e'.factorSet_eq hρ₁ (hρ₂.rescale c hc1)

end FactorSetOfProjectiveEquiv

section CohomologyOfProjectiveEquiv

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type} [CommSemiring k] [Group G]
  {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [FaithfulSMul kˣ V₂] {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
  {α₁ α₂ : G → G → kˣ}

/-- **Schur-multiplier invariance under projective equivalence**: projectively equivalent
representations of a group `G` share the same second-cohomology class in `schurMultiplier k G`
whenever `kˣ` acts faithfully on the target module. -/
theorem IsProjectiveRep.cohomologyClass_eq_of_areProjectivelyEquiv
    (hρ₁ : IsProjectiveRep ρ₁ α₁) (hρ₂ : IsProjectiveRep ρ₂ α₂)
    (h : AreProjectivelyEquiv ρ₁ ρ₂) :
    hρ₁.cohomologyClass = hρ₂.cohomologyClass := by
  rcases areProjectivelyEquiv_iff.mp h with ⟨e, c, hc1, he⟩
  exact (hρ₁.cohomologyClass_congr (hρ₂.rescale c hc1)
    (hρ₁.factorSet_eq_of_equiv_smul hρ₂ e c hc1 he)).trans (hρ₂.cohomologyClass_rescale c hc1)

end CohomologyOfProjectiveEquiv

/-! ### 2. `PGL(ι, k)` Matrix Conjugacy Characterization -/

section PGLConjugacy

variable {k G V₁ V₂ ι : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [Fintype ι] [DecidableEq ι]

private theorem toGL_conj_repr (b₁ : Module.Basis ι k V₁) (b₂ : Module.Basis ι k V₂)
    (f : V₂ ≃ₗ[k] V₂) :
    b₁.toGL ((b₁.repr.trans b₂.repr.symm).trans
      (f.trans (b₁.repr.trans b₂.repr.symm).symm)) = b₂.toGL f := by
  apply Units.ext
  ext i j
  simp [Module.Basis.coe_toGL, LinearMap.toMatrix_apply]

/-- **`PGL(ι, k)` conjugacy characterization of projective equivalence**: for projective
representations `ρ₁` and `ρ₂` on finite free modules equipped with `ι`-indexed bases `b₁` and `b₂`,
projective equivalence `AreProjectivelyEquiv ρ₁ ρ₂` holds if and only if their matrix
projectivizations `hρ₁.toPGL b₁` and `hρ₂.toPGL b₂` are conjugate by some `P : PGL(ι, k)` via
`P * hρ₁.toPGL b₁ g * P⁻¹ = hρ₂.toPGL b₂ g` for all `g : G` (including when `ι` is empty). -/
theorem IsProjectiveRep.areProjectivelyEquiv_iff_exists_pgl_conj
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {α₁ α₂ : G → G → kˣ}
    (hρ₁ : IsProjectiveRep ρ₁ α₁) (hρ₂ : IsProjectiveRep ρ₂ α₂)
    (b₁ : Module.Basis ι k V₁) (b₂ : Module.Basis ι k V₂) :
    AreProjectivelyEquiv ρ₁ ρ₂ ↔
      ∃ P : PGL(ι, k), ∀ g : G, P * hρ₁.toPGL b₁ g * P⁻¹ = hρ₂.toPGL b₂ g := by
  let e₀ : V₁ ≃ₗ[k] V₂ := b₁.repr.trans b₂.repr.symm
  constructor
  · intro h
    rcases areProjectivelyEquiv_iff.mp h with ⟨e, c, _, he⟩
    let ψ : V₁ ≃ₗ[k] V₁ := e.trans e₀.symm
    refine ⟨Matrix.ProjGenLinGroup.mk (b₁.toGL ψ), fun g ↦ ?_⟩
    have hρeq : ψ * ρ₁ g * ψ.symm =
        LinearEquiv.smulOfUnit (c g) * (e₀.trans ((ρ₂ g).trans e₀.symm)) := by
      ext x
      have hx := he g (ψ.symm x)
      have hψx : e (ψ.symm x) = e₀ x := by simp [ψ]
      rw [hψx] at hx
      have hx' := congrArg e₀.symm hx
      simpa [ψ, mul_apply_eq_comp, LinearEquiv.smulOfUnit_apply] using hx'
    have hgl := congrArg b₁.toGL hρeq
    rw [map_mul, map_mul, map_mul, Module.Basis.toGL_smulOfUnit,
      toGL_conj_repr b₁ b₂ (ρ₂ g)] at hgl
    have hinv : b₁.toGL ψ.symm = (b₁.toGL ψ)⁻¹ := by rw [← map_inv]; rfl
    rw [IsProjectiveRep.toPGL_apply, IsProjectiveRep.toPGL_apply, ← map_inv, ← map_mul, ← map_mul,
      ← hinv, hgl, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]
  · rintro ⟨P, hP⟩
    classical
    obtain ⟨U, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective P
    let ψ : V₁ ≃ₗ[k] V₁ := b₁.toGL.symm U
    have hU : b₁.toGL ψ = U := b₁.toGL.apply_symm_apply U
    let e : V₁ ≃ₗ[k] V₂ := ψ.trans e₀
    have hmk (g : G) : ∃ d : kˣ,
        (U * b₁.toGL (ρ₁ g) * U⁻¹) * Matrix.GeneralLinearGroup.scalar ι d = b₂.toGL (ρ₂ g) := by
      have hg := hP g
      rw [IsProjectiveRep.toPGL_apply, IsProjectiveRep.toPGL_apply, ← map_inv, ← map_mul,
        ← map_mul, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hg
      exact hg
    let c : G → kˣ := fun g ↦ if g = 1 then 1 else (Classical.choose (hmk g))⁻¹
    refine areProjectivelyEquiv_iff.mpr ⟨e, c, by simp [c], fun g x ↦ ?_⟩
    by_cases hg1 : g = 1
    · subst hg1
      simp [c, hρ₁.map_one, hρ₂.map_one, LinearEquiv.one_eq_refl]
    · have hd := Classical.choose_spec (hmk g)
      have hc : U * b₁.toGL (ρ₁ g) * U⁻¹ =
          Matrix.GeneralLinearGroup.scalar ι (c g) * b₂.toGL (ρ₂ g) := by
        simp only [c, hg1, ↓reduceIte]
        rw [Matrix.GeneralLinearGroup.scalar_commute, map_inv, eq_mul_inv_iff_mul_eq]
        exact hd
      have hU' : U⁻¹ * (Matrix.GeneralLinearGroup.scalar ι (c g) * b₂.toGL (ρ₂ g)) * U =
          Matrix.GeneralLinearGroup.scalar ι (c g) * (U⁻¹ * b₂.toGL (ρ₂ g) * U) := by
        rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, mul_assoc,
          mul_assoc]
      have hgl : b₁.toGL (ρ₁ g) =
          Matrix.GeneralLinearGroup.scalar ι (c g) * (U⁻¹ * b₂.toGL (ρ₂ g) * U) := by
        calc b₁.toGL (ρ₁ g)
            = U⁻¹ * (U * b₁.toGL (ρ₁ g) * U⁻¹) * U := by group
          _ = U⁻¹ * (Matrix.GeneralLinearGroup.scalar ι (c g) * b₂.toGL (ρ₂ g)) * U := by rw [hc]
          _ = Matrix.GeneralLinearGroup.scalar ι (c g) * (U⁻¹ * b₂.toGL (ρ₂ g) * U) := hU'
      have hψinv : U⁻¹ = b₁.toGL ψ.symm := by rw [← hU, ← map_inv]; rfl
      rw [← Module.Basis.toGL_smulOfUnit b₁ (c g), ← toGL_conj_repr b₁ b₂ (ρ₂ g),
        hψinv, ← hU, ← map_mul, ← map_mul, ← map_mul] at hgl
      have hlin := b₁.toGL.injective hgl
      have hx := congrArg e (DFunLike.congr_fun hlin x)
      simpa [e, ψ, e₀, mul_apply_eq_comp, LinearEquiv.smulOfUnit_apply] using hx

end PGLConjugacy

/-! ### 3. Irreducibility Transport, Central Linearization, and Twisted-Module Simplicity -/

section IrreducibilityTransport

variable {k G V₁ V₂ : Type*}

section Semiring

variable [Semiring k] [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}

/-- Irreducibility transports forward along a `ProjectiveLinearEquiv`. -/
theorem ProjectiveLinearEquiv.isIrreducibleProjectiveRep
    (e : ProjectiveLinearEquiv ρ₁ ρ₂) (h₁ : IsIrreducibleProjectiveRep ρ₁) :
    IsIrreducibleProjectiveRep ρ₂ := by
  have := h₁.nontrivial
  refine isIrreducibleProjectiveRep_iff.mpr ⟨e.toLinearEquiv.symm.toEquiv.nontrivial, fun W hW ↦ ?_⟩
  have hcomap : IsProjectiveSubmodule ρ₁ (W.comap (e.toLinearEquiv : V₁ →ₗ[k] V₂)) :=
    isProjectiveSubmodule_iff.mpr fun g x hx ↦ by
      rw [Submodule.mem_comap] at hx ⊢
      change e (ρ₁ g x) ∈ W
      rw [e.map_apply]
      exact isProjectiveSubmodule_iff.mp hW g (e x) hx
  have hmap :
      (W.comap (e.toLinearEquiv : V₁ →ₗ[k] V₂)).map (e.toLinearEquiv : V₁ →ₗ[k] V₂) = W :=
    Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective W
  refine (h₁.eq_bot_or_eq_top hcomap).imp (fun hbot ↦ ?_) (fun htop ↦ ?_)
  · rw [← hmap, hbot, Submodule.map_bot]
  · rw [← hmap, htop, Submodule.map_top, LinearEquiv.range]

/-- `ProjectiveLinearEquiv` preserves `IsIrreducibleProjectiveRep` in both directions. -/
theorem ProjectiveLinearEquiv.isIrreducibleProjectiveRep_iff
    (e : ProjectiveLinearEquiv ρ₁ ρ₂) :
    IsIrreducibleProjectiveRep ρ₁ ↔ IsIrreducibleProjectiveRep ρ₂ :=
  ⟨e.isIrreducibleProjectiveRep, e.symm.isIrreducibleProjectiveRep⟩

/-- `IsLinearlyProjectiveEquiv` preserves `IsIrreducibleProjectiveRep`. -/
theorem IsLinearlyProjectiveEquiv.isIrreducibleProjectiveRep_iff
    (h : IsLinearlyProjectiveEquiv ρ₁ ρ₂) :
    IsIrreducibleProjectiveRep ρ₁ ↔ IsIrreducibleProjectiveRep ρ₂ :=
  let ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp h
  e.isIrreducibleProjectiveRep_iff

private theorem isIrreducibleProjectiveRep_iff_isSimpleOrder_submodule :
    IsIrreducibleProjectiveRep ρ₁ ↔
      IsSimpleOrder {W : Submodule k V₁ // IsProjectiveSubmodule ρ₁ W} := by
  rw [isSimpleOrder_iff, isIrreducibleProjectiveRep_iff]
  refine ⟨fun ⟨hV, hW⟩ ↦ ?_, fun ⟨⟨⟨W₁, _⟩, ⟨W₂, _⟩, hne⟩, hW⟩ ↦ ?_⟩
  · refine ⟨⟨⟨⊥, ⊤, fun h01 ↦ bot_ne_top (congrArg Subtype.val h01)⟩⟩, fun W ↦ ?_⟩
    exact (hW W.val W.property).imp Subtype.ext Subtype.ext
  · have hWne : W₁ ≠ W₂ := fun h ↦ hne (Subtype.ext h)
    have hV : Nontrivial V₁ := by
      contrapose! hWne
      exact Subsingleton.elim W₁ W₂
    exact ⟨hV, fun W hW_inv ↦ (hW ⟨W, hW_inv⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

end Semiring

section CommSemiring

variable [CommSemiring k] [Monoid G] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}

/-- Projectively equivalent lifts have identical irreducibility. -/
theorem AreProjectivelyEquiv.isIrreducibleProjectiveRep_iff (h : AreProjectivelyEquiv ρ₁ ρ₂) :
    IsIrreducibleProjectiveRep ρ₁ ↔ IsIrreducibleProjectiveRep ρ₂ := by
  rcases areProjectivelyEquiv_iff_exists_isLinearlyProjectiveEquiv_rescale.mp h with ⟨c, _, he⟩
  exact he.isIrreducibleProjectiveRep_iff.trans (isIrreducibleProjectiveRep_rescale_iff ρ₂ c)

end CommSemiring

end IrreducibilityTransport

section LinearizationAndTwistedIrreducible

section LinearizationCommSemiring

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [MulDistribMulAction G kˣ] {α : FactorSet G kˣ} {ρ : G → V ≃ₗ[k] V}

/-- Over any commutative semiring `k`, a projective representation `ρ` of a group `G` is
irreducible if and only if the subrepresentation lattice
`Subrepresentation (hρ.linearizationRepresentation htriv)` of its central linearization is a
simple order. -/
theorem IsProjectiveRep.isIrreducibleProjectiveRep_iff_isSimpleOrder_linearization
    (hρ : IsProjectiveRep ρ (Function.curry ⇑α)) (htriv : ∀ (g : G) (a : kˣ), g • a = a) :
    IsIrreducibleProjectiveRep ρ ↔
      IsSimpleOrder (Subrepresentation (hρ.linearizationRepresentation htriv)) := by
  rw [isSimpleOrder_iff, isIrreducibleProjectiveRep_iff]
  constructor
  · rintro ⟨hV, hW⟩
    refine ⟨⟨⟨⊥, ⊤, fun h01 ↦ ?_⟩⟩, fun S ↦ ?_⟩
    · exact bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule h01)
    · have hS : IsProjectiveSubmodule ρ S.toSubmodule :=
        isProjectiveSubmodule_iff.mpr <|
          (hρ.forall_linearization_mem_iff htriv).mp fun x w hw ↦ by
            simpa only [IsProjectiveRep.linearization_apply,
              IsProjectiveRep.linearizationRepresentation_apply] using S.apply_mem_toSubmodule x hw
      exact (hW S.toSubmodule hS).imp
        (fun hbot ↦ Subrepresentation.toSubmodule_injective hbot)
        (fun htop ↦ Subrepresentation.toSubmodule_injective htop)
  · rintro ⟨⟨S₁, S₂, hSne⟩, hS⟩
    have hSub : S₁.toSubmodule ≠ S₂.toSubmodule :=
      fun h ↦ hSne (Subrepresentation.toSubmodule_injective h)
    have hV : Nontrivial V := by
      contrapose! hSub
      exact Subsingleton.elim S₁.toSubmodule S₂.toSubmodule
    refine ⟨hV, fun W hW ↦ ?_⟩
    let S : Subrepresentation (hρ.linearizationRepresentation htriv) :=
      { toSubmodule := W
        apply_mem_toSubmodule x w hw := by
          simpa only [IsProjectiveRep.linearizationRepresentation_apply,
            IsProjectiveRep.linearization_apply] using
            (hρ.forall_linearization_mem_iff htriv).mpr
              (isProjectiveSubmodule_iff.mp hW) x w hw }
    exact (hS S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)

end LinearizationCommSemiring

section LinearizationField

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [MulDistribMulAction G kˣ] {α : FactorSet G kˣ} {ρ : G → V ≃ₗ[k] V}

/-- Over a field `k`, a projective representation `ρ` of a group `G` is irreducible if and only if
its central linearization `hρ.linearizationRepresentation htriv` is an irreducible linear
representation (`Representation.IsIrreducible`). -/
theorem IsProjectiveRep.isIrreducibleProjectiveRep_iff_linearizationRepresentation
    (hρ : IsProjectiveRep ρ (Function.curry ⇑α)) (htriv : ∀ (g : G) (a : kˣ), g • a = a) :
    IsIrreducibleProjectiveRep ρ ↔ (hρ.linearizationRepresentation htriv).IsIrreducible :=
  hρ.isIrreducibleProjectiveRep_iff_isSimpleOrder_linearization htriv

end LinearizationField

section TwistedSimpleOrder

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Over any commutative semiring `k`, a projective representation `ρ` of a monoid `G` is
irreducible if and only if the `twistedMonoidAlgebra k G α`-submodule lattice of `V` (under
`hρ.toTwistedModule`) is a simple order. -/
theorem IsProjectiveRep.isIrreducibleProjectiveRep_iff_isSimpleOrder_twistedSubmodule
    (hρ : IsProjectiveRep ρ α) :
    let _ := hρ.isFactorSet
    IsIrreducibleProjectiveRep ρ ↔
      IsSimpleOrder (@Submodule (twistedMonoidAlgebra k G α) V _ _ hρ.toTwistedModule) := by
  let _ := hρ.isFactorSet
  change IsIrreducibleProjectiveRep ρ ↔
    IsSimpleOrder (@Submodule (twistedMonoidAlgebra k G α) V _ _ hρ.toTwistedModule)
  rw [isIrreducibleProjectiveRep_iff_isSimpleOrder_submodule,
    ← hρ.twistedSubmoduleOrderIso.isSimpleOrder_iff]

end TwistedSimpleOrder

section TwistedSimpleModule

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Over a commutative ring `k`, a projective representation `ρ` of a monoid `G` is irreducible if
and only if `V` (equipped with `hρ.toTwistedModule`) is a simple left
`twistedMonoidAlgebra k G α`-module (`IsSimpleModule`). -/
theorem IsProjectiveRep.isIrreducibleProjectiveRep_iff_isSimpleModule
    (hρ : IsProjectiveRep ρ α) :
    let _ := hρ.isFactorSet
    let _ : Ring (twistedMonoidAlgebra k G α) := Algebra.semiringToRing k
    let _ := hρ.toTwistedModule
    IsIrreducibleProjectiveRep ρ ↔ IsSimpleModule (twistedMonoidAlgebra k G α) V := by
  let _ := hρ.isFactorSet
  let _ : Ring (twistedMonoidAlgebra k G α) := Algebra.semiringToRing k
  let _ := hρ.toTwistedModule
  change IsIrreducibleProjectiveRep ρ ↔ IsSimpleModule (twistedMonoidAlgebra k G α) V
  rw [isSimpleModule_iff]
  exact hρ.isIrreducibleProjectiveRep_iff_isSimpleOrder_twistedSubmodule

end TwistedSimpleModule

end LinearizationAndTwistedIrreducible

/-! ### 4. Projective Schur's Lemma -/

section SchurRing

variable {k G V V₁ V₂ : Type*} [Ring k] [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  {ρ : G → V ≃ₗ[k] V} {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}

/-- **Injective half of projective Schur's lemma**: any nonzero intertwining map out of an
irreducible projective lift over a ring `k` is injective. -/
theorem IsIrreducibleProjectiveRep.injective_of_ne_zero (h₁ : IsIrreducibleProjectiveRep ρ₁)
    {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) :
    Function.Injective f := by
  rcases h₁.eq_bot_or_eq_top hf.ker with hbot | htop
  · exact LinearMap.ker_eq_bot.mp hbot
  · exact False.elim (hne (LinearMap.ker_eq_top.mp htop))

/-- **Surjective half of projective Schur's lemma**: any nonzero intertwining map into an
irreducible projective lift over a ring `k` is surjective. -/
theorem IsIrreducibleProjectiveRep.surjective_of_ne_zero (h₂ : IsIrreducibleProjectiveRep ρ₂)
    {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) :
    Function.Surjective f := by
  rcases h₂.eq_bot_or_eq_top hf.range with hbot | htop
  · exact False.elim (hne (LinearMap.range_eq_bot.mp hbot))
  · exact LinearMap.range_eq_top.mp htop

/-- **Projective Schur's lemma (bijectivity)**: every nonzero `k`-linear intertwiner between
irreducible projective lifts over a ring `k` is bijective. -/
theorem IsIrreducibleProjectiveRep.bijective_of_ne_zero (h₁ : IsIrreducibleProjectiveRep ρ₁)
    (h₂ : IsIrreducibleProjectiveRep ρ₂) {f : V₁ →ₗ[k] V₂}
    (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) :
    Function.Bijective f :=
  ⟨h₁.injective_of_ne_zero hf hne, h₂.surjective_of_ne_zero hf hne⟩

/-- Bundled form of projective Schur's lemma: every nonzero intertwiner between irreducible
projective lifts promotes via `ProjectiveLinearEquiv.ofBijective` to a `ProjectiveLinearEquiv`. -/
noncomputable def IsIrreducibleProjectiveRep.projectiveLinearEquivOfNeZero
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (h₂ : IsIrreducibleProjectiveRep ρ₂)
    {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) :
    ProjectiveLinearEquiv ρ₁ ρ₂ :=
  ProjectiveLinearEquiv.ofBijective f hf (h₁.bijective_of_ne_zero h₂ hf hne)

/-- Definitional unfolding of `IsIrreducibleProjectiveRep.projectiveLinearEquivOfNeZero`. -/
theorem IsIrreducibleProjectiveRep.projectiveLinearEquivOfNeZero_def
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (h₂ : IsIrreducibleProjectiveRep ρ₂)
    {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) :
    h₁.projectiveLinearEquivOfNeZero h₂ hf hne =
      ProjectiveLinearEquiv.ofBijective f hf (h₁.bijective_of_ne_zero h₂ hf hne) := (rfl)

/-- Pointwise evaluation of `IsIrreducibleProjectiveRep.projectiveLinearEquivOfNeZero`. -/
@[simp, grind =] theorem IsIrreducibleProjectiveRep.projectiveLinearEquivOfNeZero_apply
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (h₂ : IsIrreducibleProjectiveRep ρ₂)
    {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) (x : V₁) :
    h₁.projectiveLinearEquivOfNeZero h₂ hf hne x = f x := by
  rw [projectiveLinearEquivOfNeZero_def, ProjectiveLinearEquiv.ofBijective_apply]

/-- The inverse linear map of `h₁.projectiveLinearEquivOfNeZero h₂ hf hne` intertwines `ρ₂` and
`ρ₁`. -/
theorem IsIrreducibleProjectiveRep.isProjectiveIntertwining_symm_projectiveLinearEquivOfNeZero
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (h₂ : IsIrreducibleProjectiveRep ρ₂)
    {f : V₁ →ₗ[k] V₂} (hf : IsProjectiveIntertwining ρ₁ ρ₂ f) (hne : f ≠ 0) :
    IsProjectiveIntertwining ρ₂ ρ₁
      (h₁.projectiveLinearEquivOfNeZero h₂ hf hne).symm.toLinearEquiv.toLinearMap :=
  (h₁.projectiveLinearEquivOfNeZero h₂ hf hne).symm.isProjectiveIntertwining_toLinearMap

/-- Every nonzero element of `projectiveIntertwiningEndSubring ρ` is a two-sided unit when `ρ` is
irreducible over a ring `k`. -/
theorem IsIrreducibleProjectiveRep.isUnit_endSubring_of_ne_zero
    (hρ : IsIrreducibleProjectiveRep ρ) {f : projectiveIntertwiningEndSubring ρ} (hf : f ≠ 0) :
    IsUnit f := by
  have hf_val : (f : V →ₗ[k] V) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  let e : ProjectiveLinearEquiv ρ ρ :=
    hρ.projectiveLinearEquivOfNeZero hρ (mem_projectiveIntertwiningEndSubring.mp f.property) hf_val
  let f_inv : projectiveIntertwiningEndSubring ρ :=
    ⟨e.symm.toLinearEquiv.toLinearMap,
      mem_projectiveIntertwiningEndSubring.mpr e.symm.isProjectiveIntertwining_toLinearMap⟩
  refine ⟨⟨f, f_inv, Subtype.ext (LinearMap.ext fun v ↦ ?_),
    Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩, rfl⟩
  · simp only [Subring.coe_mul, Subring.coe_one, mul_apply_eq_comp, one_apply_eq_self, f_inv,
      LinearEquiv.coe_toLinearMap, ProjectiveLinearEquiv.coe_toLinearEquiv]
    rw [← hρ.projectiveLinearEquivOfNeZero_apply hρ
      (mem_projectiveIntertwiningEndSubring.mp f.property) hf_val, e.apply_symm_apply]
  · simp only [Subring.coe_mul, Subring.coe_one, mul_apply_eq_comp, one_apply_eq_self, f_inv,
      LinearEquiv.coe_toLinearMap, ProjectiveLinearEquiv.coe_toLinearEquiv]
    rw [← hρ.projectiveLinearEquivOfNeZero_apply hρ
      (mem_projectiveIntertwiningEndSubring.mp f.property) hf_val, e.symm_apply_apply]

/-- **Projective Schur's lemma (division ring form over rings)**: the intertwining endomorphism
subring `projectiveIntertwiningEndSubring ρ` of an irreducible projective lift carries a
`DivisionRing` structure. -/
@[instance_reducible] noncomputable def IsIrreducibleProjectiveRep.divisionRingEndSubring
    (hρ : IsIrreducibleProjectiveRep ρ) :
    DivisionRing (projectiveIntertwiningEndSubring ρ) := by
  classical
  let := hρ.nontrivial
  have : Nontrivial (projectiveIntertwiningEndSubring ρ) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩⟩
  exact DivisionRing.ofIsUnitOrEqZero fun f ↦
    if hf : f = 0 then Or.inr hf else Or.inl (hρ.isUnit_endSubring_of_ne_zero hf)

end SchurRing

section SchurCommRing

variable {k G V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {ρ : G → V ≃ₗ[k] V}

/-- Every nonzero element of `projectiveIntertwiningEndSubalgebra ρ` is a two-sided unit when `ρ`
is irreducible over a commutative ring `k`. -/
theorem IsIrreducibleProjectiveRep.isUnit_endSubalgebra_of_ne_zero
    (hρ : IsIrreducibleProjectiveRep ρ) {f : projectiveIntertwiningEndSubalgebra ρ} (hf : f ≠ 0) :
    IsUnit f := by
  have hf_val : (f : V →ₗ[k] V) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  let e : ProjectiveLinearEquiv ρ ρ :=
    hρ.projectiveLinearEquivOfNeZero hρ
        (mem_projectiveIntertwiningEndSubalgebra.mp f.property) hf_val
  let f_inv : projectiveIntertwiningEndSubalgebra ρ :=
    ⟨e.symm.toLinearEquiv.toLinearMap,
      mem_projectiveIntertwiningEndSubalgebra.mpr e.symm.isProjectiveIntertwining_toLinearMap⟩
  refine ⟨⟨f, f_inv, Subtype.ext (LinearMap.ext fun v ↦ ?_),
    Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩, rfl⟩
  · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, mul_apply_eq_comp, one_apply_eq_self, f_inv,
      LinearEquiv.coe_toLinearMap, ProjectiveLinearEquiv.coe_toLinearEquiv]
    rw [← hρ.projectiveLinearEquivOfNeZero_apply hρ
      (mem_projectiveIntertwiningEndSubalgebra.mp f.property) hf_val, e.apply_symm_apply]
  · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, mul_apply_eq_comp, one_apply_eq_self, f_inv,
      LinearEquiv.coe_toLinearMap, ProjectiveLinearEquiv.coe_toLinearEquiv]
    rw [← hρ.projectiveLinearEquivOfNeZero_apply hρ
      (mem_projectiveIntertwiningEndSubalgebra.mp f.property) hf_val, e.symm_apply_apply]

/-- **Projective Schur's lemma (division algebra form over commutative rings)**: the intertwining
endomorphism `k`-subalgebra `projectiveIntertwiningEndSubalgebra ρ` of an irreducible projective
lift carries a `DivisionRing` structure. -/
@[instance_reducible] noncomputable def IsIrreducibleProjectiveRep.divisionRingEndSubalgebra
    (hρ : IsIrreducibleProjectiveRep ρ) :
    DivisionRing (projectiveIntertwiningEndSubalgebra ρ) := by
  classical
  let := hρ.nontrivial
  have : Nontrivial (projectiveIntertwiningEndSubalgebra ρ) :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩⟩
  exact DivisionRing.ofIsUnitOrEqZero fun f ↦
    if hf : f = 0 then Or.inr hf else Or.inl (hρ.isUnit_endSubalgebra_of_ne_zero hf)

end SchurCommRing

section AlgClosedField

variable {k G V V₂ : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup V₂] [Module k V₂]

/-- Over an algebraically closed field `k`, the structure map from `k` into
`projectiveIntertwiningEndSubalgebra ρ` of a finite-dimensional irreducible projective lift is
bijective. -/
theorem IsIrreducibleProjectiveRep.algebraMap_endSubalgebra_bijective {ρ : G → V ≃ₗ[k] V}
    (hρ : IsIrreducibleProjectiveRep ρ) :
    Function.Bijective (algebraMap k (projectiveIntertwiningEndSubalgebra ρ)) := by
  let _ : DivisionRing (projectiveIntertwiningEndSubalgebra ρ) := hρ.divisionRingEndSubalgebra
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := projectiveIntertwiningEndSubalgebra ρ)

/-- **Projective Schur's lemma (`k`-algebra isomorphism)**: over an algebraically closed field `k`,
the canonical structure map `k →ₐ[k] projectiveIntertwiningEndSubalgebra ρ` of a finite-dimensional
irreducible projective lift is a `k`-algebra isomorphism. -/
noncomputable def IsIrreducibleProjectiveRep.endSubalgebraAlgEquiv {ρ : G → V ≃ₗ[k] V}
    (hρ : IsIrreducibleProjectiveRep ρ) :
    k ≃ₐ[k] projectiveIntertwiningEndSubalgebra ρ :=
  AlgEquiv.ofBijective (Algebra.ofId k (projectiveIntertwiningEndSubalgebra ρ))
    hρ.algebraMap_endSubalgebra_bijective

/-- Definitional unfolding of `IsIrreducibleProjectiveRep.endSubalgebraAlgEquiv`. -/
theorem IsIrreducibleProjectiveRep.endSubalgebraAlgEquiv_def {ρ : G → V ≃ₗ[k] V}
    (hρ : IsIrreducibleProjectiveRep ρ) :
    hρ.endSubalgebraAlgEquiv =
      AlgEquiv.ofBijective (Algebra.ofId k (projectiveIntertwiningEndSubalgebra ρ))
        hρ.algebraMap_endSubalgebra_bijective := (rfl)

/-- Coercing `hρ.endSubalgebraAlgEquiv c` to `Module.End k V` yields `c • LinearMap.id`. -/
@[simp, grind =] theorem IsIrreducibleProjectiveRep.coe_endSubalgebraAlgEquiv_apply
    {ρ : G → V ≃ₗ[k] V} (hρ : IsIrreducibleProjectiveRep ρ) (c : k) :
    (hρ.endSubalgebraAlgEquiv c : Module.End k V) = c • LinearMap.id := by
  change (algebraMap k (projectiveIntertwiningEndSubalgebra ρ) c : Module.End k V) =
    c • LinearMap.id
  rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, Subalgebra.coe_one,
    Module.End.one_eq_id]

/-- **Projective Schur's lemma over an algebraically closed field (unique scalar rigidity)**: every
intertwining endomorphism of a finite-dimensional irreducible projective lift over an algebraically
closed field is `c • LinearMap.id` for a unique scalar `c : k`. -/
theorem IsIrreducibleProjectiveRep.existsUnique_eq_smul_id {ρ : G → V ≃ₗ[k] V}
    (hρ : IsIrreducibleProjectiveRep ρ) {f : V →ₗ[k] V}
    (hf : IsProjectiveIntertwining ρ ρ f) :
    ∃! c : k, f = c • LinearMap.id := by
  let fA : projectiveIntertwiningEndSubalgebra ρ :=
    ⟨f, mem_projectiveIntertwiningEndSubalgebra.mpr hf⟩
  refine ⟨hρ.endSubalgebraAlgEquiv.symm fA, ?_, fun d hd ↦ ?_⟩
  · have hc := congrArg Subtype.val (hρ.endSubalgebraAlgEquiv.apply_symm_apply fA)
    simpa only [coe_endSubalgebraAlgEquiv_apply] using hc.symm
  · apply hρ.endSubalgebraAlgEquiv.injective
    apply Subtype.ext
    rw [hρ.endSubalgebraAlgEquiv.apply_symm_apply, coe_endSubalgebraAlgEquiv_apply]
    exact hd.symm

/-- **Projective Schur's lemma over an algebraically closed field (existence form)**: every
intertwining endomorphism of a finite-dimensional irreducible projective lift over an algebraically
closed field is a scalar multiple of `LinearMap.id`. -/
theorem IsIrreducibleProjectiveRep.exists_eq_smul_id {ρ : G → V ≃ₗ[k] V}
    (hρ : IsIrreducibleProjectiveRep ρ) {f : V →ₗ[k] V}
    (hf : IsProjectiveIntertwining ρ ρ f) :
    ∃ c : k, f = c • LinearMap.id :=
  (hρ.existsUnique_eq_smul_id hf).exists

/-- **Unique unit-scalar rigidity of linear equivalences** between a finite-dimensional irreducible
projective lift `ρ₁` over an algebraically closed field `k` and any projective lift `ρ₂`. -/
theorem IsIrreducibleProjectiveRep.existsUnique_unit_smul_projectiveLinearEquiv
    {ρ₁ : G → V ≃ₗ[k] V} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (hρ₁ : IsIrreducibleProjectiveRep ρ₁)
    (e₁ e₂ : ProjectiveLinearEquiv ρ₁ ρ₂) :
    ∃! u : kˣ, ∀ x : V, e₁ x = (u : k) • e₂ x := by
  let := hρ₁.nontrivial
  obtain ⟨c, hc, hc_uniq⟩ :=
    hρ₁.existsUnique_eq_smul_id (e₁.trans e₂.symm).isProjectiveIntertwining_toLinearMap
  have hc_ne : c ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv0 : (e₁.trans e₂.symm) v = 0 := by simpa using DFunLike.congr_fun hc v
    exact hv ((e₁.trans e₂.symm).toLinearEquiv.injective (by simpa using hv0))
  refine ⟨Units.mk0 c hc_ne, fun x ↦ ?_, fun u hu ↦ Units.ext ?_⟩
  · have hx := DFunLike.congr_fun hc x
    simp only [LinearEquiv.coe_toLinearMap, ProjectiveLinearEquiv.coe_toLinearEquiv,
      ProjectiveLinearEquiv.trans_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx
    simpa using congrArg e₂ hx
  · refine hc_uniq (u : k) (LinearMap.ext fun x ↦ ?_)
    simp only [LinearEquiv.coe_toLinearMap, ProjectiveLinearEquiv.coe_toLinearEquiv,
      ProjectiveLinearEquiv.trans_apply, LinearMap.smul_apply, LinearMap.id_apply, hu x, map_smul,
      e₂.symm_apply_apply]

/-- **Existence of unit-scalar proportionality** between any two `ProjectiveLinearEquiv`s out of a
finite-dimensional irreducible projective lift over an algebraically closed field `k`. -/
theorem IsIrreducibleProjectiveRep.exists_unit_smul_projectiveLinearEquiv
    {ρ₁ : G → V ≃ₗ[k] V} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (hρ₁ : IsIrreducibleProjectiveRep ρ₁)
    (e₁ e₂ : ProjectiveLinearEquiv ρ₁ ρ₂) :
    ∃ u : kˣ, ∀ x : V, e₁ x = (u : k) • e₂ x :=
  (hρ₁.existsUnique_unit_smul_projectiveLinearEquiv e₁ e₂).exists

end AlgClosedField

/-! ### 5. Domain-Authentic `[Nontrivial]` Separation Witnesses -/

section Witnesses

private def trivZModTwoRatRep : Multiplicative (ZMod 2) → (ℚ ≃ₗ[ℚ] ℚ) :=
  fun _ ↦ LinearEquiv.refl ℚ ℚ

private def twoScaleZModTwo : Multiplicative (ZMod 2) → ℚˣ :=
  fun g ↦ if g = 1 then 1 else Units.mk0 2 (by norm_num)

private def scaledZModTwoRatRep : Multiplicative (ZMod 2) → (ℚ ≃ₗ[ℚ] ℚ) :=
  fun g ↦ (trivZModTwoRatRep g).trans (LinearEquiv.smulOfUnit (twoScaleZModTwo g))

private def trivZModTwoRatProdRep : Multiplicative (ZMod 2) → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)) :=
  fun _ ↦ LinearEquiv.refl ℚ (ℚ × ℚ)

private theorem isProjectiveRep_trivZModTwoRatRep :
    IsProjectiveRep trivZModTwoRatRep
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) :=
  IsProjectiveRep.of_monoidHom (1 : Multiplicative (ZMod 2) →* (ℚ ≃ₗ[ℚ] ℚ))

private theorem isProjectiveRep_scaledZModTwoRatRep :
    IsProjectiveRep scaledZModTwoRatRep
      (fun g₁ g₂ ↦ twoScaleZModTwo g₁ * twoScaleZModTwo g₂ *
        (twoScaleZModTwo (g₁ * g₂))⁻¹ *
        (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) g₁ g₂) :=
  isProjectiveRep_trivZModTwoRatRep.rescale twoScaleZModTwo (by simp [twoScaleZModTwo])

private theorem isProjectiveRep_trivZModTwoRatProdRep :
    IsProjectiveRep trivZModTwoRatProdRep
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) :=
  IsProjectiveRep.of_monoidHom (1 : Multiplicative (ZMod 2) →* ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)))

/-- Positive and negative `[Nontrivial]` witnesses for `IsIrreducibleProjectiveRep` with
`G = Multiplicative (ZMod 2)` on `ℚ` and `ℚ × ℚ`. -/
theorem exists_nontrivial_isIrreducibleProjectiveRep_and_not :
    (∃ (ρ : Multiplicative (ZMod 2) → (ℚ ≃ₗ[ℚ] ℚ))
        (α : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ),
      Nontrivial ℚ ∧ IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ) ∧
    (∃ (ρ : Multiplicative (ZMod 2) → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)))
        (α : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ),
      Nontrivial (ℚ × ℚ) ∧ IsProjectiveRep ρ α ∧ ¬ IsIrreducibleProjectiveRep ρ) := by
  refine ⟨⟨scaledZModTwoRatRep, _, inferInstance, isProjectiveRep_scaledZModTwoRatRep,
      isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun W _ ↦ eq_bot_or_eq_top W⟩⟩,
    ⟨swapZModTwoRatProdRep, 1, inferInstance, isProjectiveRep_swapZModTwoRatProdRep, ?_⟩⟩
  intro hirr
  let diag : Submodule ℚ (ℚ × ℚ) :=
    LinearMap.ker (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)
  have hdiag : IsProjectiveSubmodule swapZModTwoRatProdRep diag :=
    isProjectiveSubmodule_iff.mpr fun g x hx ↦ by
      rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
      · simpa using hx
      · simpa [diag, sub_eq_zero, eq_comm] using hx
  rcases hirr.eq_bot_or_eq_top hdiag with hbot | htop
  · have hmem : ((1 : ℚ), (1 : ℚ)) ∈ diag := by simp [diag]
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem : ((1 : ℚ), (0 : ℚ)) ∈ diag := by rw [htop]; exact Submodule.mem_top
    simp [diag] at hmem

/-- Positive and negative `[Nontrivial]` witnesses for `AreProjectivelyEquiv` under
`Multiplicative (ZMod 2)` on `ℚ` (exhibiting `AreProjectivelyEquiv ∧ ¬ IsLinearlyProjectiveEquiv`)
and `ℚ × ℚ` (exhibiting `¬ AreProjectivelyEquiv`). -/
theorem exists_nontrivial_areProjectivelyEquiv_and_not :
    (∃ (ρ₁ ρ₂ : Multiplicative (ZMod 2) → (ℚ ≃ₗ[ℚ] ℚ))
        (α₁ α₂ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ),
      Nontrivial ℚ ∧ IsProjectiveRep ρ₁ α₁ ∧ IsProjectiveRep ρ₂ α₂ ∧
      AreProjectivelyEquiv ρ₁ ρ₂ ∧ ¬ IsLinearlyProjectiveEquiv ρ₁ ρ₂) ∧
    (∃ ρ₁ ρ₂ : Multiplicative (ZMod 2) → ((ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)),
      Nontrivial (ℚ × ℚ) ∧
      IsProjectiveRep ρ₁ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) ∧
      IsProjectiveRep ρ₂ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℚˣ) ∧
      ¬ AreProjectivelyEquiv ρ₁ ρ₂) := by
  refine ⟨⟨scaledZModTwoRatRep, trivZModTwoRatRep, _, 1, inferInstance,
      isProjectiveRep_scaledZModTwoRatRep, isProjectiveRep_trivZModTwoRatRep,
      IsProjectiveRep.areProjectivelyEquiv_rescale twoScaleZModTwo (by simp [twoScaleZModTwo]),
      ?_⟩,
    ⟨trivZModTwoRatProdRep, swapZModTwoRatProdRep, inferInstance,
      isProjectiveRep_trivZModTwoRatProdRep, isProjectiveRep_swapZModTwoRatProdRep, ?_⟩⟩
  · intro hlin
    rcases isLinearlyProjectiveEquiv_iff.mp hlin with ⟨e⟩
    have hfac := e.factorSet_eq
      isProjectiveRep_scaledZModTwoRatRep isProjectiveRep_trivZModTwoRatRep
    have hg := congrArg Units.val
      (congrFun (congrFun hfac (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1))
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    simp [twoScaleZModTwo, hne, hmul] at hg
    norm_num at hg
  · intro hequiv
    rcases areProjectivelyEquiv_iff.mp hequiv with ⟨e, c, _, he⟩
    have hy := he (Multiplicative.ofAdd 1) (e.symm (1, 0))
    simp only [trivZModTwoRatProdRep, LinearEquiv.refl_apply, e.apply_symm_apply,
      swapZModTwoRatProdRep_ofAdd_one, LinearEquiv.prodComm_apply] at hy
    have hfst := congrArg Prod.fst hy
    simp at hfst

end Witnesses

end TauCeti
