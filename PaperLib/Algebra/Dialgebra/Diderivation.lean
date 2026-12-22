module

public import PaperLib.Algebra.Dialgebra.LeftSymmetric
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Diassociative Derivations, Diderivations, Inner Operators, and Lie Actions

Reusable theory of derivations and diderivations of diassociative algebras (Loday's associative
dialgebras) over arbitrary commutative rings: left and right multiplication operators into
`Module.End R D`, the derivation Lie subalgebra `Dialgebra.derivationLieAlgebra`, the diderivation
submodule `Dialgebra.diderivationSubmodule`, inner operators `Dialgebra.ad` and `Dialgebra.Ad`,
the Lie module action of derivations on diderivations, the coincidence theorem on
`AssocAsDialgebra A`, and concrete two-dimensional separation witnesses.

## Main declarations

- `DialgebraRing.{sub_vdash,vdash_sub,nsmul_vdash,vdash_nsmul,sub_dashv,dashv_sub,nsmul_dashv,
  dashv_nsmul}`: subtraction and natural-number scalar lemmas for dialgebra products.
- `DialgebraModule.{vdashLeft,vdashRight,dashvLeft,dashvRight}` and bridge lemmas
  `{vdashLeft_eq_vdashMap,vdashRight_eq_flip_vdashMap,dashvLeft_eq_dashvMap,
  dashvRight_eq_flip_dashvMap}`: left and right multiplication endomorphisms into
  `Module.End R D` defined via `DialgebraModule.{vdashMap,dashvMap}`.
- `AssocAsDialgebra.{ofLinearEquiv,vdash_eq_dashv}`: `R`-linear equivalence with `A` and equality
  of `vdash` and `dashv` on `AssocAsDialgebra A`.
- `Dialgebra.derivationLieAlgebra`, `Dialgebra.ad`, `Dialgebra.lie_ad`: the Lie subalgebra of
  dialgebra derivations and inner derivations `ad R a b = dashv b a - vdash a b`.
- `DialgebraDerivation.equivDerivationLieAlgebra`, `DialgebraDerivation.toLinearMapHom_eq_coe_comp`:
  canonical `R`-linear isomorphism between bundled `DialgebraDerivation R D` and
  `Dialgebra.derivationLieAlgebra R D`.
- `Dialgebra.diderivationSubmodule`, `Dialgebra.Ad`, `Dialgebra.lie_Ad`: the `R`-submodule of
  diderivations and inner diderivations `Ad R a b = vdash b a - dashv a b`.
- `Dialgebra.lie_mem_diderivationSubmodule`, `Dialgebra.instBracketDiderivation`,
  `Dialgebra.instLieRingModuleDiderivation`, `Dialgebra.instLieModuleDiderivation`: the Lie module
  action `⁅d, δ⁆` of derivations on diderivations.
- `Dialgebra.derivationLieAlgebra_toSubmodule_eq_diderivationSubmodule`,
  `Dialgebra.derivationLieAlgebraAssocEquiv`, `Dialgebra.diderivationSubmoduleAssocEquiv`:
  coincidence of derivations and diderivations when `⊢ = ⊣` and explicit equivalences with
  `TauCeti.derivationLieAlgebra R A` for `AssocAsDialgebra A`.
- `DiassocWitness.{e₀,e₁,scaleSnd,scaleSnd_mem_derivationLieAlgebra,ad_eq_zero,Ad_eq_zero,
  diderivationSubmodule_eq_bot,derivationLieAlgebra_ne_diderivationSubmodule}`: derivation and
  diderivation separation witnesses on `DiassocWitness K` over arbitrary commutative rings
  (and nontrivial commutative rings `K`).
- `Dialgebra.AsymTwoDimDialgebra`, `Dialgebra.AsymTwoDimDialgebra.{vdash_ne_dashv,ad_ne_zero,
  Ad_ne_zero,lie_ad_Ad_ne_zero,derivationLieAlgebra_ne_diderivationSubmodule}`: an asymmetric
  two-dimensional diassociative algebra over any nontrivial commutative ring `R`, separating
  `vdash ≠ dashv` and `derivationLieAlgebra ≠ diderivationSubmodule` in both directions while
  witnessing nonzero `ad`, `Ad`, and Lie action.

## References

* José Gregorio Rodríguez-Nieto, Olga Patricia Salazar-Díaz, Andrés Sarrazola-Alzate, Raúl
  Velásquez, *On Derivations of Tensor Products of Perm Algebras and Associative Algebras*,
  arXiv:2510.23613 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Additional dialgebra arithmetic and multiplication operators -/

namespace DialgebraRing

section Arithmetic
variable {D : Type*} [DialgebraRing D]

/-- Subtraction distributes over the left argument of `vdash`. -/
@[simp, grind =] theorem sub_vdash (x y z : D) : vdash (x - y) z = vdash x z - vdash y z :=
  eq_sub_of_add_eq (by rw [← add_vdash, sub_add_cancel])

/-- Subtraction distributes over the right argument of `vdash`. -/
@[simp, grind =] theorem vdash_sub (x y z : D) : vdash x (y - z) = vdash x y - vdash x z :=
  eq_sub_of_add_eq (by rw [← vdash_add, sub_add_cancel])

/-- Natural-number scalar multiplication pulls out of the left argument of `vdash`. -/
@[simp, grind =] theorem nsmul_vdash (n : ℕ) (x y : D) : vdash (n • x) y = n • vdash x y :=
  (AddMonoidHom.mk' (fun u : D ↦ vdash u y) fun u v ↦ add_vdash u v y).map_nsmul n x

/-- Natural-number scalar multiplication pulls out of the right argument of `vdash`. -/
@[simp, grind =] theorem vdash_nsmul (n : ℕ) (x y : D) : vdash x (n • y) = n • vdash x y :=
  (AddMonoidHom.mk' (vdash x) (vdash_add x)).map_nsmul n y

/-- Subtraction distributes over the left argument of `dashv`. -/
@[simp, grind =] theorem sub_dashv (x y z : D) : dashv (x - y) z = dashv x z - dashv y z :=
  eq_sub_of_add_eq (by rw [← add_dashv, sub_add_cancel])

/-- Subtraction distributes over the right argument of `dashv`. -/
@[simp, grind =] theorem dashv_sub (x y z : D) : dashv x (y - z) = dashv x y - dashv x z :=
  eq_sub_of_add_eq (by rw [← dashv_add, sub_add_cancel])

/-- Natural-number scalar multiplication pulls out of the left argument of `dashv`. -/
@[simp, grind =] theorem nsmul_dashv (n : ℕ) (x y : D) : dashv (n • x) y = n • dashv x y :=
  (AddMonoidHom.mk' (fun u : D ↦ dashv u y) fun u v ↦ add_dashv u v y).map_nsmul n x

/-- Natural-number scalar multiplication pulls out of the right argument of `dashv`. -/
@[simp, grind =] theorem dashv_nsmul (n : ℕ) (x y : D) : dashv x (n • y) = n • dashv x y :=
  (AddMonoidHom.mk' (dashv x) (dashv_add x)).map_nsmul n y

end Arithmetic

end DialgebraRing

namespace DialgebraModule

section Operators
variable (R : Type*) {D : Type*} [CommRing R] [DialgebraRing D] [DialgebraModule R D]

/-- Left `vdash` multiplication operator `x ↦ (y ↦ x ⊢ y)` as an `R`-linear map into
`Module.End R D`. -/
@[expose] def vdashLeft : D →ₗ[R] Module.End R D :=
  vdashMap R D

/-- `DialgebraModule.vdashLeft R` agrees definitionally with `DialgebraModule.vdashMap R D`. -/
theorem vdashLeft_eq_vdashMap : vdashLeft R (D := D) = vdashMap R D :=
  rfl

/-- Applying `vdashLeft R x` to `y` computes `x ⊢ y`. -/
@[simp, grind =] theorem vdashLeft_apply (x y : D) :
    vdashLeft R x y = DialgebraRing.vdash x y := rfl

/-- Right `vdash` multiplication operator `x ↦ (y ↦ y ⊢ x)` as an `R`-linear map into
`Module.End R D`. -/
@[expose] def vdashRight : D →ₗ[R] Module.End R D :=
  (vdashMap R D).flip

/-- `DialgebraModule.vdashRight R` agrees definitionally with
`(DialgebraModule.vdashMap R D).flip`. -/
theorem vdashRight_eq_flip_vdashMap : vdashRight R (D := D) = (vdashMap R D).flip :=
  rfl

/-- Applying `vdashRight R x` to `y` computes `y ⊢ x`. -/
@[simp, grind =] theorem vdashRight_apply (x y : D) :
    vdashRight R x y = DialgebraRing.vdash y x := rfl

/-- Left `dashv` multiplication operator `x ↦ (y ↦ x ⊣ y)` as an `R`-linear map into
`Module.End R D`. -/
@[expose] def dashvLeft : D →ₗ[R] Module.End R D :=
  dashvMap R D

/-- `DialgebraModule.dashvLeft R` agrees definitionally with `DialgebraModule.dashvMap R D`. -/
theorem dashvLeft_eq_dashvMap : dashvLeft R (D := D) = dashvMap R D :=
  rfl

/-- Applying `dashvLeft R x` to `y` computes `x ⊣ y`. -/
@[simp, grind =] theorem dashvLeft_apply (x y : D) :
    dashvLeft R x y = DialgebraRing.dashv x y := rfl

/-- Right `dashv` multiplication operator `x ↦ (y ↦ y ⊣ x)` as an `R`-linear map into
`Module.End R D`. -/
@[expose] def dashvRight : D →ₗ[R] Module.End R D :=
  (dashvMap R D).flip

/-- `DialgebraModule.dashvRight R` agrees definitionally with
`(DialgebraModule.dashvMap R D).flip`. -/
theorem dashvRight_eq_flip_dashvMap : dashvRight R (D := D) = (dashvMap R D).flip :=
  rfl

/-- Applying `dashvRight R x` to `y` computes `y ⊣ x`. -/
@[simp, grind =] theorem dashvRight_apply (x y : D) :
    dashvRight R x y = DialgebraRing.dashv y x := rfl

end Operators

end DialgebraModule

/-! ### 2. Linear equivalence and coincidence lemmas for `AssocAsDialgebra` -/

namespace AssocAsDialgebra

/-- Canonical `R`-linear equivalence between `A` and `AssocAsDialgebra A`. -/
@[expose] def ofLinearEquiv (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    A ≃ₗ[R] AssocAsDialgebra A where
  toFun := of
  invFun := toInner
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `AssocAsDialgebra.ofLinearEquiv R`. -/
@[simp] theorem ofLinearEquiv_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (a : A) :
    ofLinearEquiv R a = of a := rfl

/-- Pointwise evaluation of `(AssocAsDialgebra.ofLinearEquiv R).symm`. -/
@[simp] theorem ofLinearEquiv_symm_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x : AssocAsDialgebra A) :
    (ofLinearEquiv R).symm x = toInner x := rfl

/-- `vdash` and `dashv` coincide identically on `AssocAsDialgebra A`. -/
theorem vdash_eq_dashv {A : Type*} [NonUnitalNonAssocRing A] (x y : AssocAsDialgebra A) :
    DialgebraRing.vdash x y = DialgebraRing.dashv x y := rfl

end AssocAsDialgebra

/-! ### 3. Derivations, diderivations, inner operators, and Lie action -/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Dialgebra

section Derivations

variable (R D : Type*) [CommRing R] [DialgebraRing D] [DialgebraModule R D]

/-- **The derivation Lie algebra** of a dialgebra `D`: `R`-linear endomorphisms `d : Module.End R D`
satisfying the Leibniz rule for both `DialgebraRing.vdash` and `DialgebraRing.dashv`, viewed as a
Lie subalgebra of `Module.End R D` under the commutator bracket. -/
@[expose] def derivationLieAlgebra : LieSubalgebra R (Module.End R D) where
  carrier :=
    {d | (∀ x y : D, d (DialgebraRing.vdash x y) =
            DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y)) ∧
         (∀ x y : D, d (DialgebraRing.dashv x y) =
            DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y))}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' hd₁ hd₂ :=
    ⟨fun x y ↦ by
       simp only [LinearMap.add_apply, hd₁.1 x y, hd₂.1 x y, DialgebraRing.add_vdash,
         DialgebraRing.vdash_add]
       abel,
     fun x y ↦ by
       simp only [LinearMap.add_apply, hd₁.2 x y, hd₂.2 x y, DialgebraRing.add_dashv,
         DialgebraRing.dashv_add]
       abel⟩
  smul_mem' r _ hd :=
    ⟨fun x y ↦ by
       simp only [LinearMap.smul_apply, hd.1 x y, smul_add, DialgebraModule.smul_vdash,
         DialgebraModule.vdash_smul],
     fun x y ↦ by
       simp only [LinearMap.smul_apply, hd.2 x y, smul_add, DialgebraModule.smul_dashv,
         DialgebraModule.dashv_smul]⟩
  lie_mem' hd₁ hd₂ :=
    ⟨fun x y ↦ by
       simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hd₂.1 x y,
         hd₁.1 x y, map_add, hd₁.1 _ y, hd₁.1 x _, hd₂.1 _ y, hd₂.1 x _,
         DialgebraRing.sub_vdash, DialgebraRing.vdash_sub]
       abel,
     fun x y ↦ by
       simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hd₂.2 x y,
         hd₁.2 x y, map_add, hd₁.2 _ y, hd₁.2 x _, hd₂.2 _ y, hd₂.2 x _,
         DialgebraRing.sub_dashv, DialgebraRing.dashv_sub]
       abel⟩

variable {R D}

/-- Membership characterization for `Dialgebra.derivationLieAlgebra`. -/
@[simp]
theorem mem_derivationLieAlgebra {d : Module.End R D} :
    d ∈ derivationLieAlgebra R D ↔
      (∀ x y : D, d (DialgebraRing.vdash x y) =
        DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y)) ∧
      (∀ x y : D, d (DialgebraRing.dashv x y) =
        DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y)) :=
  Iff.rfl

/-- Membership characterization for the underlying submodule of
`Dialgebra.derivationLieAlgebra`. -/
theorem mem_toSubmodule_derivationLieAlgebra {d : Module.End R D} :
    d ∈ (derivationLieAlgebra R D : Submodule R (Module.End R D)) ↔
      d ∈ derivationLieAlgebra R D :=
  LieSubalgebra.mem_toSubmodule _

namespace derivationLieAlgebra

/-- Leibniz rule for `vdash` on a dialgebra derivation. -/
@[simp]
theorem vdash_leibniz (d : derivationLieAlgebra R D) (x y : D) :
    (d : Module.End R D) (DialgebraRing.vdash x y) =
      DialgebraRing.vdash ((d : Module.End R D) x) y +
        DialgebraRing.vdash x ((d : Module.End R D) y) :=
  d.property.1 x y

/-- Leibniz rule for `dashv` on a dialgebra derivation. -/
@[simp]
theorem dashv_leibniz (d : derivationLieAlgebra R D) (x y : D) :
    (d : Module.End R D) (DialgebraRing.dashv x y) =
      DialgebraRing.dashv ((d : Module.End R D) x) y +
        DialgebraRing.dashv x ((d : Module.End R D) y) :=
  d.property.2 x y

/-- Extensionality for dialgebra derivations. -/
@[ext]
theorem ext {d₁ d₂ : derivationLieAlgebra R D}
    (h : ∀ x : D, (d₁ : Module.End R D) x = (d₂ : Module.End R D) x) : d₁ = d₂ :=
  Subtype.ext (LinearMap.ext h)

end derivationLieAlgebra

end Derivations

end Dialgebra

namespace DialgebraDerivation

section Equiv

variable {R D : Type*} [CommRing R] [DialgebraRing D] [DialgebraModule R D]

/-- Canonical `R`-linear equivalence between bundled `DialgebraDerivation R D` and the
derivation Lie subalgebra `Dialgebra.derivationLieAlgebra R D`. -/
@[expose] def equivDerivationLieAlgebra :
    DialgebraDerivation R D ≃ₗ[R] Dialgebra.derivationLieAlgebra R D where
  toFun d := ⟨(d : D →ₗ[R] D), ⟨d.map_vdash, d.map_dashv⟩⟩
  invFun d :=
    { toLinearMap := (d : Module.End R D)
      map_dashv' := d.property.2
      map_vdash' := d.property.1 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercing `equivDerivationLieAlgebra d` to `Module.End R D` recovers `(d : D →ₗ[R] D)`. -/
@[simp]
theorem equivDerivationLieAlgebra_apply_coe (d : DialgebraDerivation R D) :
    (equivDerivationLieAlgebra d : Module.End R D) = (d : D →ₗ[R] D) :=
  rfl

/-- Pointwise evaluation of `equivDerivationLieAlgebra.symm d`. -/
@[simp]
theorem equivDerivationLieAlgebra_symm_apply
    (d : Dialgebra.derivationLieAlgebra R D) (x : D) :
    equivDerivationLieAlgebra.symm d x = (d : Module.End R D) x :=
  rfl

/-- Coercing `equivDerivationLieAlgebra.symm d` to `D →ₗ[R] D` recovers
`(d : Module.End R D)`. -/
@[simp]
theorem equivDerivationLieAlgebra_symm_apply_coe
    (d : Dialgebra.derivationLieAlgebra R D) :
    (equivDerivationLieAlgebra.symm d : D →ₗ[R] D) = (d : Module.End R D) :=
  rfl

/-- `DialgebraDerivation.toLinearMapHom` factors through `equivDerivationLieAlgebra` and the
submodule inclusion of `Dialgebra.derivationLieAlgebra R D`. -/
theorem toLinearMapHom_eq_coe_comp :
    (toLinearMapHom : DialgebraDerivation R D →ₗ[R] Module.End R D) =
      (Dialgebra.derivationLieAlgebra R D : Submodule R (Module.End R D)).subtype.comp
        equivDerivationLieAlgebra.toLinearMap :=
  rfl

end Equiv

end DialgebraDerivation

namespace Dialgebra

section InnerDerivations

variable (R : Type*) {D : Type*} [CommRing R] [DiassociativeRing D] [DialgebraModule R D]

/-- The inner derivation endomorphism `b ↦ b ⊣ a - a ⊢ b` (`R_a^⊣ - L_a^⊢`) satisfies both
Leibniz rules on any diassociative algebra `D`. -/
theorem ad_mem_derivationLieAlgebra (a : D) :
    DialgebraModule.dashvRight R a - DialgebraModule.vdashLeft R a ∈ derivationLieAlgebra R D := by
  refine mem_derivationLieAlgebra.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [LinearMap.sub_apply, DialgebraModule.dashvRight_apply,
      DialgebraModule.vdashLeft_apply, DialgebraRing.sub_vdash, DialgebraRing.vdash_sub]
    rw [← DiassociativeRing.vdash_vdash_eq_dashv_vdash' x a y,
      DiassociativeRing.vdash_assoc x a y, DiassociativeRing.vdash_assoc a x y,
      DiassociativeRing.vdash_dashv x y a]
    abel
  · simp only [LinearMap.sub_apply, DialgebraModule.dashvRight_apply,
      DialgebraModule.vdashLeft_apply, DialgebraRing.sub_dashv, DialgebraRing.dashv_sub,
      DiassociativeRing.dashv_assoc, DiassociativeRing.dashv_dashv_eq_dashv_vdash',
      DiassociativeRing.vdash_dashv]
    abel

/-- **Inner derivations** of a diassociative algebra `D`: the `R`-linear map `a ↦ R_a^⊣ - L_a^⊢`
sending `a` to `b ↦ b ⊣ a - a ⊢ b`. -/
@[expose] def ad : D →ₗ[R] derivationLieAlgebra R D :=
  (DialgebraModule.dashvRight R - DialgebraModule.vdashLeft R).codRestrict
    (derivationLieAlgebra R D).toSubmodule (ad_mem_derivationLieAlgebra R)

/-- Underlying endomorphism of `Dialgebra.ad R a`. -/
theorem coe_ad (a : D) :
    (ad R a : Module.End R D) = DialgebraModule.dashvRight R a - DialgebraModule.vdashLeft R a :=
  rfl

/-- Pointwise evaluation of the inner derivation `Dialgebra.ad R a`. -/
@[simp, grind =]
theorem ad_apply (a b : D) :
    (ad R a : Module.End R D) b = DialgebraRing.dashv b a - DialgebraRing.vdash a b :=
  rfl

/-- The Lie bracket of any dialgebra derivation `d` with an inner derivation `ad R a` is the
inner derivation `ad R (d a)`. -/
theorem lie_ad (d : derivationLieAlgebra R D) (a : D) :
    ⁅d, ad R a⁆ = ad R ((d : Module.End R D) a) := by
  ext b
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    ad_apply, map_sub, derivationLieAlgebra.dashv_leibniz, derivationLieAlgebra.vdash_leibniz]
  abel

end InnerDerivations

section Diderivations

variable (R D : Type*) [CommRing R] [DialgebraRing D] [DialgebraModule R D]

/-- **The diderivation submodule** `Dider D` of a dialgebra `D`: the `R`-submodule of
`Module.End R D` consisting of linear maps `δ` satisfying
`δ (x ⊢ y) = δ (x ⊣ y) = δ x ⊣ y + x ⊢ δ y` for all `x, y : D`. -/
@[expose] def diderivationSubmodule : Submodule R (Module.End R D) where
  carrier :=
    {δ | ∀ x y : D,
      δ (DialgebraRing.vdash x y) = δ (DialgebraRing.dashv x y) ∧
      δ (DialgebraRing.vdash x y) =
        DialgebraRing.dashv (δ x) y + DialgebraRing.vdash x (δ y)}
  zero_mem' x y := by simp
  add_mem' {δ₁ δ₂} h₁ h₂ x y := by
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.add_apply, (h₁ x y).1, (h₂ x y).1]
    · simp only [LinearMap.add_apply, (h₁ x y).2, (h₂ x y).2,
        DialgebraRing.add_dashv, DialgebraRing.vdash_add]
      abel
  smul_mem' r δ h x y := by
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.smul_apply, (h x y).1]
    · simp only [LinearMap.smul_apply, (h x y).2, smul_add,
        DialgebraModule.smul_dashv, DialgebraModule.vdash_smul]

variable {R D}

/-- Membership characterization for `Dialgebra.diderivationSubmodule`. -/
@[simp]
theorem mem_diderivationSubmodule {δ : Module.End R D} :
    δ ∈ diderivationSubmodule R D ↔
      ∀ x y : D,
        δ (DialgebraRing.vdash x y) = δ (DialgebraRing.dashv x y) ∧
        δ (DialgebraRing.vdash x y) =
          DialgebraRing.dashv (δ x) y + DialgebraRing.vdash x (δ y) :=
  Iff.rfl

namespace diderivationSubmodule

/-- A diderivation agrees on `x ⊢ y` and `x ⊣ y`. -/
theorem apply_vdash_eq_apply_dashv (δ : diderivationSubmodule R D) (x y : D) :
    (δ : Module.End R D) (DialgebraRing.vdash x y) =
      (δ : Module.End R D) (DialgebraRing.dashv x y) :=
  (δ.property x y).1

/-- Mixed Leibniz rule for a diderivation applied to `x ⊢ y`. -/
@[simp]
theorem apply_vdash (δ : diderivationSubmodule R D) (x y : D) :
    (δ : Module.End R D) (DialgebraRing.vdash x y) =
      DialgebraRing.dashv ((δ : Module.End R D) x) y +
        DialgebraRing.vdash x ((δ : Module.End R D) y) :=
  (δ.property x y).2

/-- Mixed Leibniz rule for a diderivation applied to `x ⊣ y`. -/
@[simp]
theorem apply_dashv (δ : diderivationSubmodule R D) (x y : D) :
    (δ : Module.End R D) (DialgebraRing.dashv x y) =
      DialgebraRing.dashv ((δ : Module.End R D) x) y +
        DialgebraRing.vdash x ((δ : Module.End R D) y) := by
  rw [← apply_vdash_eq_apply_dashv, apply_vdash]

/-- Extensionality for dialgebra diderivations. -/
@[ext]
theorem ext {δ₁ δ₂ : diderivationSubmodule R D}
    (h : ∀ x : D, (δ₁ : Module.End R D) x = (δ₂ : Module.End R D) x) : δ₁ = δ₂ :=
  Subtype.ext (LinearMap.ext h)

end diderivationSubmodule

end Diderivations

section InnerDiderivations

variable (R : Type*) {D : Type*} [CommRing R] [DiassociativeRing D] [DialgebraModule R D]

/-- The inner diderivation endomorphism `b ↦ b ⊢ a - a ⊣ b` (`R_a^⊢ - L_a^⊣`) belongs to
`Dialgebra.diderivationSubmodule R D`. -/
theorem Ad_mem_diderivationSubmodule (a : D) :
    DialgebraModule.vdashRight R a - DialgebraModule.dashvLeft R a ∈
      diderivationSubmodule R D := by
  refine mem_diderivationSubmodule.mpr fun x y ↦ ⟨?_, ?_⟩
  · simp only [LinearMap.sub_apply, DialgebraModule.vdashRight_apply,
      DialgebraModule.dashvLeft_apply]
    rw [DiassociativeRing.vdash_vdash_eq_dashv_vdash',
      DiassociativeRing.dashv_dashv_eq_dashv_vdash']
  · simp only [LinearMap.sub_apply, DialgebraModule.vdashRight_apply,
      DialgebraModule.dashvLeft_apply, DialgebraRing.sub_dashv, DialgebraRing.vdash_sub]
    rw [DiassociativeRing.vdash_dashv, DiassociativeRing.dashv_assoc,
      DiassociativeRing.dashv_dashv_eq_dashv_vdash', ← DiassociativeRing.vdash_assoc]
    abel

/-- **Inner diderivations** of a diassociative algebra `D`: the `R`-linear map `a ↦ R_a^⊢ - L_a^⊣`
sending `a` to `b ↦ b ⊢ a - a ⊣ b`. -/
@[expose] def Ad : D →ₗ[R] diderivationSubmodule R D :=
  (DialgebraModule.vdashRight R - DialgebraModule.dashvLeft R).codRestrict
    (diderivationSubmodule R D) (Ad_mem_diderivationSubmodule R)

/-- Underlying endomorphism of `Dialgebra.Ad R a`. -/
theorem coe_Ad (a : D) :
    (Ad R a : Module.End R D) = DialgebraModule.vdashRight R a - DialgebraModule.dashvLeft R a :=
  rfl

/-- Pointwise evaluation of the inner diderivation `Dialgebra.Ad R a`. -/
@[simp, grind =]
theorem Ad_apply (a b : D) :
    (Ad R a : Module.End R D) b = DialgebraRing.vdash b a - DialgebraRing.dashv a b :=
  rfl

end InnerDiderivations

section LieAction

variable {R D : Type*} [CommRing R] [DialgebraRing D] [DialgebraModule R D]

/-- The commutator of a derivation `d` and a diderivation `δ` in `Module.End R D` is again a
diderivation. -/
theorem lie_mem_diderivationSubmodule (d : derivationLieAlgebra R D)
    (δ : diderivationSubmodule R D) :
    ⁅(d : Module.End R D), (δ : Module.End R D)⁆ ∈ diderivationSubmodule R D := by
  refine mem_diderivationSubmodule.mpr fun x y ↦ ⟨?_, ?_⟩
  · simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      diderivationSubmodule.apply_vdash_eq_apply_dashv, derivationLieAlgebra.vdash_leibniz,
      derivationLieAlgebra.dashv_leibniz, map_add]
  · simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      diderivationSubmodule.apply_vdash, derivationLieAlgebra.vdash_leibniz,
      map_add, derivationLieAlgebra.dashv_leibniz,
      DialgebraRing.sub_dashv, DialgebraRing.vdash_sub]
    abel

/-- Lie bracket action of `Dialgebra.derivationLieAlgebra R D` on
`Dialgebra.diderivationSubmodule R D` given by commutator in `Module.End R D`. -/
instance instBracketDiderivation :
    Bracket (derivationLieAlgebra R D) (diderivationSubmodule R D) where
  bracket d δ :=
    ⟨⁅(d : Module.End R D), (δ : Module.End R D)⁆, lie_mem_diderivationSubmodule d δ⟩

/-- Pointwise evaluation of the commutator action `⁅d, δ⁆` of a derivation `d` on a
diderivation `δ`. -/
@[simp]
theorem diderivationSubmodule.bracket_apply (d : derivationLieAlgebra R D)
    (δ : diderivationSubmodule R D) (x : D) :
    ((⁅d, δ⁆ : diderivationSubmodule R D) : Module.End R D) x =
      (d : Module.End R D) ((δ : Module.End R D) x) -
        (δ : Module.End R D) ((d : Module.End R D) x) :=
  rfl

/-- `LieRingModule` structure for `Dialgebra.derivationLieAlgebra R D` acting on
`Dialgebra.diderivationSubmodule R D`. -/
instance instLieRingModuleDiderivation :
    LieRingModule (derivationLieAlgebra R D) (diderivationSubmodule R D) where
  add_lie d₁ d₂ δ := by
    ext x
    simp only [diderivationSubmodule.bracket_apply, AddMemClass.coe_add, LinearMap.add_apply,
      map_add]
    abel
  lie_add d δ₁ δ₂ := by
    ext x
    simp only [diderivationSubmodule.bracket_apply, Submodule.coe_add, LinearMap.add_apply,
      map_add]
    abel
  leibniz_lie d₁ d₂ δ := Subtype.ext <|
    _root_.leibniz_lie (d₁ : Module.End R D) (d₂ : Module.End R D) (δ : Module.End R D)

/-- `LieModule R` structure for `Dialgebra.derivationLieAlgebra R D` acting on
`Dialgebra.diderivationSubmodule R D`. -/
instance instLieModuleDiderivation :
    LieModule R (derivationLieAlgebra R D) (diderivationSubmodule R D) where
  smul_lie r d δ := Subtype.ext <|
    _root_.smul_lie r (d : Module.End R D) (δ : Module.End R D)
  lie_smul r d δ := Subtype.ext <|
    _root_.lie_smul r (d : Module.End R D) (δ : Module.End R D)

end LieAction

section LieActionInner

variable {R D : Type*} [CommRing R] [DiassociativeRing D] [DialgebraModule R D]

/-- The action of a dialgebra derivation `d` on an inner diderivation `Ad R a` equals
`Ad R (d a)`. -/
theorem lie_Ad (d : derivationLieAlgebra R D) (a : D) :
    ⁅d, Ad R a⁆ = Ad R ((d : Module.End R D) a) := by
  ext b
  simp only [diderivationSubmodule.bracket_apply, Ad_apply, map_sub,
    derivationLieAlgebra.vdash_leibniz, derivationLieAlgebra.dashv_leibniz]
  abel

end LieActionInner

/-! ### 4. Coincidence for associative algebras (`AssocAsDialgebra`) -/

section AssociativeCoincidence

variable (R : Type*) {D : Type*} [CommRing R] [DialgebraRing D] [DialgebraModule R D]

/-- When `vdash = dashv`, the underlying `R`-submodule of derivations equals the submodule of
diderivations. -/
theorem derivationLieAlgebra_toSubmodule_eq_diderivationSubmodule
    (h : ∀ x y : D, DialgebraRing.vdash x y = DialgebraRing.dashv x y) :
    (derivationLieAlgebra R D : Submodule R (Module.End R D)) = diderivationSubmodule R D := by
  ext f
  simp only [LieSubalgebra.mem_toSubmodule, mem_derivationLieAlgebra, mem_diderivationSubmodule]
  constructor
  · rintro ⟨hv, _⟩ x y
    exact ⟨by rw [h x y], by rw [hv x y, ← h (f x) y]⟩
  · intro hd
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [(hd x y).2, ← h (f x) y]
    · rw [← (hd x y).1, (hd x y).2, h x (f y)]

end AssociativeCoincidence

section AssocEquivs

variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- On `AssocAsDialgebra A`, dialgebra derivations and diderivations form the exact same
`R`-submodule of `Module.End R (AssocAsDialgebra A)`. -/
theorem derivationLieAlgebraAssoc_toSubmodule_eq_diderivationSubmodule :
    (derivationLieAlgebra R (AssocAsDialgebra A) :
        Submodule R (Module.End R (AssocAsDialgebra A))) =
      diderivationSubmodule R (AssocAsDialgebra A) :=
  derivationLieAlgebra_toSubmodule_eq_diderivationSubmodule R
    AssocAsDialgebra.vdash_eq_dashv

private lemma lieConj_mem_derivationLieAlgebra_assoc_iff
    {d : Module.End R (AssocAsDialgebra A)} :
    (AssocAsDialgebra.ofLinearEquiv R).symm.lieConj d ∈ TauCeti.derivationLieAlgebra R A ↔
      d ∈ derivationLieAlgebra R (AssocAsDialgebra A) := by
  rw [TauCeti.mem_derivationLieAlgebra, mem_derivationLieAlgebra]
  constructor
  · intro h
    suffices ∀ x y : AssocAsDialgebra A,
        d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y) from
      ⟨this, fun x y ↦ this x y⟩
    intro x y
    have hxy := h ((AssocAsDialgebra.ofLinearEquiv R).symm x)
      ((AssocAsDialgebra.ofLinearEquiv R).symm y)
    simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, AssocAsDialgebra.ofLinearEquiv_apply,
      AssocAsDialgebra.ofLinearEquiv_symm_apply, AssocAsDialgebra.of_toInner] at hxy
    exact congrArg AssocAsDialgebra.of hxy
  · rintro ⟨hv, _⟩ a b
    have hab := hv (AssocAsDialgebra.ofLinearEquiv R a) (AssocAsDialgebra.ofLinearEquiv R b)
    simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, AssocAsDialgebra.ofLinearEquiv_apply,
      AssocAsDialgebra.ofLinearEquiv_symm_apply]
    exact congrArg AssocAsDialgebra.toInner hab

/-- Conjugation by `AssocAsDialgebra.ofLinearEquiv R` gives a Lie algebra equivalence between
dialgebra derivations of `AssocAsDialgebra A` and associative derivations
`TauCeti.derivationLieAlgebra R A`. -/
def derivationLieAlgebraAssocEquiv :
    derivationLieAlgebra R (AssocAsDialgebra A) ≃ₗ⁅R⁆ TauCeti.derivationLieAlgebra R A :=
  LieEquiv.ofSubalgebras _ _ (AssocAsDialgebra.ofLinearEquiv R).symm.lieConj <| by
    refine SetLike.ext fun d ↦ ?_
    obtain ⟨d', rfl⟩ := (AssocAsDialgebra.ofLinearEquiv R).symm.lieConj.surjective d
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, lieConj_mem_derivationLieAlgebra_assoc_iff]

variable {R A}

/-- Pointwise evaluation of `Dialgebra.derivationLieAlgebraAssocEquiv`. -/
@[simp]
theorem derivationLieAlgebraAssocEquiv_apply
    (d : derivationLieAlgebra R (AssocAsDialgebra A)) (a : A) :
    (derivationLieAlgebraAssocEquiv R A d : Module.End R A) a =
      AssocAsDialgebra.toInner
        ((d : Module.End R (AssocAsDialgebra A)) (AssocAsDialgebra.of a)) := by
  rfl

/-- Pointwise evaluation of `(Dialgebra.derivationLieAlgebraAssocEquiv R A).symm`. -/
@[simp]
theorem derivationLieAlgebraAssocEquiv_symm_apply
    (d : TauCeti.derivationLieAlgebra R A) (x : AssocAsDialgebra A) :
    ((derivationLieAlgebraAssocEquiv R A).symm d : Module.End R (AssocAsDialgebra A)) x =
      AssocAsDialgebra.of
        ((d : Module.End R A) (AssocAsDialgebra.toInner x)) := by
  simp only [derivationLieAlgebraAssocEquiv, LieEquiv.ofSubalgebras_symm_apply,
    LinearEquiv.lieConj_symm, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, AssocAsDialgebra.ofLinearEquiv_apply,
    AssocAsDialgebra.ofLinearEquiv_symm_apply]

variable (R A)

/-- Conjugation by `AssocAsDialgebra.ofLinearEquiv R` gives an `R`-linear equivalence between
dialgebra diderivations of `AssocAsDialgebra A` and associative derivations
`TauCeti.derivationLieAlgebra R A`. -/
def diderivationSubmoduleAssocEquiv :
    diderivationSubmodule R (AssocAsDialgebra A) ≃ₗ[R] TauCeti.derivationLieAlgebra R A :=
  ((LinearEquiv.ofEq _ _
    (derivationLieAlgebraAssoc_toSubmodule_eq_diderivationSubmodule R A)).symm.trans
    (derivationLieAlgebraAssocEquiv R A).toLinearEquiv)

variable {R A}

/-- Pointwise evaluation of `Dialgebra.diderivationSubmoduleAssocEquiv`. -/
@[simp]
theorem diderivationSubmoduleAssocEquiv_apply
    (δ : diderivationSubmodule R (AssocAsDialgebra A)) (a : A) :
    (diderivationSubmoduleAssocEquiv R A δ : Module.End R A) a =
      AssocAsDialgebra.toInner
        ((δ : Module.End R (AssocAsDialgebra A)) (AssocAsDialgebra.of a)) := by
  rfl

/-- Pointwise evaluation of `(Dialgebra.diderivationSubmoduleAssocEquiv R A).symm`. -/
@[simp]
theorem diderivationSubmoduleAssocEquiv_symm_apply
    (d : TauCeti.derivationLieAlgebra R A) (x : AssocAsDialgebra A) :
    ((diderivationSubmoduleAssocEquiv R A).symm d : Module.End R (AssocAsDialgebra A)) x =
      AssocAsDialgebra.of
        ((d : Module.End R A) (AssocAsDialgebra.toInner x)) := by
  simp only [diderivationSubmoduleAssocEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  rfl

/-- The equivalences `derivationLieAlgebraAssocEquiv` and `diderivationSubmoduleAssocEquiv`
intertwine the Lie module action on `AssocAsDialgebra A` with the adjoint Lie bracket of
`TauCeti.derivationLieAlgebra R A`. -/
theorem diderivationSubmoduleAssocEquiv_lie
    (d : derivationLieAlgebra R (AssocAsDialgebra A))
    (δ : diderivationSubmodule R (AssocAsDialgebra A)) :
    diderivationSubmoduleAssocEquiv R A ⁅d, δ⁆ =
      ⁅derivationLieAlgebraAssocEquiv R A d, diderivationSubmoduleAssocEquiv R A δ⁆ := by
  ext a
  simp only [diderivationSubmoduleAssocEquiv_apply, diderivationSubmodule.bracket_apply,
    LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    derivationLieAlgebraAssocEquiv_apply, AssocAsDialgebra.of_toInner]
  rfl

/-- On `AssocAsDialgebra A`, `Dialgebra.ad` and `Dialgebra.Ad` induce the same endomorphism. -/
theorem ad_assoc_eq_Ad (a : AssocAsDialgebra A) :
    (ad R a : Module.End R (AssocAsDialgebra A)) =
      (Ad R a : Module.End R (AssocAsDialgebra A)) := by
  ext b
  rfl

end AssocEquivs

section UnitalAssocInner

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Under `derivationLieAlgebraAssocEquiv`, the inner dialgebra derivation `ad R (of a)`
corresponds to `-TauCeti.innerDerivation R a`. -/
theorem derivationLieAlgebraAssocEquiv_ad (a : A) :
    derivationLieAlgebraAssocEquiv R A (ad R (AssocAsDialgebra.of a)) =
      -TauCeti.innerDerivation R a := by
  ext b
  simp only [derivationLieAlgebraAssocEquiv_apply, ad_apply, NegMemClass.coe_neg,
    LinearMap.neg_apply, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  change AssocAsDialgebra.toInner
      (DialgebraRing.dashv (AssocAsDialgebra.of b) (AssocAsDialgebra.of a)) -
    AssocAsDialgebra.toInner
      (DialgebraRing.vdash (AssocAsDialgebra.of a) (AssocAsDialgebra.of b)) =
    -(a * b - b * a)
  rw [AssocAsDialgebra.dashv_apply, AssocAsDialgebra.vdash_apply, AssocAsDialgebra.toInner_of,
    AssocAsDialgebra.toInner_of]
  abel

end UnitalAssocInner

end Dialgebra

/-! ### 5. Concrete two-dimensional witnesses -/

namespace DiassocWitness

section Witnesses

/-- First standard basis vector `(1, 0)` of `DiassocWitness K`. -/
def e₀ (K : Type*) [Zero K] [One K] : DiassocWitness K :=
  of ![1, 0]

/-- Second standard basis vector `(0, 1)` of `DiassocWitness K`. -/
def e₁ (K : Type*) [Zero K] [One K] : DiassocWitness K :=
  of ![0, 1]

/-- Inner coordinate vector of `DiassocWitness.e₀ K`. -/
@[simp] theorem toInner_e₀ {K : Type*} [Zero K] [One K] :
    toInner (e₀ K) = ![1, 0] := by
  rfl

/-- Inner coordinate vector of `DiassocWitness.e₁ K`. -/
@[simp] theorem toInner_e₁ {K : Type*} [Zero K] [One K] :
    toInner (e₁ K) = ![0, 1] := by
  rfl

private lemma ext_toInner {K : Type*} {x y : DiassocWitness K}
    (h : ∀ i : Fin 2, toInner x i = toInner y i) : x = y :=
  congrArg of (funext h)

private lemma toInner_add {K : Type*} [CommRing K] (x y : DiassocWitness K) (i : Fin 2) :
    toInner (x + y) i = toInner x i + toInner y i :=
  rfl

private lemma toInner_sub {K : Type*} [CommRing K] (x y : DiassocWitness K) (i : Fin 2) :
    toInner (x - y) i = toInner x i - toInner y i :=
  rfl

private lemma toInner_smul {K : Type*} [CommRing K] (r : K) (x : DiassocWitness K)
    (i : Fin 2) :
    toInner (r • x) i = r * toInner x i :=
  rfl

/-- Scaling the second coordinate `(x₀, x₁) ↦ (0, x₁)` on `DiassocWitness K` as a `K`-linear
endomorphism. -/
def scaleSnd (K : Type*) [CommRing K] : Module.End K (DiassocWitness K) where
  toFun x := of ![0, toInner x 1]
  map_add' x y := congrArg of <| funext fun i ↦ by
    fin_cases i
    · exact (add_zero (0 : K)).symm
    · rfl
  map_smul' r x := congrArg of <| funext fun i ↦ by
    fin_cases i
    · exact (mul_zero r).symm
    · rfl

/-- Pointwise evaluation of `DiassocWitness.scaleSnd K`. -/
@[simp] theorem scaleSnd_apply {K : Type*} [CommRing K] (x : DiassocWitness K) :
    scaleSnd K x = of ![0, toInner x 1] := by
  rfl

/-- First coordinate of `DiassocWitness.scaleSnd K x`. -/
theorem toInner_scaleSnd_zero {K : Type*} [CommRing K] (x : DiassocWitness K) :
    toInner (scaleSnd K x) 0 = 0 := by
  rfl

/-- Second coordinate of `DiassocWitness.scaleSnd K x`. -/
theorem toInner_scaleSnd_one {K : Type*} [CommRing K] (x : DiassocWitness K) :
    toInner (scaleSnd K x) 1 = toInner x 1 := by
  rfl

/-- `DiassocWitness.scaleSnd K` is a dialgebra derivation of `DiassocWitness K`. -/
theorem scaleSnd_mem_derivationLieAlgebra {K : Type*} [CommRing K] :
    scaleSnd K ∈ Dialgebra.derivationLieAlgebra K (DiassocWitness K) := by
  refine Dialgebra.mem_derivationLieAlgebra.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    exact ext_toInner fun i ↦ by fin_cases i <;> simp [toInner_add]

/-- Because `DiassocWitness K` satisfies `x ⊣ y = y ⊢ x`, all inner derivations `ad` vanish. -/
theorem ad_eq_zero {K : Type*} [CommRing K] :
    (Dialgebra.ad K : DiassocWitness K →ₗ[K] _) = 0 := by
  ext a b
  exact ext_toInner fun i ↦ by simp [toInner_sub, mul_comm]

/-- Because `DiassocWitness K` satisfies `x ⊣ y = y ⊢ x`, all inner diderivations `Ad`
vanish. -/
theorem Ad_eq_zero {K : Type*} [CommRing K] :
    (Dialgebra.Ad K : DiassocWitness K →ₗ[K] _) = 0 := by
  ext a b
  exact ext_toInner fun i ↦ by simp [toInner_sub, mul_comm]

/-- On `DiassocWitness K`, every diderivation vanishes identically. -/
theorem diderivationSubmodule_eq_bot {K : Type*} [CommRing K] :
    Dialgebra.diderivationSubmodule K (DiassocWitness K) = ⊥ := by
  rw [eq_bot_iff]
  intro δ hδ
  rw [Submodule.mem_bot]
  let δd : Dialgebra.diderivationSubmodule K (DiassocWitness K) := ⟨δ, hδ⟩
  have he₁ : δ (e₁ K) = 0 := by
    have h := Dialgebra.diderivationSubmodule.apply_vdash_eq_apply_dashv δd (e₀ K) (e₁ K)
    have hv : DialgebraRing.vdash (e₀ K) (e₁ K) = e₁ K :=
      ext_toInner fun i ↦ by fin_cases i <;> simp
    have hd : DialgebraRing.dashv (e₀ K) (e₁ K) = 0 :=
      ext_toInner fun i ↦ by fin_cases i <;> simp
    simpa [δd, hv, hd] using h
  have he₀ : δ (e₀ K) = 0 := by
    have h := Dialgebra.diderivationSubmodule.apply_vdash δd (e₀ K) (e₀ K)
    have hv : DialgebraRing.vdash (e₀ K) (e₀ K) = e₀ K :=
      ext_toInner fun i ↦ by fin_cases i <;> simp
    have hsum : DialgebraRing.dashv (δ (e₀ K)) (e₀ K) +
        DialgebraRing.vdash (e₀ K) (δ (e₀ K)) = δ (e₀ K) + δ (e₀ K) :=
      ext_toInner fun i ↦ by simp [toInner_add]
    change δ (DialgebraRing.vdash (e₀ K) (e₀ K)) = _ at h
    rw [hv, hsum] at h
    exact add_eq_left.mp h.symm
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = toInner x 0 • e₀ K + toInner x 1 • e₁ K :=
    ext_toInner fun i ↦ by fin_cases i <;> simp [toInner_add, toInner_smul]
  rw [hx, map_add, map_smul, map_smul, he₀, he₁]
  simp

/-- Over any nontrivial commutative ring `K`, derivations and diderivations on `DiassocWitness K`
do not coincide: `scaleSnd K` is a nonzero derivation whereas
`diderivationSubmodule K (DiassocWitness K) = ⊥`. -/
theorem derivationLieAlgebra_ne_diderivationSubmodule {K : Type*} [CommRing K] [Nontrivial K] :
    (Dialgebra.derivationLieAlgebra K (DiassocWitness K) :
        Submodule K (Module.End K (DiassocWitness K))) ≠
      Dialgebra.diderivationSubmodule K (DiassocWitness K) := by
  intro h
  have hmem : scaleSnd K ∈ Dialgebra.diderivationSubmodule K (DiassocWitness K) := by
    rw [← h, Dialgebra.mem_toSubmodule_derivationLieAlgebra]
    exact scaleSnd_mem_derivationLieAlgebra
  rw [diderivationSubmodule_eq_bot, Submodule.mem_bot] at hmem
  have h1 := congrArg (fun f : Module.End K (DiassocWitness K) ↦ toInner (f (e₁ K)) 1) hmem
  simp at h1

end Witnesses

end DiassocWitness

namespace Dialgebra

/-- Asymmetric two-dimensional Loday dialgebra on `R × R` for a commutative ring `R`, with
`(x₀, x₁) ⊢ (y₀, y₁) = (x₀ * y₀, x₀ * y₁)` and `(x₀, x₁) ⊣ (y₀, y₁) = (x₀ * y₀, 0)`. Unlike
`DiassocWitness`, it has nonzero inner derivations `ad`, nonzero inner diderivations `Ad`, and
a nontrivial Lie module action `⁅ad, Ad⁆`. -/
@[expose] def AsymTwoDimDialgebra (R : Type*) : Type _ := R × R

namespace AsymTwoDimDialgebra

/-- Construct an element of `AsymTwoDimDialgebra R` from its two coordinates. -/
@[expose] def mk {R : Type*} (x₀ x₁ : R) : AsymTwoDimDialgebra R := (x₀, x₁)

/-- First coordinate of an element of `AsymTwoDimDialgebra R`. -/
@[expose] def fst {R : Type*} (x : AsymTwoDimDialgebra R) : R := x.1

/-- Second coordinate of an element of `AsymTwoDimDialgebra R`. -/
@[expose] def snd {R : Type*} (x : AsymTwoDimDialgebra R) : R := x.2

/-- Extensionality for `AsymTwoDimDialgebra R`. -/
@[ext] theorem ext {R : Type*} {x y : AsymTwoDimDialgebra R}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Prod.ext h₁ h₂

@[simp] theorem fst_mk {R : Type*} (x₀ x₁ : R) : (mk x₀ x₁).fst = x₀ := rfl

@[simp] theorem snd_mk {R : Type*} (x₀ x₁ : R) : (mk x₀ x₁).snd = x₁ := rfl

section Instances
variable {R : Type*} [CommRing R]

/-- Additive group structure on `AsymTwoDimDialgebra R` inherited from `R × R`. -/
instance instAddCommGroup : AddCommGroup (AsymTwoDimDialgebra R) :=
  inferInstanceAs (AddCommGroup (R × R))

/-- `R`-module structure on `AsymTwoDimDialgebra R` inherited from `R × R`. -/
instance instModule : Module R (AsymTwoDimDialgebra R) :=
  inferInstanceAs (Module R (R × R))

/-- `Nontrivial` instance on `AsymTwoDimDialgebra R` when `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (AsymTwoDimDialgebra R) :=
  inferInstanceAs (Nontrivial (R × R))

@[simp] theorem fst_zero : (0 : AsymTwoDimDialgebra R).fst = 0 := rfl

@[simp] theorem snd_zero : (0 : AsymTwoDimDialgebra R).snd = 0 := rfl

@[simp] theorem fst_add (x y : AsymTwoDimDialgebra R) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem snd_add (x y : AsymTwoDimDialgebra R) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem fst_neg (x : AsymTwoDimDialgebra R) : (-x).fst = -x.fst := rfl

@[simp] theorem snd_neg (x : AsymTwoDimDialgebra R) : (-x).snd = -x.snd := rfl

@[simp] theorem fst_sub (x y : AsymTwoDimDialgebra R) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem snd_sub (x y : AsymTwoDimDialgebra R) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem fst_smul (r : R) (x : AsymTwoDimDialgebra R) : (r • x).fst = r * x.fst := rfl

@[simp] theorem snd_smul (r : R) (x : AsymTwoDimDialgebra R) : (r • x).snd = r * x.snd := rfl

/-- `DialgebraRing` structure on `AsymTwoDimDialgebra R`. -/
instance instDialgebraRing : DialgebraRing (AsymTwoDimDialgebra R) where
  toAddCommGroup := instAddCommGroup
  vdash x y := mk (x.fst * y.fst) (x.fst * y.snd)
  dashv x y := mk (x.fst * y.fst) 0
  add_vdash x y z := by ext <;> simp <;> ring
  vdash_add x y z := by ext <;> simp <;> ring
  add_dashv x y z := by ext <;> simp; ring
  dashv_add x y z := by ext <;> simp; ring

@[simp] theorem vdash_fst (x y : AsymTwoDimDialgebra R) :
    (DialgebraRing.vdash x y).fst = x.fst * y.fst := rfl

@[simp] theorem vdash_snd (x y : AsymTwoDimDialgebra R) :
    (DialgebraRing.vdash x y).snd = x.fst * y.snd := rfl

@[simp] theorem dashv_fst (x y : AsymTwoDimDialgebra R) :
    (DialgebraRing.dashv x y).fst = x.fst * y.fst := rfl

@[simp] theorem dashv_snd (x y : AsymTwoDimDialgebra R) :
    (DialgebraRing.dashv x y).snd = 0 := rfl

/-- `DiassociativeRing` structure on `AsymTwoDimDialgebra R`. -/
instance instDiassociativeRing : DiassociativeRing (AsymTwoDimDialgebra R) where
  dashv_assoc x y z := by ext <;> simp; ring
  dashv_dashv_eq_dashv_vdash' x y z := by ext <;> simp
  vdash_dashv x y z := by ext <;> simp; ring
  vdash_vdash_eq_dashv_vdash' x y z := by ext <;> simp
  vdash_assoc x y z := by ext <;> simp <;> ring

/-- `DialgebraModule R` structure on `AsymTwoDimDialgebra R`. -/
instance instDialgebraModule : DialgebraModule R (AsymTwoDimDialgebra R) where
  toModule := instModule
  smul_vdash r x y := by ext <;> simp <;> ring
  vdash_smul r x y := by ext <;> simp <;> ring
  smul_dashv r x y := by ext <;> simp; ring
  dashv_smul r x y := by ext <;> simp; ring

end Instances

section Witnesses

/-- First standard basis vector `(1, 0)` of `AsymTwoDimDialgebra R`. -/
def e₀ (R : Type*) [Zero R] [One R] : AsymTwoDimDialgebra R := mk 1 0

/-- Second standard basis vector `(0, 1)` of `AsymTwoDimDialgebra R`. -/
def e₁ (R : Type*) [Zero R] [One R] : AsymTwoDimDialgebra R := mk 0 1

@[simp] theorem e₀_fst {R : Type*} [Zero R] [One R] : (e₀ R).fst = 1 := by rfl

@[simp] theorem e₀_snd {R : Type*} [Zero R] [One R] : (e₀ R).snd = 0 := by rfl

@[simp] theorem e₁_fst {R : Type*} [Zero R] [One R] : (e₁ R).fst = 0 := by rfl

@[simp] theorem e₁_snd {R : Type*} [Zero R] [One R] : (e₁ R).snd = 1 := by rfl

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, the operations `vdash` and `dashv` on
`AsymTwoDimDialgebra R` are distinct. -/
theorem vdash_ne_dashv :
    (DialgebraRing.vdash :
        AsymTwoDimDialgebra R → AsymTwoDimDialgebra R → AsymTwoDimDialgebra R) ≠
      DialgebraRing.dashv := by
  intro h
  have h0 := congrArg (fun op ↦ (op (e₀ R) (e₁ R)).snd) h
  simp at h0

/-- Over any nontrivial commutative ring `R`, the inner derivation map `Dialgebra.ad R` on
`AsymTwoDimDialgebra R` is nonzero. -/
theorem ad_ne_zero :
    (ad R :
        AsymTwoDimDialgebra R →ₗ[R] derivationLieAlgebra R (AsymTwoDimDialgebra R)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f ↦ ((f (e₀ R) : Module.End R (AsymTwoDimDialgebra R)) (e₁ R)).snd) h
  simp at h0

/-- Over any nontrivial commutative ring `R`, the inner diderivation map `Dialgebra.Ad R` on
`AsymTwoDimDialgebra R` is nonzero. -/
theorem Ad_ne_zero :
    (Ad R :
        AsymTwoDimDialgebra R →ₗ[R] diderivationSubmodule R (AsymTwoDimDialgebra R)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f ↦ ((f (e₁ R) : Module.End R (AsymTwoDimDialgebra R)) (e₀ R)).snd) h
  simp at h0

/-- Over any nontrivial commutative ring `R`, the Lie module action of `ad R e₀` on `Ad R e₁`
is nonzero. -/
theorem lie_ad_Ad_ne_zero :
    ⁅ad R (e₀ R), Ad R (e₁ R)⁆ ≠ 0 := by
  intro h
  have h0 := congrArg
    (fun δ : diderivationSubmodule R (AsymTwoDimDialgebra R) ↦
      ((δ : Module.End R (AsymTwoDimDialgebra R)) (e₀ R)).snd) h
  simp at h0

/-- Over any nontrivial commutative ring `R`, `derivationLieAlgebra` and `diderivationSubmodule` on
`AsymTwoDimDialgebra R` do not coincide: `ad R e₀` is a derivation that is not a diderivation,
and `Ad R e₁` is a diderivation that is not a derivation. -/
theorem derivationLieAlgebra_ne_diderivationSubmodule :
    (derivationLieAlgebra R (AsymTwoDimDialgebra R) :
        Submodule R (Module.End R (AsymTwoDimDialgebra R))) ≠
      diderivationSubmodule R (AsymTwoDimDialgebra R) ∧
    ((ad R (e₀ R) : Module.End R (AsymTwoDimDialgebra R)) ∉
        diderivationSubmodule R (AsymTwoDimDialgebra R)) ∧
    ((Ad R (e₁ R) : Module.End R (AsymTwoDimDialgebra R)) ∉
        derivationLieAlgebra R (AsymTwoDimDialgebra R)) := by
  have hnot_dider :
      (ad R (e₀ R) : Module.End R (AsymTwoDimDialgebra R)) ∉
        diderivationSubmodule R (AsymTwoDimDialgebra R) := by
    intro hmem
    have h := diderivationSubmodule.apply_vdash_eq_apply_dashv
      ⟨_, hmem⟩ (e₀ R) (e₁ R)
    have h0 := congrArg snd h
    simp at h0
  have hnot_der :
      (Ad R (e₁ R) : Module.End R (AsymTwoDimDialgebra R)) ∉
        derivationLieAlgebra R (AsymTwoDimDialgebra R) := by
    intro hmem
    have h := derivationLieAlgebra.dashv_leibniz ⟨_, hmem⟩ (e₀ R) (e₀ R)
    have h0 := congrArg snd h
    simp at h0
  refine ⟨fun heq ↦ hnot_dider ?_, hnot_dider, hnot_der⟩
  rw [← heq, mem_toSubmodule_derivationLieAlgebra]
  exact (ad R (e₀ R)).property

end Witnesses

end AsymTwoDimDialgebra

end Dialgebra
