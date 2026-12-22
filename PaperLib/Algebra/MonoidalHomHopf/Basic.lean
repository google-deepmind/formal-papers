module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Monoidal Hom-Modules and Monoidal Hom-Algebras

Foundational theory of the symmetric monoidal category of Hom-modules and monoidal Hom-algebras
over a commutative ring `R`, following Caenepeel–Goyvaerts ("Monoidal Hom-Hopf algebras", 2011):

1. **The monoidal category of Hom-modules (`HomModule`, `IsHomMap`, `assoc`, `IsHomSubmodule`)**:
   objects `(M, α)` with an `R`-linear automorphism `twist : M ≃ₗ[R] M` and inverse `twistInv`,
   tensor products `(M ⊗[R] N, twist ⊗ twist)` and base unit `(R, id)`, Hom-linear maps
   `IsHomMap f`, the twisted associator `assoc`, and Hom-submodules `IsHomSubmodule` with closure
   operations and induced `HomModule` structures on subtypes and quotients.
2. **Monoidal Hom-algebras (`MonoidalHomAlgebra`, `hmul`, `IsRightHomIdeal`, `IsLeftHomIdeal`,
   `IsTwoSidedHomIdeal`)**: unital Hom-associative algebras in the monoidal category of
   Hom-modules, tensor products `A ⊗[R] B`, right/left/two-sided Hom-ideals, and quotient
   monoidal Hom-algebras `A ⧸ I`.

## Main declarations

- `MonoidalHom.HomModule`, `MonoidalHom.twist`, `MonoidalHom.twistInv`,
  `MonoidalHom.instHomModuleBase`, `MonoidalHom.instHomModuleTensorProduct`,
  `MonoidalHom.IsHomMap`, `MonoidalHom.assoc`, `MonoidalHom.IsHomSubmodule`,
  `MonoidalHom.HomModule.subtypeTwist`, `MonoidalHom.HomModule.quotientTwist`,
  `MonoidalHom.instHomModuleSubtype`, `MonoidalHom.instHomModuleQuotient`.
- `MonoidalHom.MonoidalHomAlgebra`, `MonoidalHom.hmul`,
  `MonoidalHom.instMonoidalHomAlgebraBase`, `MonoidalHom.instMonoidalHomAlgebraTensorProduct`,
  `MonoidalHom.IsRightHomIdeal`, `MonoidalHom.IsLeftHomIdeal`,
  `MonoidalHom.IsTwoSidedHomIdeal`, `MonoidalHom.isTwoSidedHomIdeal_ker`,
  `MonoidalHom.instMonoidalHomAlgebraQuotient`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Hom-modules, Hom-linear maps, monoidal associator, and Hom-submodules -/

/-- A Hom-module over a commutative ring `R` is an `R`-module `M` equipped with a distinguished
`R`-linear automorphism `twist : M ≃ₗ[R] M`. -/
class HomModule (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The structural `R`-linear automorphism of the Hom-module `M`. -/
  twist : M ≃ₗ[R] M

export HomModule (twist)

section HomModuleSingle

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [HomModule R M]

/-- The inverse structural automorphism `twist.symm` on a Hom-module. -/
def twistInv : M ≃ₗ[R] M :=
  (HomModule.twist (R := R) (M := M)).symm

/-- Definitional unfolding of `twistInv` as `twist.symm`. -/
theorem twistInv_def : twistInv (R := R) (M := M) = (twist (R := R) (M := M)).symm := rfl

@[simp]
theorem twist_twistInv (x : M) : twist (R := R) (twistInv (R := R) x) = x :=
  LinearEquiv.apply_symm_apply (twist (R := R)) x

@[simp]
theorem twistInv_twist (x : M) : twistInv (R := R) (twist (R := R) x) = x :=
  LinearEquiv.symm_apply_apply (twist (R := R)) x

@[simp]
theorem twistInv_trans_twist :
    (twistInv (R := R) (M := M)).trans (twist (R := R) (M := M)) = LinearEquiv.refl R M := by
  ext x; simp

@[simp]
theorem twist_trans_twistInv :
    (twist (R := R) (M := M)).trans (twistInv (R := R) (M := M)) = LinearEquiv.refl R M := by
  ext x; simp

/-- Composing `twist` and `twistInv` as `R`-linear maps gives `LinearMap.id`. -/
theorem twist_comp_twistInv :
    (twist (R := R) (M := M)).toLinearMap.comp (twistInv (R := R) (M := M)).toLinearMap =
      LinearMap.id := by
  ext x; simp

/-- Composing `twistInv` and `twist` as `R`-linear maps gives `LinearMap.id`. -/
theorem twistInv_comp_twist :
    (twistInv (R := R) (M := M)).toLinearMap.comp (twist (R := R) (M := M)).toLinearMap =
      LinearMap.id := by
  ext x; simp

end HomModuleSingle

section HomModuleBase

variable {R : Type*} [CommRing R]

/-- The base ring `R` as the monoidal unit Hom-module with trivial twist `LinearEquiv.refl R R`. -/
instance instHomModuleBase : HomModule R R where
  twist := LinearEquiv.refl R R

@[simp]
theorem twist_base (r : R) : twist (R := R) r = r := rfl

@[simp]
theorem twistInv_base (r : R) : twistInv (R := R) r = r := rfl

end HomModuleBase

section HomModuleTensor

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N] [HomModule R N]

/-- Tensor product of two Hom-modules over `R`, with twist `twist ⊗ twist`. -/
instance instHomModuleTensorProduct : HomModule R (M ⊗[R] N) where
  twist := TensorProduct.congr (twist (R := R)) (twist (R := R))

@[simp]
theorem twist_tmul (m : M) (n : N) :
    twist (R := R) (m ⊗ₜ[R] n) = twist (R := R) m ⊗ₜ[R] twist (R := R) n := rfl

@[simp]
theorem twistInv_tmul (m : M) (n : N) :
    twistInv (R := R) (m ⊗ₜ[R] n) = twistInv (R := R) m ⊗ₜ[R] twistInv (R := R) n := rfl

end HomModuleTensor

section IsHomMapBasic

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N] [HomModule R N]

/-- An `R`-linear map `f : M →ₗ[R] N` is a Hom-linear map if it commutes with the structural
automorphisms: `f ∘ twist = twist ∘ f`. -/
def IsHomMap (f : M →ₗ[R] N) : Prop :=
  f.comp (twist (R := R) (M := M)).toLinearMap =
    (twist (R := R) (M := N)).toLinearMap.comp f

/-- Definitional characterization of `IsHomMap`. -/
theorem isHomMap_def (f : M →ₗ[R] N) :
    IsHomMap f ↔
      f.comp (twist (R := R) (M := M)).toLinearMap =
        (twist (R := R) (M := N)).toLinearMap.comp f :=
  Iff.rfl

/-- Elementwise characterization of Hom-linear maps. -/
theorem isHomMap_iff (f : M →ₗ[R] N) :
    IsHomMap f ↔ ∀ x : M, f (twist (R := R) x) = twist (R := R) (f x) := by
  rw [isHomMap_def, LinearMap.ext_iff]
  rfl

/-- Applying a Hom-linear map commutes with `twist`. -/
theorem IsHomMap.map_twist {f : M →ₗ[R] N} (hf : IsHomMap f) (x : M) :
    f (twist (R := R) x) = twist (R := R) (f x) :=
  (isHomMap_iff f).mp hf x

/-- A Hom-linear map commutes with the inverse structural automorphisms `twistInv`. -/
theorem isHomMap_twistInv {f : M →ₗ[R] N} (hf : IsHomMap f) :
    f.comp (twistInv (R := R) (M := M)).toLinearMap =
      (twistInv (R := R) (M := N)).toLinearMap.comp f := by
  ext x
  apply (twist (R := R) (M := N)).injective
  calc
    twist (R := R) (f (twistInv (R := R) x)) = f (twist (R := R) (twistInv (R := R) x)) :=
      (hf.map_twist _).symm
    _ = f x := by simp
    _ = twist (R := R) (twistInv (R := R) (f x)) := by simp

/-- Applying a Hom-linear map commutes with `twistInv`. -/
theorem IsHomMap.map_twistInv {f : M →ₗ[R] N} (hf : IsHomMap f) (x : M) :
    f (twistInv (R := R) x) = twistInv (R := R) (f x) :=
  DFunLike.congr_fun (isHomMap_twistInv hf) x

/-- The zero linear map is a Hom-linear map. -/
theorem isHomMap_zero : IsHomMap (0 : M →ₗ[R] N) := by
  rw [isHomMap_iff]; intro x; simp

/-- Sum of two Hom-linear maps is a Hom-linear map. -/
theorem IsHomMap.add {f g : M →ₗ[R] N} (hf : IsHomMap f) (hg : IsHomMap g) :
    IsHomMap (f + g) := by
  rw [isHomMap_iff]; intro x; simp [hf.map_twist, hg.map_twist]

/-- Negation of a Hom-linear map is a Hom-linear map. -/
theorem IsHomMap.neg {f : M →ₗ[R] N} (hf : IsHomMap f) : IsHomMap (-f) := by
  rw [isHomMap_iff]; intro x; simp [hf.map_twist]

/-- Difference of two Hom-linear maps is a Hom-linear map. -/
theorem IsHomMap.sub {f g : M →ₗ[R] N} (hf : IsHomMap f) (hg : IsHomMap g) :
    IsHomMap (f - g) := by
  rw [isHomMap_iff]; intro x; simp [hf.map_twist, hg.map_twist]

/-- Scalar multiple of a Hom-linear map is a Hom-linear map. -/
theorem IsHomMap.smul (r : R) {f : M →ₗ[R] N} (hf : IsHomMap f) : IsHomMap (r • f) := by
  rw [isHomMap_iff]; intro x; simp [hf.map_twist]

end IsHomMapBasic

section IsHomMapSelf

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [HomModule R M]

/-- The identity linear map is a Hom-linear map. -/
theorem isHomMap_id : IsHomMap (LinearMap.id : M →ₗ[R] M) := rfl

/-- The structural automorphism `twist` is a Hom-linear map. -/
theorem isHomMap_twist : IsHomMap (twist (R := R) (M := M)).toLinearMap := rfl

/-- The inverse structural automorphism `twistInv` is a Hom-linear map. -/
theorem isHomMap_twistInv_self : IsHomMap (twistInv (R := R) (M := M)).toLinearMap :=
  (isHomMap_iff _).mpr fun x ↦ by simp

end IsHomMapSelf

section IsHomMapComp

variable {R M N P : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N] [HomModule R N]
  [AddCommGroup P] [Module R P] [HomModule R P]

/-- Composition of Hom-linear maps is a Hom-linear map. -/
theorem IsHomMap.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hg : IsHomMap g) (hf : IsHomMap f) :
    IsHomMap (g.comp f) :=
  (isHomMap_iff _).mpr fun x ↦ by simp [hf.map_twist, hg.map_twist]

end IsHomMapComp

section IsHomMapTensor

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N] [HomModule R N]
  [AddCommGroup M'] [Module R M'] [HomModule R M']
  [AddCommGroup N'] [Module R N'] [HomModule R N']

/-- Tensor product of two Hom-linear maps is a Hom-linear map. -/
theorem IsHomMap.tensorMap {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} (hf : IsHomMap f) (hg : IsHomMap g) :
    IsHomMap (TensorProduct.map f g) := by
  rw [isHomMap_def]
  apply TensorProduct.ext'
  intro x y
  simp [hf.map_twist, hg.map_twist]

end IsHomMapTensor

/-- The twisted associator `(M ⊗[R] N) ⊗[R] P ≃ₗ[R] M ⊗[R] (N ⊗[R] P)` in the symmetric monoidal
category of Hom-modules, sending `(m ⊗ₜ n) ⊗ₜ p ↦ twist m ⊗ₜ (n ⊗ₜ twist.symm p)`. -/
def assoc (R M N P : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [HomModule R M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [HomModule R P] :
    (M ⊗[R] N) ⊗[R] P ≃ₗ[R] M ⊗[R] (N ⊗[R] P) :=
  (TensorProduct.congr (TensorProduct.congr (twist (R := R)) (LinearEquiv.refl R N))
      (twist (R := R)).symm).trans
    (TensorProduct.assoc R M N P)

section AssocSimp

variable {R M N P : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [HomModule R P]

@[simp]
theorem assoc_tmul (m : M) (n : N) (p : P) :
    assoc R M N P ((m ⊗ₜ[R] n) ⊗ₜ[R] p) =
      twist (R := R) m ⊗ₜ[R] (n ⊗ₜ[R] (twist (R := R)).symm p) :=
  rfl

@[simp]
theorem assoc_symm_tmul (m : M) (n : N) (p : P) :
    (assoc R M N P).symm (m ⊗ₜ[R] (n ⊗ₜ[R] p)) =
      ((twist (R := R)).symm m ⊗ₜ[R] n) ⊗ₜ[R] twist (R := R) p :=
  rfl

end AssocSimp

section AssocHomMap

variable {R M N P : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N] [HomModule R N]
  [AddCommGroup P] [Module R P] [HomModule R P]

/-- The twisted associator `assoc R M N P` is a Hom-linear map. -/
theorem isHomMap_assoc : IsHomMap (assoc R M N P).toLinearMap := by
  rw [isHomMap_def]
  apply TensorProduct.ext_threefold
  intro m n p
  simp

/-- The inverse twisted associator `(assoc R M N P).symm` is a Hom-linear map. -/
theorem isHomMap_assoc_symm : IsHomMap (assoc R M N P).symm.toLinearMap := by
  rw [isHomMap_def]
  apply TensorProduct.ext'
  intro m np
  induction np using TensorProduct.inductionOn with
  | tmul n p => simp
  | add a b ha hb =>
    simp only [TensorProduct.tmul_add, map_add] at ha hb ⊢
    rw [ha, hb]

end AssocHomMap

/-- A submodule `p : Submodule R M` is a Hom-submodule if it is invariant under both `twist` and
`twistInv`. -/
class IsHomSubmodule (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [HomModule R M] (p : Submodule R M) : Prop where
  /-- `p` is closed under `twist`. -/
  twist_mem' : ∀ ⦃x : M⦄, x ∈ p → twist (R := R) x ∈ p
  /-- `p` is closed under `twistInv`. -/
  twistInv_mem' : ∀ ⦃x : M⦄, x ∈ p → twistInv (R := R) x ∈ p

section IsHomSubmoduleBasic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [HomModule R M]

theorem isHomSubmodule_iff (p : Submodule R M) :
    IsHomSubmodule R p ↔ ∀ x : M, x ∈ p → twist (R := R) x ∈ p ∧ (twist (R := R)).symm x ∈ p :=
  ⟨fun hp _ hx ↦ ⟨hp.twist_mem' hx, hp.twistInv_mem' hx⟩,
    fun h ↦ ⟨fun _ hx ↦ (h _ hx).1, fun _ hx ↦ (h _ hx).2⟩⟩

/-- Closure of a Hom-submodule under `twist`. -/
theorem twist_mem {p : Submodule R M} [hp : IsHomSubmodule R p] {x : M} (hx : x ∈ p) :
    twist (R := R) x ∈ p :=
  hp.twist_mem' hx

/-- Closure of a Hom-submodule under `twistInv`. -/
theorem twistInv_mem {p : Submodule R M} [hp : IsHomSubmodule R p] {x : M} (hx : x ∈ p) :
    twistInv (R := R) x ∈ p :=
  hp.twistInv_mem' hx

/-- The zero submodule `⊥` is a Hom-submodule. -/
instance instIsHomSubmoduleBot : IsHomSubmodule R (⊥ : Submodule R M) where
  twist_mem' _ hx := by simp [(Submodule.mem_bot R).mp hx]
  twistInv_mem' _ hx := by simp [(Submodule.mem_bot R).mp hx]

/-- The full submodule `⊤` is a Hom-submodule. -/
instance instIsHomSubmoduleTop : IsHomSubmodule R (⊤ : Submodule R M) where
  twist_mem' _ _ := Submodule.mem_top
  twistInv_mem' _ _ := Submodule.mem_top

/-- Intersection of two Hom-submodules is a Hom-submodule. -/
instance instIsHomSubmoduleInf (p q : Submodule R M) [IsHomSubmodule R p] [IsHomSubmodule R q] :
    IsHomSubmodule R (p ⊓ q) where
  twist_mem' _ hx := ⟨twist_mem hx.1, twist_mem hx.2⟩
  twistInv_mem' _ hx := ⟨twistInv_mem hx.1, twistInv_mem hx.2⟩

/-- Sum of two Hom-submodules is a Hom-submodule. -/
instance instIsHomSubmoduleSup (p q : Submodule R M) [IsHomSubmodule R p] [IsHomSubmodule R q] :
    IsHomSubmodule R (p ⊔ q) where
  twist_mem' _ hx := by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (twist_mem ha) (twist_mem hb)
  twistInv_mem' _ hx := by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (twistInv_mem ha) (twistInv_mem hb)

/-- The restricted `R`-linear automorphism on a Hom-submodule `p`. -/
def HomModule.subtypeTwist {p : Submodule R M} (hp : IsHomSubmodule R p) : p ≃ₗ[R] p where
  toFun x := ⟨twist (R := R) (x : M), hp.twist_mem' x.property⟩
  invFun x := ⟨twistInv (R := R) (x : M), hp.twistInv_mem' x.property⟩
  left_inv x := Subtype.ext (twistInv_twist (R := R) (x : M))
  right_inv x := Subtype.ext (twist_twistInv (R := R) (x : M))
  map_add' x y := Subtype.ext (map_add (twist (R := R)) (x : M) (y : M))
  map_smul' r x := Subtype.ext (map_smul (twist (R := R)) r (x : M))

@[simp]
theorem HomModule.subtypeTwist_apply {p : Submodule R M} (hp : IsHomSubmodule R p) (x : p) :
    (HomModule.subtypeTwist hp x : M) = twist (R := R) (x : M) :=
  rfl

@[simp]
theorem HomModule.subtypeTwist_symm_apply {p : Submodule R M} (hp : IsHomSubmodule R p) (x : p) :
    ((HomModule.subtypeTwist hp).symm x : M) = twistInv (R := R) (x : M) :=
  rfl

/-- Canonical `HomModule` structure on a Hom-submodule `p`. -/
instance instHomModuleSubtype (p : Submodule R M) [hp : IsHomSubmodule R p] : HomModule R p where
  twist := HomModule.subtypeTwist hp

@[simp]
theorem twist_coe_subtype {p : Submodule R M} [IsHomSubmodule R p] (x : p) :
    ((twist (R := R) (M := p) x : p) : M) = twist (R := R) (M := M) (x : M) :=
  rfl

@[simp]
theorem twistInv_coe_subtype {p : Submodule R M} [IsHomSubmodule R p] (x : p) :
    ((twistInv (R := R) (M := p) x : p) : M) = twistInv (R := R) (M := M) (x : M) :=
  rfl

/-- The inclusion of a Hom-submodule is a Hom-linear map. -/
theorem isHomMap_subtype (p : Submodule R M) [IsHomSubmodule R p] : IsHomMap p.subtype :=
  (isHomMap_iff _).mpr fun _ ↦ rfl

/-- The induced `R`-linear automorphism on the quotient `M ⧸ p` by a Hom-submodule `p`. -/
def HomModule.quotientTwist {p : Submodule R M} (hp : IsHomSubmodule R p) :
    (M ⧸ p) ≃ₗ[R] (M ⧸ p) :=
  LinearEquiv.ofLinearMap
    (p.mapQ p (twist (R := R)).toLinearMap fun _ hx ↦ hp.twist_mem' hx)
    (p.mapQ p (twistInv (R := R)).toLinearMap fun _ hx ↦ hp.twistInv_mem' hx)
    (by ext x; simp)
    (by ext x; simp)

@[simp]
theorem HomModule.quotientTwist_mk {p : Submodule R M} (hp : IsHomSubmodule R p) (x : M) :
    HomModule.quotientTwist hp (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (twist (R := R) x) :=
  rfl

@[simp]
theorem HomModule.quotientTwist_symm_mk {p : Submodule R M} (hp : IsHomSubmodule R p) (x : M) :
    (HomModule.quotientTwist hp).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (twistInv (R := R) x) :=
  rfl

/-- Canonical `HomModule` structure on the quotient `M ⧸ p` by a Hom-submodule `p`. -/
instance instHomModuleQuotient (p : Submodule R M) [hp : IsHomSubmodule R p] :
    HomModule R (M ⧸ p) where
  twist := HomModule.quotientTwist hp

@[simp]
theorem twist_quotient_mk {p : Submodule R M} [IsHomSubmodule R p] (x : M) :
    twist (R := R) (Submodule.Quotient.mk (p := p) x) =
      Submodule.Quotient.mk (twist (R := R) x) :=
  rfl

@[simp]
theorem twistInv_quotient_mk {p : Submodule R M} [IsHomSubmodule R p] (x : M) :
    twistInv (R := R) (Submodule.Quotient.mk (p := p) x) =
      Submodule.Quotient.mk (twistInv (R := R) x) :=
  rfl

/-- The canonical quotient projection `p.mkQ : M →ₗ[R] M ⧸ p` is a Hom-linear map. -/
theorem isHomMap_mkQ (p : Submodule R M) [IsHomSubmodule R p] : IsHomMap p.mkQ :=
  (isHomMap_iff _).mpr fun _ ↦ rfl

end IsHomSubmoduleBasic

section IsHomSubmoduleMap

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [HomModule R M]
  [AddCommGroup N] [Module R N] [HomModule R N]

/-- The kernel of a Hom-linear map is a Hom-submodule. -/
theorem isHomSubmodule_ker {f : M →ₗ[R] N} (hf : IsHomMap f) :
    IsHomSubmodule R (LinearMap.ker f) where
  twist_mem' _ hx := by
    rw [LinearMap.mem_ker, hf.map_twist, LinearMap.mem_ker.mp hx, map_zero]
  twistInv_mem' _ hx := by
    rw [LinearMap.mem_ker, hf.map_twistInv, LinearMap.mem_ker.mp hx, map_zero]

/-- The range of a Hom-linear map is a Hom-submodule. -/
theorem isHomSubmodule_range {f : M →ₗ[R] N} (hf : IsHomMap f) :
    IsHomSubmodule R (LinearMap.range f) where
  twist_mem' _ := by
    rintro ⟨x, rfl⟩
    exact ⟨twist (R := R) x, hf.map_twist x⟩
  twistInv_mem' _ := by
    rintro ⟨x, rfl⟩
    exact ⟨twistInv (R := R) x, hf.map_twistInv x⟩

end IsHomSubmoduleMap

/-! ### 2. Monoidal Hom-algebras, Hom-ideals, and quotients -/

/-- A monoidal Hom-algebra over `R` is a Hom-module `(A, α)` equipped with an `R`-bilinear
multiplication `mul` and unit `one` forming a monoid object in the monoidal category of
Hom-modules. -/
class MonoidalHomAlgebra (R : Type*) [CommRing R] (A : Type*) [AddCommGroup A] [Module R A]
    extends HomModule R A where
  /-- The Hom-multiplication map `A ⊗[R] A →ₗ[R] A`. -/
  mul : A ⊗[R] A →ₗ[R] A
  /-- The Hom-unit element of `A`. -/
  one : A
  /-- Compatibility of `mul` with `twist`. -/
  mul_twist : ∀ a b : A,
    mul (twist a ⊗ₜ[R] twist b) = twist (mul (a ⊗ₜ[R] b))
  /-- Invariance of `one` under `twist`. -/
  twist_one : twist one = one
  /-- Hom-associativity: `(twist a) * (b * c) = (a * b) * (twist c)`. -/
  hom_assoc : ∀ a b c : A,
    mul (twist a ⊗ₜ[R] mul (b ⊗ₜ[R] c)) = mul (mul (a ⊗ₜ[R] b) ⊗ₜ[R] twist c)
  /-- Left Hom-unitality: `one * a = twist a`. -/
  one_mul : ∀ a : A, mul (one ⊗ₜ[R] a) = twist a
  /-- Right Hom-unitality: `a * one = twist a`. -/
  mul_one : ∀ a : A, mul (a ⊗ₜ[R] one) = twist a

export MonoidalHomAlgebra (mul one)

/-- Elementwise Hom-multiplication `hmul R a b = mul (a ⊗ₜ[R] b)` on a monoidal Hom-algebra. -/
def hmul (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] (a b : A) : A :=
  MonoidalHomAlgebra.mul (R := R) (a ⊗ₜ[R] b)

section MonoidalHomAlgebraSingle

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Definitional unfolding of `hmul`. -/
theorem hmul_def (a b : A) : hmul R a b = mul (R := R) (a ⊗ₜ[R] b) := rfl

@[simp]
theorem hmul_zero (a : A) : hmul R a 0 = 0 := by simp [hmul_def]

@[simp]
theorem zero_hmul (a : A) : hmul R 0 a = 0 := by simp [hmul_def]

@[simp]
theorem hmul_add (a b c : A) : hmul R a (b + c) = hmul R a b + hmul R a c := by
  simp [hmul_def, TensorProduct.tmul_add]

@[simp]
theorem add_hmul (a b c : A) : hmul R (a + b) c = hmul R a c + hmul R b c := by
  simp [hmul_def, TensorProduct.add_tmul]

@[simp]
theorem hmul_neg (a b : A) : hmul R a (-b) = -hmul R a b := by
  simp [hmul_def, TensorProduct.tmul_neg]

@[simp]
theorem neg_hmul (a b : A) : hmul R (-a) b = -hmul R a b := by
  simp [hmul_def, TensorProduct.neg_tmul]

@[simp]
theorem hmul_sub (a b c : A) : hmul R a (b - c) = hmul R a b - hmul R a c := by
  simp [hmul_def, TensorProduct.tmul_sub]

@[simp]
theorem sub_hmul (a b c : A) : hmul R (a - b) c = hmul R a c - hmul R b c := by
  simp [hmul_def, TensorProduct.sub_tmul]

@[simp]
theorem hmul_smul (r : R) (a b : A) : hmul R a (r • b) = r • hmul R a b := by
  simp [hmul_def, TensorProduct.tmul_smul]

@[simp]
theorem smul_hmul (r : R) (a b : A) : hmul R (r • a) b = r • hmul R a b := by
  simp [hmul_def, TensorProduct.smul_tmul]

@[simp]
theorem hmul_twist (a b : A) :
    hmul R (twist (R := R) a) (twist (R := R) b) = twist (R := R) (hmul R a b) :=
  MonoidalHomAlgebra.mul_twist (R := R) a b

@[simp]
theorem hmul_twistInv (a b : A) :
    hmul R (twistInv (R := R) a) (twistInv (R := R) b) = twistInv (R := R) (hmul R a b) := by
  apply (twist (R := R) (M := A)).injective
  rw [← hmul_twist]
  simp

/-- The multiplication map `mul : A ⊗[R] A →ₗ[R] A` is a Hom-linear map. -/
theorem isHomMap_mul : IsHomMap (mul (R := R) (A := A)) := by
  rw [isHomMap_def]
  apply TensorProduct.ext'
  intro a b
  simpa using MonoidalHomAlgebra.mul_twist (R := R) a b

/-- `mul` commutes with `twistInv ⊗ twistInv`. -/
theorem mul_twistInv :
    (mul (R := R) (A := A)).comp
        (TensorProduct.map (twistInv (R := R)).toLinearMap (twistInv (R := R)).toLinearMap) =
      (twistInv (R := R)).toLinearMap.comp (mul (R := R) (A := A)) :=
  isHomMap_twistInv isHomMap_mul

@[simp]
theorem twist_one : twist (R := R) (one (R := R) (A := A)) = one (R := R) :=
  MonoidalHomAlgebra.twist_one (R := R)

@[simp]
theorem twistInv_one : twistInv (R := R) (one (R := R) (A := A)) = one (R := R) := by
  apply (twist (R := R) (M := A)).injective
  simp

@[simp]
theorem one_hmul (a : A) : hmul R (one (R := R)) a = twist (R := R) a :=
  MonoidalHomAlgebra.one_mul (R := R) a

@[simp]
theorem hmul_one (a : A) : hmul R a (one (R := R)) = twist (R := R) a :=
  MonoidalHomAlgebra.mul_one (R := R) a

/-- Left unitality against `twistInv`: `one * twistInv a = a`. -/
theorem one_hmul_twistInv (a : A) : hmul R (one (R := R)) (twistInv (R := R) a) = a := by
  simp

/-- Right unitality against `twistInv`: `twistInv a * one = a`. -/
theorem twistInv_hmul_one (a : A) : hmul R (twistInv (R := R) a) (one (R := R)) = a := by
  simp

/-- Hom-associativity written with `hmul`:
`hmul R (twist a) (hmul R b c) = hmul R (hmul R a b) (twist c)`. -/
theorem hom_assoc (a b c : A) :
    hmul R (twist (R := R) a) (hmul R b c) = hmul R (hmul R a b) (twist (R := R) c) :=
  MonoidalHomAlgebra.hom_assoc (R := R) a b c

/-- Left-shifted Hom-associativity: `(a * b) * c = twist a * (b * twistInv c)`. -/
theorem hom_assoc_left (a b c : A) :
    hmul R (hmul R a b) c = hmul R (twist (R := R) a) (hmul R b (twistInv (R := R) c)) := by
  simpa using (hom_assoc (R := R) a b (twistInv (R := R) c)).symm

/-- Right-shifted Hom-associativity: `a * (b * c) = (twistInv a * b) * twist c`. -/
theorem hom_assoc_right (a b c : A) :
    hmul R a (hmul R b c) = hmul R (hmul R (twistInv (R := R) a) b) (twist (R := R) c) := by
  simpa using hom_assoc (R := R) (twistInv (R := R) a) b c

/-- Uniqueness of two-sided Hom-inverses in any monoidal Hom-algebra. -/
theorem eq_of_hmul_eq_one {p f g : A}
    (hpf : hmul R p f = one (R := R)) (hfg : hmul R f g = one (R := R)) : p = g := by
  apply (twist (R := R) (M := A)).injective
  apply (twist (R := R) (M := A)).injective
  calc
    twist (R := R) (twist (R := R) p) = hmul R (twist (R := R) p) (one (R := R)) := by simp
    _ = hmul R (twist (R := R) p) (hmul R f g) := by rw [hfg]
    _ = hmul R (hmul R p f) (twist (R := R) g) := hom_assoc p f g
    _ = hmul R (one (R := R)) (twist (R := R) g) := by rw [hpf]
    _ = twist (R := R) (twist (R := R) g) := by simp

end MonoidalHomAlgebraSingle

section MonoidalHomAlgebraBase

variable {R : Type*} [CommRing R]

/-- The base ring `R` as a monoidal Hom-algebra with standard multiplication and `one = 1`. -/
instance instMonoidalHomAlgebraBase : MonoidalHomAlgebra R R where
  mul := (TensorProduct.lid R R).toLinearMap
  one := 1
  mul_twist _ _ := by simp
  twist_one := rfl
  hom_assoc a b c := by simp [mul_assoc]
  one_mul a := by simp
  mul_one a := by simp

@[simp]
theorem hmul_base (r s : R) : hmul R r s = r * s :=
  smul_eq_mul r s

@[simp]
theorem one_base : (one (R := R) (A := R)) = 1 := rfl

end MonoidalHomAlgebraBase

section MonoidalHomAlgebraTensor

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]

/-- Tensor product of two monoidal Hom-algebras `(A, α)` and `(B, β)`. -/
instance instMonoidalHomAlgebraTensorProduct : MonoidalHomAlgebra R (A ⊗[R] B) where
  mul := (TensorProduct.map (mul (R := R)) (mul (R := R))).comp
    (TensorProduct.tensorTensorTensorComm R A B A B).toLinearMap
  one := (one (R := R) (A := A)) ⊗ₜ[R] (one (R := R) (A := B))
  mul_twist x y := by
    let f := (TensorProduct.map (mul (R := R) (A := A)) (mul (R := R) (A := B))).comp
      (TensorProduct.tensorTensorTensorComm R A B A B).toLinearMap
    change f (twist (R := R) x ⊗ₜ[R] twist (R := R) y) = twist (R := R) (f (x ⊗ₜ[R] y))
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        change (mul (twist (R := R) a₁ ⊗ₜ[R] twist (R := R) a₂)) ⊗ₜ[R]
            (mul (twist (R := R) b₁ ⊗ₜ[R] twist (R := R) b₂)) =
          twist (R := R) (mul (a₁ ⊗ₜ[R] a₂)) ⊗ₜ[R] twist (R := R) (mul (b₁ ⊗ₜ[R] b₂))
        rw [MonoidalHomAlgebra.mul_twist (R := R), MonoidalHomAlgebra.mul_twist (R := R)]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add,
          hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
        hx₁, hx₂]
  twist_one := by simp
  hom_assoc x y z := by
    let f := (TensorProduct.map (mul (R := R) (A := A)) (mul (R := R) (A := B))).comp
      (TensorProduct.tensorTensorTensorComm R A B A B).toLinearMap
    change f (twist (R := R) x ⊗ₜ[R] f (y ⊗ₜ[R] z)) = f (f (x ⊗ₜ[R] y) ⊗ₜ[R] twist (R := R) z)
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
        induction z using TensorProduct.inductionOn with
        | tmul a₃ b₃ =>
          change mul (twist (R := R) a₁ ⊗ₜ[R] mul (a₂ ⊗ₜ[R] a₃)) ⊗ₜ[R]
              mul (twist (R := R) b₁ ⊗ₜ[R] mul (b₂ ⊗ₜ[R] b₃)) =
            mul (mul (a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] twist (R := R) a₃) ⊗ₜ[R]
              mul (mul (b₁ ⊗ₜ[R] b₂) ⊗ₜ[R] twist (R := R) b₃)
          rw [MonoidalHomAlgebra.hom_assoc (R := R), MonoidalHomAlgebra.hom_assoc (R := R)]
        | add z₁ z₂ hz₁ hz₂ =>
          rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add,
            TensorProduct.tmul_add, map_add, hz₁, hz₂]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, map_add,
          TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add,
        TensorProduct.add_tmul, map_add, hx₁, hx₂]
  one_mul x := by
    let f := (TensorProduct.map (mul (R := R) (A := A)) (mul (R := R) (A := B))).comp
      (TensorProduct.tensorTensorTensorComm R A B A B).toLinearMap
    change f (((one (R := R) (A := A)) ⊗ₜ[R] (one (R := R) (A := B))) ⊗ₜ[R] x) = twist (R := R) x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change mul ((one (R := R)) ⊗ₜ[R] a) ⊗ₜ[R] mul ((one (R := R)) ⊗ₜ[R] b) =
        twist (R := R) a ⊗ₜ[R] twist (R := R) b
      rw [MonoidalHomAlgebra.one_mul (R := R), MonoidalHomAlgebra.one_mul (R := R)]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx₁, hx₂]
  mul_one x := by
    let f := (TensorProduct.map (mul (R := R) (A := A)) (mul (R := R) (A := B))).comp
      (TensorProduct.tensorTensorTensorComm R A B A B).toLinearMap
    change f (x ⊗ₜ[R] ((one (R := R) (A := A)) ⊗ₜ[R] (one (R := R) (A := B)))) = twist (R := R) x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change mul (a ⊗ₜ[R] (one (R := R))) ⊗ₜ[R] mul (b ⊗ₜ[R] (one (R := R))) =
        twist (R := R) a ⊗ₜ[R] twist (R := R) b
      rw [MonoidalHomAlgebra.mul_one (R := R), MonoidalHomAlgebra.mul_one (R := R)]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]

@[simp]
theorem hmul_tmul (a a' : A) (b b' : B) :
    hmul R (a ⊗ₜ[R] b) (a' ⊗ₜ[R] b') = hmul R a a' ⊗ₜ[R] hmul R b b' :=
  rfl

@[simp]
theorem one_tensorProduct :
    (one (R := R) (A := A ⊗[R] B)) = (one (R := R) (A := A)) ⊗ₜ[R] (one (R := R) (A := B)) :=
  rfl

end MonoidalHomAlgebraTensor

/-- A right Hom-ideal of a monoidal Hom-algebra `A` is a Hom-submodule closed under right
multiplication by elements of `A`. -/
class IsRightHomIdeal (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] (I : Submodule R A) : Prop extends IsHomSubmodule R I where
  /-- Closure under right multiplication by elements of `A`. -/
  hmul_mem_right' : ∀ ⦃a : A⦄, a ∈ I → ∀ b : A, hmul R a b ∈ I

/-- A left Hom-ideal of a monoidal Hom-algebra `A` is a Hom-submodule closed under left
multiplication by elements of `A`. -/
class IsLeftHomIdeal (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] (I : Submodule R A) : Prop extends IsHomSubmodule R I where
  /-- Closure under left multiplication by elements of `A`. -/
  hmul_mem_left' : ∀ a : A, ∀ ⦃b : A⦄, b ∈ I → hmul R a b ∈ I

/-- A two-sided Hom-ideal of a monoidal Hom-algebra `A` is a Hom-submodule that is both a left
and a right Hom-ideal. -/
class IsTwoSidedHomIdeal (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    [MonoidalHomAlgebra R A] (I : Submodule R A) : Prop extends
      IsLeftHomIdeal R I, IsRightHomIdeal R I

section HomIdeals

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

theorem isRightHomIdeal_iff (I : Submodule R A) :
    IsRightHomIdeal R I ↔ IsHomSubmodule R I ∧ ∀ a ∈ I, ∀ b : A, hmul R a b ∈ I :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun _ ha b ↦ h.hmul_mem_right' ha b⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomSubmodule := h₁, hmul_mem_right' := fun _ ha b ↦ h₂ _ ha b }⟩

theorem isLeftHomIdeal_iff (I : Submodule R A) :
    IsLeftHomIdeal R I ↔ IsHomSubmodule R I ∧ ∀ a : A, ∀ b ∈ I, hmul R a b ∈ I :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun a _ hb ↦ h.hmul_mem_left' a hb⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomSubmodule := h₁, hmul_mem_left' := fun a _ hb ↦ h₂ a _ hb }⟩

theorem isTwoSidedHomIdeal_iff (I : Submodule R A) :
    IsTwoSidedHomIdeal R I ↔
      IsHomSubmodule R I ∧ (∀ a ∈ I, ∀ b : A, hmul R a b ∈ I) ∧
        (∀ a : A, ∀ b ∈ I, hmul R a b ∈ I) :=
  ⟨fun h ↦ ⟨h.toIsHomSubmodule, fun _ ha b ↦ h.hmul_mem_right' ha b,
      fun a _ hb ↦ h.hmul_mem_left' a hb⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦
      { toIsHomSubmodule := h₁
        hmul_mem_right' := fun _ ha b ↦ h₂ _ ha b
        hmul_mem_left' := fun a _ hb ↦ h₃ a _ hb }⟩

/-- Closure of a right Hom-ideal under right Hom-multiplication. -/
theorem hmul_mem_right {I : Submodule R A} [hI : IsRightHomIdeal R I]
    {a : A} (ha : a ∈ I) (b : A) : hmul R a b ∈ I :=
  hI.hmul_mem_right' ha b

/-- Closure of a left Hom-ideal under left Hom-multiplication. -/
theorem hmul_mem_left {I : Submodule R A} [hI : IsLeftHomIdeal R I]
    (a : A) {b : A} (hb : b ∈ I) : hmul R a b ∈ I :=
  hI.hmul_mem_left' a hb

/-- Quotient monoidal Hom-algebra structure on `A ⧸ I` for a two-sided Hom-ideal `I`. -/
instance instMonoidalHomAlgebraQuotient (I : Submodule R A) [IsTwoSidedHomIdeal R I] :
    MonoidalHomAlgebra R (A ⧸ I) where
  mul := TensorProduct.lift <| I.liftQ
    { toFun := fun a ↦ I.liftQ (I.mkQ.comp ((TensorProduct.curry (mul (R := R))) a))
        fun b hb ↦ by simpa [hmul_def] using hmul_mem_left a hb
      map_add' := fun a₁ a₂ ↦ by ext b; simp
      map_smul' := fun r a ↦ by ext b; simp }
    fun a ha ↦ by
      ext b
      simpa [hmul_def] using hmul_mem_right ha b
  one := Submodule.Quotient.mk (one (R := R) (A := A))
  mul_twist x y := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    change Submodule.Quotient.mk (hmul R (twist (R := R) a) (twist (R := R) b)) =
      Submodule.Quotient.mk (twist (R := R) (hmul R a b))
    rw [hmul_twist]
  twist_one := by
    change Submodule.Quotient.mk (twist (R := R) (one (R := R) (A := A))) = _
    rw [twist_one]
  hom_assoc x y z := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    induction z using Submodule.Quotient.induction_on with | _ c =>
    change Submodule.Quotient.mk (hmul R (twist (R := R) a) (hmul R b c)) =
      Submodule.Quotient.mk (hmul R (hmul R a b) (twist (R := R) c))
    rw [hom_assoc]
  one_mul x := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    change Submodule.Quotient.mk (hmul R (one (R := R)) a) =
      Submodule.Quotient.mk (twist (R := R) a)
    rw [one_hmul]
  mul_one x := by
    induction x using Submodule.Quotient.induction_on with | _ a =>
    change Submodule.Quotient.mk (hmul R a (one (R := R))) =
      Submodule.Quotient.mk (twist (R := R) a)
    rw [hmul_one]

@[simp]
theorem hmul_mk (I : Submodule R A) [IsTwoSidedHomIdeal R I] (a b : A) :
    hmul R (Submodule.Quotient.mk (p := I) a) (Submodule.Quotient.mk (p := I) b) =
      Submodule.Quotient.mk (hmul R a b) :=
  rfl

@[simp]
theorem one_mk (I : Submodule R A) [IsTwoSidedHomIdeal R I] :
    (one (R := R) (A := A ⧸ I)) = Submodule.Quotient.mk (one (R := R) (A := A)) :=
  rfl

end HomIdeals

section HomIdealsKer

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
  [AddCommGroup B] [Module R B] [MonoidalHomAlgebra R B]

/-- The kernel of an `R`-linear map preserving `twist` and `hmul` is a two-sided Hom-ideal. -/
theorem isTwoSidedHomIdeal_ker (f : A →ₗ[R] B) (hf : IsHomMap f)
    (hmul_map : ∀ a b : A, f (hmul R a b) = hmul R (f a) (f b)) :
    IsTwoSidedHomIdeal R (LinearMap.ker f) where
  toIsHomSubmodule := isHomSubmodule_ker hf
  hmul_mem_right' a ha b := by
    rw [LinearMap.mem_ker, hmul_map, LinearMap.mem_ker.mp ha, zero_hmul]
  hmul_mem_left' a b hb := by
    rw [LinearMap.mem_ker, hmul_map, LinearMap.mem_ker.mp hb, hmul_zero]

end HomIdealsKer

/-- Left unit constraint `R ⊗[R] M ≃ₗ[R] M` in the monoidal category of Hom-modules,
sending `r ⊗ₜ m ↦ r • twist m`. -/
def HomModule.lid (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [HomModule R M] :
    R ⊗[R] M ≃ₗ[R] M :=
  (TensorProduct.lid R M).trans (twist (R := R))

/-- Right unit constraint `M ⊗[R] R ≃ₗ[R] M` in the monoidal category of Hom-modules,
sending `m ⊗ₜ r ↦ r • twist m`. -/
def HomModule.rid (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [HomModule R M] :
    M ⊗[R] R ≃ₗ[R] M :=
  (TensorProduct.rid R M).trans (twist (R := R))

section Unitors

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [HomModule R M]

@[simp]
theorem HomModule.lid_tmul (r : R) (m : M) :
    HomModule.lid R M (r ⊗ₜ[R] m) = r • twist (R := R) m := by
  simp [HomModule.lid]

@[simp]
theorem HomModule.rid_tmul (m : M) (r : R) :
    HomModule.rid R M (m ⊗ₜ[R] r) = r • twist (R := R) m := by
  simp [HomModule.rid]

end Unitors

end MonoidalHom
