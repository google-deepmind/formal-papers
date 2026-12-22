module

public import PaperLib.Algebra.Algebra.OuterAut
public import TauCeti.RingTheory.Semisimple.CentralCharacter

import TauCeti.RingTheory.Semisimple.MatrixDivisionRing

/-!
# Scalar Restriction, Automorphism Twists, and Outer Automorphism Invariance

This module develops functorial scalar restriction of algebra representations along `k`-algebra
homomorphisms, automorphism twists, explicit inner untwisting, outer automorphism descent to
`TauCeti.OuterAlgAut`, and equivariance of central actions and central characters:

1. **Twisted / restricted module carrier (`Algebra.TwistModule`)**: for `f : A →ₐ[k] B` and `M`,
   `TwistModule f M` is a type synonym inheriting the additive, `k`-module, finiteness, and freeness
   instances of `M`, equipped with the left `A`-action `a • of f M m = of f M (f a • m)`, compatible
   `(k, A)`-scalar tower, functorial map restriction `TwistModule.map`, and `TwistModule.congr`.
2. **Coherence, surjective submodule/endomorphism transport, and automorphism twists**: constructs
   `TwistModule.idEquiv`, `TwistModule.compEquiv`, `TwistModule.homCongr`, and submodule pullback
   `TwistModule.comapSubmodule`; when `f` is surjective, establishes
   `TwistModule.submoduleOrderIsoOfSurjective`, `TwistModule.linearMapEquivOfSurjective`,
   `TwistModule.endAlgEquivOfSurjective`, and equivalences for simplicity, semisimplicity, and
   scalar-endomorphism surjectivity; then specializes unconditionally to `φ, ψ : A ≃ₐ[k] A`.
3. **Inner untwisting, `OuterAlgAut` descent, and central characters**: constructs
   `TwistModule.conjAlgAutEquiv` (`m ↦ u⁻¹ • m`), coset conjugation `TwistModule.equivOfConj`,
   outer-class invariance `TwistModule.nonempty_linearEquiv_of_outerAlgAutMk_eq`, and
   `Algebra.IsOuterTwisted` on `TauCeti.OuterAlgAut k A`; proves center-action equivariance
   `TwistModule.endAlgEquiv_centerToEnd`, split scalar transport
   `TwistModule.smul_of_eq_of_centerCongr_smul_eq`, and central character equivariance and outer
   invariance (`TwistModule.centralCharacter_eq`,
   `TwistModule.centralCharacter_eq_of_outerAlgAutMk_eq`).
4. **Separation of inner vs. outer twists**: exhibits simple coordinate-projection modules over
   `k × k` moved non-isomorphically by `AlgEquiv.prodComm` (with distinct central characters at
   `(1, 0)`), contrasted with `Matrix (Fin 2) (Fin 2) k` (and `ℚ`), where nontrivial inner
   automorphisms twist the simple column module `Fin 2 → k` to an isomorphic module.

## Main declarations

- `Algebra.TwistModule`, `Algebra.TwistModule.of`, `Algebra.TwistModule.smul_of`,
  `Algebra.TwistModule.symm_smul`, `Algebra.TwistModule.ext`,
  `Algebra.TwistModule.map`, `Algebra.TwistModule.congr`.
- `Algebra.TwistModule.idEquiv`, `Algebra.TwistModule.compEquiv`, `Algebra.TwistModule.homCongr`,
  `Algebra.TwistModule.comapSubmodule`, `Algebra.TwistModule.submoduleOrderIsoOfSurjective`,
  `Algebra.TwistModule.linearMapEquivOfSurjective`, `Algebra.TwistModule.endAlgEquivOfSurjective`,
  `Algebra.TwistModule.isSimpleModule_iff_of_surjective`,
  `Algebra.TwistModule.isSemisimpleModule_iff_of_surjective`,
  `Algebra.TwistModule.algebraMap_end_surjective_iff_of_surjective`.
- `Algebra.TwistModule.mulEquiv`, `Algebra.TwistModule.symmTwistEquiv`,
  `Algebra.TwistModule.twistSymmEquiv`, `Algebra.TwistModule.endAlgEquiv`,
  `Algebra.TwistModule.isSimpleModule_iff`, `Algebra.TwistModule.isSemisimpleModule_iff`,
  `Algebra.TwistModule.algebraMap_end_surjective_iff`.
- `Algebra.TwistModule.conjAlgAutEquiv`, `Algebra.TwistModule.equivOfConj`,
  `Algebra.TwistModule.nonempty_linearEquiv_of_outerAlgAutMk_eq`, `Algebra.IsOuterTwisted`,
  `Algebra.isOuterTwisted_mk_iff`, `Algebra.isOuterTwisted_one_iff`, `Algebra.IsOuterTwisted.refl`,
  `Algebra.IsOuterTwisted.symm`, `Algebra.IsOuterTwisted.mul`, `Algebra.isOuterTwisted_congr`,
  `Algebra.TwistModule.endAlgEquiv_centerToEnd`,
  `Algebra.TwistModule.smul_of_eq_of_centerCongr_smul_eq`,
  `Algebra.TwistModule.centralCharacter_eq`,
  `Algebra.TwistModule.centralCharacter_eq_of_outerAlgAutMk_eq`.
- `Algebra.TwistModule.prodCommTwistFstEquivSnd`, `Algebra.TwistModule.isEmpty_snd_linearEquiv_fst`,
  `Algebra.TwistModule.isEmpty_prodCommTwistFst_linearEquiv_fst`,
  `Algebra.TwistModule.fstIdempotentCenter`,
  `Algebra.TwistModule.centralCharacter_fst_fstIdempotentCenter`,
  `Algebra.TwistModule.centralCharacter_prodCommTwistFst_fstIdempotentCenter`,
  `Algebra.TwistModule.exists_nontrivial_innerAlgAut_twist_equiv_matrix`,
  `Algebra.TwistModule.exists_innerAlgAut_twist_equiv_matrix_rat`,
  `Algebra.isOuterTwisted_prodComm_fst_snd_and_not_self_rat`.

## References

* Shigeru Kuroda, Tran Giang Nam, *Anick type automorphisms and new irreducible representations
  of Leavitt path algebras*, arXiv:2103.00698 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Algebra

/-! ### 1. Twisted / restricted algebra module carrier and functoriality -/

/-- For `f : A →ₐ[k] B`, `Algebra.TwistModule f M` is a type synonym for `M` equipped with the left
`A`-module action `a • m := f a • m` pulled back along `f`, retaining the additive and `k`-module
structures of `M` without introducing competing `Module A M` instances on `M`. -/
@[expose] def TwistModule {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] (_f : A →ₐ[k] B) (M : Type*) : Type _ := M

namespace TwistModule

section Carrier

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
variable (f : A →ₐ[k] B) (M : Type*)

/-- `TwistModule f M` inherits the `AddCommMonoid` structure of `M`. -/
instance instAddCommMonoid [AddCommMonoid M] : AddCommMonoid (TwistModule f M) :=
  inferInstanceAs (AddCommMonoid M)

/-- `TwistModule f M` inherits the `AddCommGroup` structure of `M` when `M` is an additive group. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (TwistModule f M) :=
  inferInstanceAs (AddCommGroup M)

/-- `TwistModule f M` inherits `Subsingleton` from `M`. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (TwistModule f M) :=
  inferInstanceAs (Subsingleton M)

/-- `TwistModule f M` inherits `Nontrivial` from `M`. -/
instance instNontrivial [Nontrivial M] : Nontrivial (TwistModule f M) :=
  inferInstanceAs (Nontrivial M)

section ModuleK

variable [AddCommMonoid M] [Module k M]

/-- `TwistModule f M` carries the same base `k`-module structure as `M`. -/
instance instModule : Module k (TwistModule f M) := inferInstanceAs (Module k M)

/-- `TwistModule f M` inherits `Module.Finite k` (hence `FiniteDimensional k` over a field). -/
instance instFinite [Module.Finite k M] : Module.Finite k (TwistModule f M) :=
  inferInstanceAs (Module.Finite k M)

/-- `TwistModule f M` inherits `Module.Free k` from `M`. -/
instance instFree [Module.Free k M] : Module.Free k (TwistModule f M) :=
  inferInstanceAs (Module.Free k M)

/-- Canonical `k`-linear equivalence `M ≃ₗ[k] TwistModule f M` identifying `M` with the underlying
`k`-module of its restriction along `f`. -/
def of : M ≃ₗ[k] TwistModule f M := LinearEquiv.refl k M

/-- Explicit characterization of `TwistModule.of` as `LinearEquiv.refl k M`. -/
theorem of_def : of f M = LinearEquiv.refl k M := (rfl)

/-- Left inverse identity for `TwistModule.of`: `(of f M).symm (of f M m) = m`. -/
@[grind =] theorem of_symm_apply (m : M) : (of f M).symm (of f M m) = m :=
  (of f M).symm_apply_apply m

/-- Right inverse identity for `TwistModule.of`: `of f M ((of f M).symm x) = x`. -/
@[grind =] theorem symm_of_apply (x : TwistModule f M) : of f M ((of f M).symm x) = x :=
  (of f M).apply_symm_apply x

/-- Two elements of `TwistModule f M` agree when their images under `(of f M).symm` agree. -/
@[ext] theorem ext {x y : TwistModule f M} (h : (of f M).symm x = (of f M).symm y) : x = y :=
  (of f M).symm.injective h

end ModuleK

section ModuleA

variable [AddCommMonoid M] [Module B M]

/-- Left `A`-module structure on `TwistModule f M` pulled back along `f : A →ₐ[k] B`. -/
instance instModule_1 : Module A (TwistModule f M) := Module.compHom M f.toRingHom

section Action

variable [Module k M]

/-- Defining equation of the restricted `A`-action on `TwistModule f M`. -/
@[simp, grind =] theorem smul_of (a : A) (m : M) : a • of f M m = of f M (f a • m) := (rfl)

/-- Unwrapping `(of f M).symm` intertwines scalar multiplication by `a : A` with `f a : B`. -/
@[simp, grind =] theorem symm_smul (a : A) (x : TwistModule f M) :
    (of f M).symm (a • x) = f a • (of f M).symm x := by
  rw [← symm_of_apply f M x, smul_of, of_symm_apply, of_symm_apply]

/-- When `(k, B, M)` forms a scalar tower, `TwistModule f M` forms a `(k, A)`-scalar tower. -/
instance instIsScalarTower [IsScalarTower k B M] : IsScalarTower k A (TwistModule f M) where
  smul_assoc c a x := by ext; rw [symm_smul, map_smul, smul_assoc, LinearEquiv.map_smul, symm_smul]

end Action

end ModuleA

end Carrier

section Functorial

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
variable (f : A →ₐ[k] B)
variable {M N P : Type*} [AddCommMonoid M] [Module B M] [Module k M]
  [AddCommMonoid N] [Module B N] [Module k N] [AddCommMonoid P] [Module B P] [Module k P]

/-- Functorial restriction of morphisms: every `B`-linear map `T : M →ₗ[B] N` restricts to an
`A`-linear map `TwistModule f M →ₗ[A] TwistModule f N`. -/
def map (T : M →ₗ[B] N) : TwistModule f M →ₗ[A] TwistModule f N where
  toFun x := of f N (T ((of f M).symm x))
  map_add' x y := by simp
  map_smul' a x := by simp

/-- Explicit evaluation formula for `TwistModule.map`. -/
theorem map_def (T : M →ₗ[B] N) (x : TwistModule f M) : map f T x = of f N (T ((of f M).symm x)) :=
  (rfl)

/-- Evaluating `TwistModule.map f T` on `of f M m` yields `of f N (T m)`. -/
@[simp, grind =] theorem map_apply_of (T : M →ₗ[B] N) (m : M) :
    map f T (of f M m) = of f N (T m) := by rw [map_def, of_symm_apply]

/-- Unwrapping `TwistModule.map f T x` along `(of f N).symm` applies `T` to `(of f M).symm x`. -/
@[simp, grind =] theorem symm_map_apply (T : M →ₗ[B] N) (x : TwistModule f M) :
    (of f N).symm (map f T x) = T ((of f M).symm x) := by rw [map_def, of_symm_apply]

/-- `TwistModule.map f` sends the identity `B`-linear map to the identity `A`-linear map. -/
@[simp, grind =] theorem map_id : map f (LinearMap.id : M →ₗ[B] M) = LinearMap.id := by ext x; simp

/-- `TwistModule.map f` preserves composition of `B`-linear maps. -/
@[simp, grind =] theorem map_comp (S : N →ₗ[B] P) (T : M →ₗ[B] N) :
    map f (S.comp T) = (map f S).comp (map f T) := by ext x; simp

/-- Functorial restriction of `B`-linear equivalences `M ≃ₗ[B] N` along `f : A →ₐ[k] B`. -/
def congr (e : M ≃ₗ[B] N) : TwistModule f M ≃ₗ[A] TwistModule f N where
  toLinearMap := map f e.toLinearMap
  invFun := map f e.symm.toLinearMap
  left_inv x := by ext; simp
  right_inv y := by ext; simp

/-- Explicit characterization of the forward `A`-linear map of `TwistModule.congr`. -/
theorem congr_def (e : M ≃ₗ[B] N) : (congr f e).toLinearMap = map f e.toLinearMap := (rfl)

/-- Evaluating `TwistModule.congr f e` on `of f M m` yields `of f N (e m)`. -/
@[simp, grind =] theorem congr_apply_of (e : M ≃ₗ[B] N) (m : M) :
    congr f e (of f M m) = of f N (e m) := map_apply_of f e.toLinearMap m

/-- Unwrapping `TwistModule.congr f e x` along `(of f N).symm` applies `e` to `(of f M).symm x`. -/
@[simp, grind =] theorem symm_congr_apply (e : M ≃ₗ[B] N) (x : TwistModule f M) :
    (of f N).symm (congr f e x) = e ((of f M).symm x) := symm_map_apply f e.toLinearMap x

/-- The inverse of `TwistModule.congr f e` is `TwistModule.congr f e.symm`. -/
@[simp, grind =] theorem congr_symm (e : M ≃ₗ[B] N) : (congr f e).symm = congr f e.symm := by
  ext x; exact symm_map_apply f e.symm.toLinearMap x

/-- `TwistModule.congr f` sends the identity equivalence to the identity equivalence. -/
@[simp, grind =] theorem congr_refl :
    congr f (LinearEquiv.refl B M) = LinearEquiv.refl A (TwistModule f M) := by ext x; simp

/-- `TwistModule.congr f` preserves composition of `B`-linear equivalences. -/
@[simp, grind =] theorem congr_trans (e₁ : M ≃ₗ[B] N) (e₂ : N ≃ₗ[B] P) :
    congr f (e₁.trans e₂) = (congr f e₁).trans (congr f e₂) := by ext x; simp

end Functorial

/-! ### 2. Coherence, surjective simplicity/semisimplicity, and automorphism twists -/

section Coherence

variable {k A B C : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [Semiring C] [Algebra k C]

/-- Identity coherence: restricting `M` along `AlgHom.id k B` recovers `M` `B`-linearly. -/
def idEquiv (M : Type*) [AddCommMonoid M] [Module B M] [Module k M] :
    TwistModule (AlgHom.id k B) M ≃ₗ[B] M :=
  { (of (AlgHom.id k B) M).symm with map_smul' := fun _ _ ↦ by simp }

/-- Evaluating `TwistModule.idEquiv M` applies `(of (AlgHom.id k B) M).symm`. -/
@[simp, grind =] theorem idEquiv_apply (M : Type*) [AddCommMonoid M] [Module B M] [Module k M]
    (x : TwistModule (AlgHom.id k B) M) : idEquiv M x = (of (AlgHom.id k B) M).symm x := (rfl)

/-- Evaluating the inverse of `TwistModule.idEquiv M` wraps `m : M` via `of (AlgHom.id k B) M`. -/
@[simp, grind =] theorem idEquiv_symm_apply (M : Type*) [AddCommMonoid M] [Module B M] [Module k M]
    (m : M) : (idEquiv (k := k) (B := B) M).symm m = of (AlgHom.id k B) M m := (rfl)

/-- Composition coherence: restricting `P` along `g.comp f` is canonically `A`-linearly equivalent
to restricting `TwistModule g P` along `f`. -/
def compEquiv (g : B →ₐ[k] C) (f : A →ₐ[k] B) (P : Type*)
    [AddCommMonoid P] [Module C P] [Module k P] :
    TwistModule (g.comp f) P ≃ₗ[A] TwistModule f (TwistModule g P) :=
  { ((of (g.comp f) P).symm.trans ((of g P).trans (of f (TwistModule g P)))).toAddEquiv with
    map_smul' := fun _ _ ↦ by simp }

/-- Explicit evaluation formula for `TwistModule.compEquiv`. -/
theorem compEquiv_def (g : B →ₐ[k] C) (f : A →ₐ[k] B) (P : Type*)
    [AddCommMonoid P] [Module C P] [Module k P] (x : TwistModule (g.comp f) P) :
    compEquiv g f P x = of f (TwistModule g P) (of g P ((of (g.comp f) P).symm x)) := (rfl)

/-- Evaluating `TwistModule.compEquiv g f P` on `of (g.comp f) P p` yields
`of f (TwistModule g P) (of g P p)`. -/
@[simp, grind =] theorem compEquiv_apply_of (g : B →ₐ[k] C) (f : A →ₐ[k] B) (P : Type*)
    [AddCommMonoid P] [Module C P] [Module k P] (p : P) :
    compEquiv g f P (of (g.comp f) P p) = of f (TwistModule g P) (of g P p) := by
  rw [compEquiv_def, of_symm_apply]

/-- Evaluating `(TwistModule.compEquiv g f P).symm` on `of f (TwistModule g P) (of g P p)` yields
`of (g.comp f) P p`. -/
@[simp, grind =] theorem compEquiv_symm_apply_of (g : B →ₐ[k] C) (f : A →ₐ[k] B) (P : Type*)
    [AddCommMonoid P] [Module C P] [Module k P] (p : P) :
    (compEquiv g f P).symm (of f (TwistModule g P) (of g P p)) = of (g.comp f) P p := by
  apply (compEquiv g f P).injective; rw [LinearEquiv.apply_symm_apply, compEquiv_apply_of]

/-- Equal `k`-algebra homomorphisms `f = g` yield `A`-linearly equivalent restricted modules. -/
def homCongr {f g : A →ₐ[k] B} (hfg : f = g) (M : Type*)
    [AddCommMonoid M] [Module B M] [Module k M] : TwistModule f M ≃ₗ[A] TwistModule g M :=
  { ((of f M).symm.trans (of g M)).toAddEquiv with map_smul' := fun _ _ ↦ by simp [hfg] }

/-- Explicit evaluation formula for `TwistModule.homCongr`. -/
theorem homCongr_def {f g : A →ₐ[k] B} (hfg : f = g) (M : Type*)
    [AddCommMonoid M] [Module B M] [Module k M] (x : TwistModule f M) :
    homCongr hfg M x = of g M ((of f M).symm x) := (rfl)

/-- Evaluating `TwistModule.homCongr hfg M` on `of f M m` yields `of g M m`. -/
@[simp, grind =] theorem homCongr_apply_of {f g : A →ₐ[k] B} (hfg : f = g) (M : Type*)
    [AddCommMonoid M] [Module B M] [Module k M] (m : M) :
    homCongr hfg M (of f M m) = of g M m := by rw [homCongr_def, of_symm_apply]

/-- Evaluating `(TwistModule.homCongr hfg M).symm` on `of g M m` yields `of f M m`. -/
@[simp, grind =] theorem homCongr_symm_apply_of {f g : A →ₐ[k] B} (hfg : f = g) (M : Type*)
    [AddCommMonoid M] [Module B M] [Module k M] (m : M) :
    (homCongr hfg M).symm (of g M m) = of f M m := by
  apply (homCongr hfg M).injective; rw [LinearEquiv.apply_symm_apply, homCongr_apply_of]

end Coherence

section SurjectiveSemiring

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
variable {M N : Type*} [AddCommMonoid M] [Module B M] [Module k M]
  [AddCommMonoid N] [Module B N] [Module k N]

/-- Every `B`-submodule `U` of `M` restricts along `f : A →ₐ[k] B` to an `A`-submodule of
`TwistModule f M` with the same underlying elements. -/
def comapSubmodule (f : A →ₐ[k] B) (U : Submodule B M) : Submodule A (TwistModule f M) where
  carrier := {x | (of f M).symm x ∈ U}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (of f M).symm (x + y) ∈ U; rw [map_add]; exact U.add_mem hx hy
  smul_mem' a {x} hx := by
    change (of f M).symm (a • x) ∈ U; rw [symm_smul]; exact U.smul_mem (f a) hx

/-- Explicit carrier formula for `TwistModule.comapSubmodule`. -/
theorem comapSubmodule_def (f : A →ₐ[k] B) (U : Submodule B M) :
    (comapSubmodule f U : Set (TwistModule f M)) = {x | (of f M).symm x ∈ U} := (rfl)

/-- Membership in `TwistModule.comapSubmodule f U` holds iff `(of f M).symm x ∈ U`. -/
@[simp, grind =] theorem mem_comapSubmodule_iff (f : A →ₐ[k] B) (U : Submodule B M)
    (x : TwistModule f M) : x ∈ comapSubmodule f U ↔ (of f M).symm x ∈ U := Iff.rfl

/-- An element `of f M m` lies in `TwistModule.comapSubmodule f U` iff `m ∈ U`. -/
@[grind =] theorem of_mem_comapSubmodule_iff (f : A →ₐ[k] B) (U : Submodule B M) (m : M) :
    of f M m ∈ comapSubmodule f U ↔ m ∈ U := by rw [mem_comapSubmodule_iff, of_symm_apply]

/-- When `f : A →ₐ[k] B` is surjective, `TwistModule.comapSubmodule f` is an order isomorphism
between `Submodule B M` and `Submodule A (TwistModule f M)`. -/
def submoduleOrderIsoOfSurjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    Submodule B M ≃o Submodule A (TwistModule f M) where
  toFun := comapSubmodule f
  invFun W :=
    { carrier := {m | of f M m ∈ W}
      zero_mem' := by simp
      add_mem' {m₁ m₂} hm₁ hm₂ := by
        change of f M (m₁ + m₂) ∈ W; rw [map_add]; exact W.add_mem hm₁ hm₂
      smul_mem' b {m} hm := by
        obtain ⟨a, rfl⟩ := hf b
        change of f M (f a • m) ∈ W; rw [← smul_of]; exact W.smul_mem a hm }
  left_inv U := by ext m; exact of_mem_comapSubmodule_iff f U m
  right_inv W := by ext x; change of f M ((of f M).symm x) ∈ W ↔ x ∈ W; rw [symm_of_apply]
  map_rel_iff' {U V} :=
    ⟨fun h m hm ↦
      (of_mem_comapSubmodule_iff f V m).mp (h ((of_mem_comapSubmodule_iff f U m).mpr hm)),
     fun h _ hx ↦ h hx⟩

/-- Applying `TwistModule.submoduleOrderIsoOfSurjective hf` to `U` yields `comapSubmodule f U`. -/
@[simp, grind =] theorem submoduleOrderIsoOfSurjective_apply {f : A →ₐ[k] B}
    (hf : Function.Surjective f) (U : Submodule B M) :
    submoduleOrderIsoOfSurjective hf U = comapSubmodule f U := (rfl)

/-- Membership in `(submoduleOrderIsoOfSurjective hf).symm W` holds iff `of f M m ∈ W`. -/
@[simp, grind =] theorem mem_submoduleOrderIsoOfSurjective_symm_iff {f : A →ₐ[k] B}
    (hf : Function.Surjective f) (W : Submodule A (TwistModule f M)) (m : M) :
    m ∈ (submoduleOrderIsoOfSurjective hf).symm W ↔ of f M m ∈ W := Iff.rfl

private def unmapOfSurjective {f : A →ₐ[k] B} (hf : Function.Surjective f)
    (S : TwistModule f M →ₗ[A] TwistModule f N) : M →ₗ[B] N where
  toFun m := (of f N).symm (S (of f M m))
  map_add' m₁ m₂ := by simp
  map_smul' b m := by
    obtain ⟨a, rfl⟩ := hf b; rw [RingHom.id_apply, ← smul_of, map_smul, symm_smul]

/-- When `f : A →ₐ[k] B` is surjective, functorial restriction `TwistModule.map f` defines a
`k`-linear isomorphism `(M →ₗ[B] N) ≃ₗ[k] (TwistModule f M →ₗ[A] TwistModule f N)`. -/
def linearMapEquivOfSurjective [IsScalarTower k B N] {f : A →ₐ[k] B}
    (hf : Function.Surjective f) : (M →ₗ[B] N) ≃ₗ[k] (TwistModule f M →ₗ[A] TwistModule f N) where
  toFun := map f
  invFun := unmapOfSurjective hf
  left_inv T := by ext m; exact symm_map_apply f T (of f M m)
  right_inv S := by ext x; simp [map_def, unmapOfSurjective]
  map_add' T₁ T₂ := by ext x; simp [map_def]
  map_smul' c T := by ext x; simp [map_def]

/-- Applying `TwistModule.linearMapEquivOfSurjective hf` to `T` yields `TwistModule.map f T`. -/
@[simp, grind =] theorem linearMapEquivOfSurjective_apply [IsScalarTower k B N] {f : A →ₐ[k] B}
    (hf : Function.Surjective f) (T : M →ₗ[B] N) :
    linearMapEquivOfSurjective hf T = map f T := (rfl)

/-- Evaluating the inverse of `TwistModule.linearMapEquivOfSurjective hf` at `S` and `m : M`
computes `(of f N).symm (S (of f M m))`. -/
@[simp, grind =] theorem linearMapEquivOfSurjective_symm_apply_apply [IsScalarTower k B N]
    {f : A →ₐ[k] B} (hf : Function.Surjective f) (S : TwistModule f M →ₗ[A] TwistModule f N)
    (m : M) : (linearMapEquivOfSurjective hf).symm S m = (of f N).symm (S (of f M m)) := (rfl)

section EndSemiring

variable [IsScalarTower k B M]

/-- When `f : A →ₐ[k] B` is surjective, `TwistModule.map f` upgrades to a `k`-algebra isomorphism
`Module.End B M ≃ₐ[k] Module.End A (TwistModule f M)`. -/
def endAlgEquivOfSurjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    Module.End B M ≃ₐ[k] Module.End A (TwistModule f M) :=
  AlgEquiv.ofLinearEquiv (linearMapEquivOfSurjective hf) (map_comp f)

/-- Applying `TwistModule.endAlgEquivOfSurjective hf` to `T` yields `TwistModule.map f T`. -/
@[simp, grind =] theorem endAlgEquivOfSurjective_apply {f : A →ₐ[k] B} (hf : Function.Surjective f)
    (T : Module.End B M) : endAlgEquivOfSurjective hf T = map f T := (rfl)

/-- Evaluating the inverse of `TwistModule.endAlgEquivOfSurjective hf` at `S` and `m : M`
computes `(of f M).symm (S (of f M m))`. -/
@[simp, grind =] theorem endAlgEquivOfSurjective_symm_apply_apply {f : A →ₐ[k] B}
    (hf : Function.Surjective f) (S : Module.End A (TwistModule f M)) (m : M) :
    (endAlgEquivOfSurjective hf).symm S m = (of f M).symm (S (of f M m)) := (rfl)

/-- When `f : A →ₐ[k] B` is surjective, the scalar map `k → Module.End A (TwistModule f M)` is
surjective if and only if `k → Module.End B M` is surjective. -/
theorem algebraMap_end_surjective_iff_of_surjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    Function.Surjective (algebraMap k (Module.End A (TwistModule f M))) ↔
      Function.Surjective (algebraMap k (Module.End B M)) := by
  let e := endAlgEquivOfSurjective (k := k) (M := M) hf
  exact ⟨fun h T ↦ let ⟨c, hc⟩ := h (e T); ⟨c, e.injective ((e.commutes c).trans hc)⟩,
    fun h S ↦ let ⟨c, hc⟩ := h (e.symm S); ⟨c, by rw [← e.commutes c, hc, e.apply_symm_apply]⟩⟩

end EndSemiring

end SurjectiveSemiring

section SurjectiveRing

variable {k A B M : Type*} [CommSemiring k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module B M] [Module k M]

/-- When `f : A →ₐ[k] B` is surjective, `TwistModule f M` is simple over `A` iff `M` is simple
over `B`. -/
theorem isSimpleModule_iff_of_surjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    IsSimpleModule A (TwistModule f M) ↔ IsSimpleModule B M := by
  rw [isSimpleModule_iff, isSimpleModule_iff,
    (submoduleOrderIsoOfSurjective (M := M) hf).symm.isSimpleOrder_iff]

/-- When `f : A →ₐ[k] B` is surjective, `TwistModule f M` is semisimple over `A` iff `M` is
semisimple over `B`. -/
theorem isSemisimpleModule_iff_of_surjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    IsSemisimpleModule A (TwistModule f M) ↔ IsSemisimpleModule B M := by
  rw [isSemisimpleModule_iff, isSemisimpleModule_iff,
    (submoduleOrderIsoOfSurjective (M := M) hf).symm.complementedLattice_iff]

end SurjectiveRing

section AutSemiring

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- Multiplicative composition law for automorphism twists: twisting `M` along `φ * ψ` in
`A ≃ₐ[k] A` is canonically `A`-linearly equivalent to twisting `TwistModule φ.toAlgHom M` along
`ψ`. -/
def mulEquiv (φ ψ : A ≃ₐ[k] A) (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] :
    TwistModule (φ * ψ).toAlgHom M ≃ₗ[A] TwistModule ψ.toAlgHom (TwistModule φ.toAlgHom M) :=
  { ((of (φ * ψ).toAlgHom M).symm.trans
      ((of φ.toAlgHom M).trans (of ψ.toAlgHom (TwistModule φ.toAlgHom M)))).toAddEquiv with
    map_smul' := fun _ _ ↦ by simp [AlgEquiv.mul_apply] }

/-- Evaluating `TwistModule.mulEquiv φ ψ M` on `of (φ * ψ).toAlgHom M m`. -/
@[simp, grind =] theorem mulEquiv_apply_of (φ ψ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    mulEquiv φ ψ M (of (φ * ψ).toAlgHom M m) =
      of ψ.toAlgHom (TwistModule φ.toAlgHom M) (of φ.toAlgHom M m) := by simp [mulEquiv]

/-- Evaluating `(TwistModule.mulEquiv φ ψ M).symm` on nested `of` images. -/
@[simp, grind =] theorem mulEquiv_symm_apply_of (φ ψ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    (mulEquiv φ ψ M).symm (of ψ.toAlgHom (TwistModule φ.toAlgHom M) (of φ.toAlgHom M m)) =
      of (φ * ψ).toAlgHom M m := by simp [mulEquiv]

/-- Twisting `TwistModule φ.toAlgHom M` by `φ.symm` recovers `M` `A`-linearly. -/
def symmTwistEquiv (φ : A ≃ₐ[k] A) (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] :
    TwistModule φ.symm.toAlgHom (TwistModule φ.toAlgHom M) ≃ₗ[A] M :=
  { ((of φ.symm.toAlgHom (TwistModule φ.toAlgHom M)).symm.trans
      (of φ.toAlgHom M).symm).toAddEquiv with map_smul' := fun _ _ ↦ by simp }

/-- Evaluating `TwistModule.symmTwistEquiv φ M` on nested `of` images recovers `m`. -/
@[simp, grind =] theorem symmTwistEquiv_apply_of (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    symmTwistEquiv φ M (of φ.symm.toAlgHom (TwistModule φ.toAlgHom M) (of φ.toAlgHom M m)) = m := by
  simp [symmTwistEquiv]

/-- Evaluating `(TwistModule.symmTwistEquiv φ M).symm` wraps `m` in the nested `of` images. -/
@[simp, grind =] theorem symmTwistEquiv_symm_apply (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    (symmTwistEquiv φ M).symm m =
      of φ.symm.toAlgHom (TwistModule φ.toAlgHom M) (of φ.toAlgHom M m) := by simp [symmTwistEquiv]

/-- Twisting `TwistModule φ.symm.toAlgHom M` by `φ` recovers `M` `A`-linearly. -/
def twistSymmEquiv (φ : A ≃ₐ[k] A) (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] :
    TwistModule φ.toAlgHom (TwistModule φ.symm.toAlgHom M) ≃ₗ[A] M :=
  { ((of φ.toAlgHom (TwistModule φ.symm.toAlgHom M)).symm.trans
      (of φ.symm.toAlgHom M).symm).toAddEquiv with map_smul' := fun _ _ ↦ by simp }

/-- Evaluating `TwistModule.twistSymmEquiv φ M` on nested `of` images recovers `m`. -/
@[simp, grind =] theorem twistSymmEquiv_apply_of (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    twistSymmEquiv φ M (of φ.toAlgHom (TwistModule φ.symm.toAlgHom M) (of φ.symm.toAlgHom M m)) =
      m := by simp [twistSymmEquiv]

/-- Evaluating `(TwistModule.twistSymmEquiv φ M).symm` wraps `m` in the nested `of` images. -/
@[simp, grind =] theorem twistSymmEquiv_symm_apply (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    (twistSymmEquiv φ M).symm m =
      of φ.toAlgHom (TwistModule φ.symm.toAlgHom M) (of φ.symm.toAlgHom M m) := by
  simp [twistSymmEquiv]

/-- For `φ : A ≃ₐ[k] A`, functorial map restriction induces a `k`-algebra isomorphism
`Module.End A M ≃ₐ[k] Module.End A (TwistModule φ.toAlgHom M)`. -/
def endAlgEquiv (φ : A ≃ₐ[k] A) (M : Type*) [AddCommMonoid M] [Module A M] [Module k M]
    [IsScalarTower k A M] :
    Module.End A M ≃ₐ[k] Module.End A (TwistModule φ.toAlgHom M) :=
  endAlgEquivOfSurjective φ.surjective

/-- Applying `TwistModule.endAlgEquiv φ M` to `T` yields `TwistModule.map φ.toAlgHom T`. -/
@[simp, grind =] theorem endAlgEquiv_apply (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] [IsScalarTower k A M] (T : Module.End A M) :
    endAlgEquiv φ M T = map φ.toAlgHom T := (rfl)

/-- Evaluating `(TwistModule.endAlgEquiv φ M).symm S` at `m : M` computes
`(of φ.toAlgHom M).symm (S (of φ.toAlgHom M m))`. -/
@[simp, grind =] theorem endAlgEquiv_symm_apply_apply (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] [IsScalarTower k A M]
    (S : Module.End A (TwistModule φ.toAlgHom M)) (m : M) :
    (endAlgEquiv φ M).symm S m = (of φ.toAlgHom M).symm (S (of φ.toAlgHom M m)) := (rfl)

/-- Surjectivity of `k → Module.End A M` is invariant under twisting by `φ : A ≃ₐ[k] A`. -/
@[simp] theorem algebraMap_end_surjective_iff (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] [IsScalarTower k A M] :
    Function.Surjective (algebraMap k (Module.End A (TwistModule φ.toAlgHom M))) ↔
      Function.Surjective (algebraMap k (Module.End A M)) :=
  algebraMap_end_surjective_iff_of_surjective φ.surjective

end AutSemiring

section AutRing

variable {k A M : Type*} [CommSemiring k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M]

/-- Over a ring `A`, twisting `M` by `φ : A ≃ₐ[k] A` preserves and reflects simplicity. -/
@[simp] theorem isSimpleModule_iff (φ : A ≃ₐ[k] A) :
    IsSimpleModule A (TwistModule φ.toAlgHom M) ↔ IsSimpleModule A M :=
  isSimpleModule_iff_of_surjective φ.surjective

/-- When `M` is a simple `A`-module, `TwistModule φ.toAlgHom M` is simple. -/
instance isSimpleModule (φ : A ≃ₐ[k] A) [IsSimpleModule A M] :
    IsSimpleModule A (TwistModule φ.toAlgHom M) :=
  (isSimpleModule_iff φ).mpr inferInstance

/-- Over a ring `A`, twisting `M` by `φ : A ≃ₐ[k] A` preserves and reflects semisimplicity. -/
@[simp] theorem isSemisimpleModule_iff (φ : A ≃ₐ[k] A) :
    IsSemisimpleModule A (TwistModule φ.toAlgHom M) ↔ IsSemisimpleModule A M :=
  isSemisimpleModule_iff_of_surjective φ.surjective

/-- When `M` is a semisimple `A`-module, `TwistModule φ.toAlgHom M` is semisimple. -/
instance isSemisimpleModule (φ : A ≃ₐ[k] A) [IsSemisimpleModule A M] :
    IsSemisimpleModule A (TwistModule φ.toAlgHom M) :=
  (isSemisimpleModule_iff φ).mpr inferInstance

end AutRing

/-! ### 3. Inner untwisting, outer coset invariance, and central characters -/

section InnerUntwist

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- Explicit inner untwisting: for `u : Aˣ`, left multiplication by `u⁻¹` defines an `A`-linear
isomorphism `TwistModule (Algebra.conjAlgAut k A u).toAlgHom M ≃ₗ[A] M` with inverse `m ↦ u • m`. -/
def conjAlgAutEquiv (u : Aˣ) (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] :
    TwistModule (Algebra.conjAlgAut k A u).toAlgHom M ≃ₗ[A] M where
  toFun x := (↑u⁻¹ : A) • (of (Algebra.conjAlgAut k A u).toAlgHom M).symm x
  invFun m := of (Algebra.conjAlgAut k A u).toAlgHom M ((u : A) • m)
  left_inv x := by ext; simp [← mul_smul]
  right_inv m := by simp [← mul_smul]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by
    rw [RingHom.id_apply, symm_smul, AlgEquiv.coe_toAlgHom, Algebra.conjAlgAut_apply,
      ← mul_smul, ← mul_assoc (↑u⁻¹ : A), ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul, mul_smul]

/-- Explicit evaluation formula for `TwistModule.conjAlgAutEquiv`. -/
theorem conjAlgAutEquiv_def (u : Aˣ) (M : Type*) [AddCommMonoid M] [Module A M] [Module k M]
    (x : TwistModule (Algebra.conjAlgAut k A u).toAlgHom M) :
    conjAlgAutEquiv u M x = (↑u⁻¹ : A) • (of (Algebra.conjAlgAut k A u).toAlgHom M).symm x := (rfl)

/-- Applying `TwistModule.conjAlgAutEquiv u M` to `of ... m` yields `u⁻¹ • m`. -/
@[simp, grind =] theorem conjAlgAutEquiv_apply_of (u : Aˣ) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    conjAlgAutEquiv u M (of (Algebra.conjAlgAut k A u).toAlgHom M m) = (↑u⁻¹ : A) • m := by
  rw [conjAlgAutEquiv_def, of_symm_apply]

/-- Applying `(TwistModule.conjAlgAutEquiv u M).symm` to `m` wraps `u • m` in the conjugate twist
module. -/
@[simp, grind =] theorem conjAlgAutEquiv_symm_apply (u : Aˣ) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] (m : M) :
    (conjAlgAutEquiv u M).symm m = of (Algebra.conjAlgAut k A u).toAlgHom M ((u : A) • m) := (rfl)

/-- If `φ, ψ : A ≃ₐ[k] A` satisfy `φ a = u * ψ a * u⁻¹` for all `a : A`, left multiplication by
`u⁻¹` gives an `A`-linear isomorphism `TwistModule φ.toAlgHom M ≃ₗ[A] TwistModule ψ.toAlgHom M`. -/
def equivOfConj {φ ψ : A ≃ₐ[k] A} (u : Aˣ) (hφψ : ∀ a : A, φ a = (u : A) * ψ a * (↑u⁻¹ : A))
    (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] :
    TwistModule φ.toAlgHom M ≃ₗ[A] TwistModule ψ.toAlgHom M where
  toFun x := of ψ.toAlgHom M ((↑u⁻¹ : A) • (of φ.toAlgHom M).symm x)
  invFun y := of φ.toAlgHom M ((u : A) • (of ψ.toAlgHom M).symm y)
  left_inv x := by ext; simp [← mul_smul]
  right_inv y := by ext; simp [← mul_smul]
  map_add' x y := by simp [smul_add]
  map_smul' a x := by
    ext
    simp only [RingHom.id_apply, symm_smul, AlgEquiv.coe_toAlgHom, of_symm_apply, hφψ a]
    rw [← mul_smul, ← mul_assoc (↑u⁻¹ : A), ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul,
      mul_smul]

/-- Explicit evaluation formula for `TwistModule.equivOfConj`. -/
theorem equivOfConj_def {φ ψ : A ≃ₐ[k] A} (u : Aˣ) (hφψ : ∀ a, φ a = (u : A) * ψ a * (↑u⁻¹ : A))
    (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] (x : TwistModule φ.toAlgHom M) :
    equivOfConj u hφψ M x = of ψ.toAlgHom M ((↑u⁻¹ : A) • (of φ.toAlgHom M).symm x) := (rfl)

/-- Applying `TwistModule.equivOfConj u hφψ M` to `of φ.toAlgHom M m` yields
`of ψ.toAlgHom M (u⁻¹ • m)`. -/
@[simp, grind =] theorem equivOfConj_apply_of {φ ψ : A ≃ₐ[k] A} (u : Aˣ)
    (hφψ : ∀ a, φ a = (u : A) * ψ a * (↑u⁻¹ : A)) (M : Type*) [AddCommMonoid M] [Module A M]
    [Module k M] (m : M) :
    equivOfConj u hφψ M (of φ.toAlgHom M m) = of ψ.toAlgHom M ((↑u⁻¹ : A) • m) := by
  rw [equivOfConj_def, of_symm_apply]

/-- Applying `(TwistModule.equivOfConj u hφψ M).symm` to `of ψ.toAlgHom M m` yields
`of φ.toAlgHom M (u • m)`. -/
@[simp, grind =] theorem equivOfConj_symm_apply_of {φ ψ : A ≃ₐ[k] A} (u : Aˣ)
    (hφψ : ∀ a, φ a = (u : A) * ψ a * (↑u⁻¹ : A)) (M : Type*) [AddCommMonoid M] [Module A M]
    [Module k M] (m : M) :
    (equivOfConj u hφψ M).symm (of ψ.toAlgHom M m) = of φ.toAlgHom M ((u : A) • m) := by
  change of φ.toAlgHom M ((u : A) • (of ψ.toAlgHom M).symm (of ψ.toAlgHom M m)) = _
  rw [of_symm_apply]

/-- Outer coset invariance: if `φ, ψ : A ≃ₐ[k] A` define the same class in
`TauCeti.OuterAlgAut k A`, then `TwistModule φ.toAlgHom M` and `TwistModule ψ.toAlgHom M` are
isomorphic as `A`-modules. -/
theorem nonempty_linearEquiv_of_outerAlgAutMk_eq {φ ψ : A ≃ₐ[k] A}
    (h : TauCeti.outerAlgAutMk k A φ = TauCeti.outerAlgAutMk k A ψ)
    (M : Type*) [AddCommMonoid M] [Module A M] [Module k M] :
    Nonempty (TwistModule φ.toAlgHom M ≃ₗ[A] TwistModule ψ.toAlgHom M) :=
  let ⟨u, hu⟩ := TauCeti.outerAlgAutMk_eq_iff.mp h; ⟨equivOfConj u hu M⟩

end InnerUntwist

section CenterAndCentralCharacter

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- Center-action equivariance: under `TwistModule.endAlgEquiv φ M`, the action of
`TauCeti.centerCongrMonoidHom k A φ z` on `M` corresponds to the action of `z` on
`TwistModule φ.toAlgHom M`. -/
theorem endAlgEquiv_centerToEnd (φ : A ≃ₐ[k] A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module k M] [IsScalarTower k A M]
    (z : Subalgebra.center k A) :
    endAlgEquiv φ M (TauCeti.centerToEnd k A M (TauCeti.centerCongrMonoidHom k A φ z)) =
      TauCeti.centerToEnd k A (TwistModule φ.toAlgHom M) z := by
  ext x; simp [Subalgebra.centerCongr_apply_coe φ z]

/-- Scalar-action transport for central elements: if `TauCeti.centerCongrMonoidHom k A φ z` acts on
`v : V` by `c : k`, then `z` acts on `of φ.toAlgHom V v` by `c`. -/
theorem smul_of_eq_of_centerCongr_smul_eq {V : Type*} [AddCommMonoid V] [Module A V] [Module k V]
    (φ : A ≃ₐ[k] A) {z : Subalgebra.center k A} {c : k} {v : V}
    (hv : (TauCeti.centerCongrMonoidHom k A φ z : A) • v = c • v) :
    (z : A) • of φ.toAlgHom V v = c • of φ.toAlgHom V v := by
  rw [smul_of, AlgEquiv.coe_toAlgHom, ← Subalgebra.centerCongr_apply_coe φ z,
    ← TauCeti.centerCongrMonoidHom_apply, hv, map_smul]

end CenterAndCentralCharacter

section AlgClosedCentralCharacter

variable {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
  [IsSimpleModule A V] [FiniteDimensional k V]

/-- Over an algebraically closed field `k`, twisting a finite-dimensional simple `A`-module `V` by
`φ : A ≃ₐ[k] A` pulls its central character back along `TauCeti.centerCongrMonoidHom k A φ`. -/
@[simp] theorem centralCharacter_eq (φ : A ≃ₐ[k] A) (z : Subalgebra.center k A) :
    TauCeti.centralCharacter k A (TwistModule φ.toAlgHom V) z =
      TauCeti.centralCharacter k A V (TauCeti.centerCongrMonoidHom k A φ z) := by
  apply TauCeti.centralCharacter_eq_of_smul_eq
  intro x
  rw [← symm_of_apply φ.toAlgHom V x]
  exact smul_of_eq_of_centerCongr_smul_eq φ
    (TauCeti.smul_eq_centralCharacter_smul k A V (TauCeti.centerCongrMonoidHom k A φ z)
      ((of φ.toAlgHom V).symm x))

/-- Outer invariance of central characters: if `φ, ψ : A ≃ₐ[k] A` represent the same class in
`TauCeti.OuterAlgAut k A`, their twisted modules have identical central characters. -/
theorem centralCharacter_eq_of_outerAlgAutMk_eq {φ ψ : A ≃ₐ[k] A}
    (h : TauCeti.outerAlgAutMk k A φ = TauCeti.outerAlgAutMk k A ψ) :
    TauCeti.centralCharacter k A (TwistModule φ.toAlgHom V) =
      TauCeti.centralCharacter k A (TwistModule ψ.toAlgHom V) := by
  have hc : TauCeti.centerCongrMonoidHom k A φ = TauCeti.centerCongrMonoidHom k A ψ := by
    rw [← TauCeti.outerAlgAutToCenterAut_comp_outerAlgAutMk, MonoidHom.comp_apply,
      MonoidHom.comp_apply, h]
  ext z; rw [centralCharacter_eq, centralCharacter_eq, hc]

end AlgClosedCentralCharacter

end TwistModule

section OuterTwisted

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- `Algebra.IsOuterTwisted o M N` expresses that `M` is `A`-linearly isomorphic to
`TwistModule φ.toAlgHom N` for some `φ : A ≃ₐ[k] A` representing `o : TauCeti.OuterAlgAut k A`. -/
def IsOuterTwisted (o : TauCeti.OuterAlgAut k A) (M N : Type*)
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] : Prop :=
  ∃ φ : A ≃ₐ[k] A, TauCeti.outerAlgAutMk k A φ = o ∧ Nonempty (M ≃ₗ[A] TwistModule φ.toAlgHom N)

section Laws

variable (M N : Type*) [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]

/-- Explicit existential characterization of `Algebra.IsOuterTwisted`. -/
theorem isOuterTwisted_def (o : TauCeti.OuterAlgAut k A) :
    IsOuterTwisted o M N ↔
      ∃ φ : A ≃ₐ[k] A, TauCeti.outerAlgAutMk k A φ = o ∧
        Nonempty (M ≃ₗ[A] TwistModule φ.toAlgHom N) := Iff.rfl

/-- `IsOuterTwisted (TauCeti.outerAlgAutMk k A φ) M N` holds iff
`Nonempty (M ≃ₗ[A] TwistModule φ.toAlgHom N)`. -/
@[simp, grind =] theorem isOuterTwisted_mk_iff (φ : A ≃ₐ[k] A) :
    IsOuterTwisted (TauCeti.outerAlgAutMk k A φ) M N ↔
      Nonempty (M ≃ₗ[A] TwistModule φ.toAlgHom N) := by
  let _ : Module k N := Module.compHom N (algebraMap k A)
  refine ⟨fun ⟨ψ, hψ, ⟨e⟩⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨φ, rfl, ⟨e⟩⟩⟩
  obtain ⟨e'⟩ := TwistModule.nonempty_linearEquiv_of_outerAlgAutMk_eq hψ N
  exact ⟨e.trans e'⟩

/-- At `1 : TauCeti.OuterAlgAut k A`, `IsOuterTwisted 1 M N` holds iff `Nonempty (M ≃ₗ[A] N)`. -/
@[simp, grind =] theorem isOuterTwisted_one_iff :
    IsOuterTwisted (1 : TauCeti.OuterAlgAut k A) M N ↔ Nonempty (M ≃ₗ[A] N) := by
  let _ : Module k N := Module.compHom N (algebraMap k A)
  rw [← map_one (TauCeti.outerAlgAutMk k A), isOuterTwisted_mk_iff]
  have hid : (1 : A ≃ₐ[k] A).toAlgHom = AlgHom.id k A := rfl
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans ((TwistModule.homCongr hid N).trans (TwistModule.idEquiv N))⟩,
    fun ⟨e⟩ ↦ ⟨e.trans ((TwistModule.idEquiv N).symm.trans (TwistModule.homCongr hid N).symm)⟩⟩

/-- Reflexivity of `IsOuterTwisted` at `1 : TauCeti.OuterAlgAut k A`. -/
theorem IsOuterTwisted.refl : IsOuterTwisted (1 : TauCeti.OuterAlgAut k A) M M :=
  (isOuterTwisted_one_iff M M).mpr ⟨LinearEquiv.refl A M⟩

variable {M N} in
/-- Symmetry / inversion law for `IsOuterTwisted`. -/
theorem IsOuterTwisted.symm {o : TauCeti.OuterAlgAut k A} (h : IsOuterTwisted o M N) :
    IsOuterTwisted o⁻¹ N M := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  let _ : Module k N := Module.compHom N (algebraMap k A)
  obtain ⟨φ, rfl, ⟨e⟩⟩ := h
  rw [← map_inv, isOuterTwisted_mk_iff]
  exact ⟨(TwistModule.symmTwistEquiv φ N).symm.trans (TwistModule.congr φ.symm.toAlgHom e.symm)⟩

/-- Inversion symmetry characterization for `Algebra.IsOuterTwisted`. -/
@[simp, grind =] theorem isOuterTwisted_inv_iff (o : TauCeti.OuterAlgAut k A) :
    IsOuterTwisted o⁻¹ M N ↔ IsOuterTwisted o N M :=
  ⟨fun h ↦ inv_inv o ▸ h.symm, IsOuterTwisted.symm⟩

end Laws

/-- Contravariant group-composition law for `IsOuterTwisted`. -/
theorem IsOuterTwisted.mul {o₁ o₂ : TauCeti.OuterAlgAut k A} {M N P : Type*}
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [AddCommMonoid P] [Module A P]
    (h₁ : IsOuterTwisted o₁ M N) (h₂ : IsOuterTwisted o₂ N P) : IsOuterTwisted (o₂ * o₁) M P := by
  let _ : Module k N := Module.compHom N (algebraMap k A)
  let _ : Module k P := Module.compHom P (algebraMap k A)
  obtain ⟨φ₁, rfl, ⟨e₁⟩⟩ := h₁; obtain ⟨φ₂, rfl, ⟨e₂⟩⟩ := h₂
  rw [← map_mul, isOuterTwisted_mk_iff]
  exact ⟨e₁.trans ((TwistModule.congr φ₁.toAlgHom e₂).trans (TwistModule.mulEquiv φ₂ φ₁ P).symm)⟩

/-- `IsOuterTwisted` depends only on the `A`-module isomorphism classes of `M` and `N`. -/
theorem isOuterTwisted_congr {o : TauCeti.OuterAlgAut k A} {M M' N N' : Type*}
    [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M']
    [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
    (eM : M ≃ₗ[A] M') (eN : N ≃ₗ[A] N') : IsOuterTwisted o M N ↔ IsOuterTwisted o M' N' := by
  let _ : Module k N := Module.compHom N (algebraMap k A)
  let _ : Module k N' := Module.compHom N' (algebraMap k A)
  obtain ⟨φ, rfl⟩ := TauCeti.outerAlgAutMk_surjective k A o
  simp only [isOuterTwisted_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨eM.symm.trans (e.trans (TwistModule.congr φ.toAlgHom eN))⟩,
    fun ⟨e'⟩ ↦ ⟨eM.trans (e'.trans (TwistModule.congr φ.toAlgHom eN.symm))⟩⟩

end OuterTwisted

/-! ### 4. Separation witnesses on split product algebras and matrix algebras -/

namespace TwistModule

section ProdWitnesses

/-- The first coordinate idempotent `(1, 0)` of `R × R` as an element of
`Subalgebra.center R (R × R)` over any commutative semiring `R`. -/
def fstIdempotentCenter (R : Type*) [CommSemiring R] : Subalgebra.center R (R × R) :=
  ⟨((1 : R), (0 : R)), Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _⟩

/-- Coercing `fstIdempotentCenter R` to `R × R` yields `(1, 0)`. -/
@[simp, grind =] theorem coe_fstIdempotentCenter (R : Type*) [CommSemiring R] :
    (fstIdempotentCenter R : R × R) = ((1 : R), (0 : R)) := (rfl)

variable (k : Type*) [Field k]

/-- Over any field `k`, `TwistModule (AlgHom.fst k k k) k` is a simple `(k × k)`-module. -/
instance isSimpleModule_fst : IsSimpleModule (k × k) (TwistModule (AlgHom.fst k k k) k) :=
  (isSimpleModule_iff_of_surjective Prod.fst_surjective).mpr inferInstance

/-- Over any field `k`, `TwistModule (AlgHom.snd k k k) k` is a simple `(k × k)`-module. -/
instance isSimpleModule_snd : IsSimpleModule (k × k) (TwistModule (AlgHom.snd k k k) k) :=
  (isSimpleModule_iff_of_surjective Prod.snd_surjective).mpr inferInstance

/-- Twisting `TwistModule (AlgHom.fst k k k) k` over `k × k` by `AlgEquiv.prodComm` yields a
`(k × k)`-module canonically isomorphic to `TwistModule (AlgHom.snd k k k) k`. -/
def prodCommTwistFstEquivSnd :
    TwistModule (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k)).toAlgHom
      (TwistModule (AlgHom.fst k k k) k) ≃ₗ[k × k]
      TwistModule (AlgHom.snd k k k) k :=
  { ((of (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k)).toAlgHom
        (TwistModule (AlgHom.fst k k k) k)).symm.trans
      ((of (AlgHom.fst k k k) k).symm.trans (of (AlgHom.snd k k k) k))).toAddEquiv with
    map_smul' := fun _ _ ↦ by simp }

/-- Evaluating `(prodCommTwistFstEquivSnd k).symm` on `of (AlgHom.snd k k k) k c`. -/
@[simp, grind =] theorem prodCommTwistFstEquivSnd_symm_apply_of (c : k) :
    (prodCommTwistFstEquivSnd k).symm (of (AlgHom.snd k k k) k c) =
      of (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k)).toAlgHom
        (TwistModule (AlgHom.fst k k k) k) (of (AlgHom.fst k k k) k c) := by
  simp [prodCommTwistFstEquivSnd]

/-- Evaluating `prodCommTwistFstEquivSnd k` on the nested `of` image of `c : k`. -/
@[simp, grind =] theorem prodCommTwistFstEquivSnd_apply_of (c : k) :
    prodCommTwistFstEquivSnd k
      (of (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k)).toAlgHom
        (TwistModule (AlgHom.fst k k k) k) (of (AlgHom.fst k k k) k c)) =
      of (AlgHom.snd k k k) k c := by
  apply (prodCommTwistFstEquivSnd k).symm.injective
  rw [LinearEquiv.symm_apply_apply, prodCommTwistFstEquivSnd_symm_apply_of]

/-- Over any field `k`, the second and first projection simple modules over `k × k` are not
`(k × k)`-linearly isomorphic. -/
theorem isEmpty_snd_linearEquiv_fst :
    IsEmpty (TwistModule (AlgHom.snd k k k) k ≃ₗ[k × k] TwistModule (AlgHom.fst k k k) k) := by
  refine ⟨fun e ↦ ?_⟩
  have hsmul : e (of (AlgHom.snd k k k) k 1) =
      (((0 : k), (1 : k)) : k × k) • e (of (AlgHom.snd k k k) k 1) := by
    simpa using e.map_smul ((0 : k), (1 : k)) (of (AlgHom.snd k k k) k 1)
  have hrhs : (((0 : k), (1 : k)) : k × k) • e (of (AlgHom.snd k k k) k 1) = 0 := by ext; simp
  exact ((of _ k).map_ne_zero_iff.mpr one_ne_zero)
    (e.injective ((hsmul.trans hrhs).trans (map_zero e).symm))

/-- Twisting `TwistModule (AlgHom.fst k k k) k` by `AlgEquiv.prodComm` moves its `(k × k)`-module
isomorphism class. -/
theorem isEmpty_prodCommTwistFst_linearEquiv_fst :
    IsEmpty (TwistModule (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k)).toAlgHom
      (TwistModule (AlgHom.fst k k k) k) ≃ₗ[k × k]
      TwistModule (AlgHom.fst k k k) k) :=
  ⟨fun e ↦ (isEmpty_snd_linearEquiv_fst k).false ((prodCommTwistFstEquivSnd k).symm.trans e)⟩

section AlgClosedProd

variable [IsAlgClosed k]

/-- On `TwistModule (AlgHom.fst k k k) k`, `(1, 0)` has central character value `1`. -/
@[simp, grind =] theorem centralCharacter_fst_fstIdempotentCenter :
    TauCeti.centralCharacter k (k × k) (TwistModule (AlgHom.fst k k k) k)
      (fstIdempotentCenter k) = 1 :=
  TauCeti.centralCharacter_eq_of_ne_zero_of_smul_eq ((of _ k).map_ne_zero_iff.mpr one_ne_zero)
    (by rw [smul_of]; simp)

/-- On `TwistModule (AlgHom.snd k k k) k`, `(1, 0)` has central character value `0`. -/
@[simp, grind =] theorem centralCharacter_snd_fstIdempotentCenter :
    TauCeti.centralCharacter k (k × k) (TwistModule (AlgHom.snd k k k) k)
      (fstIdempotentCenter k) = 0 :=
  TauCeti.centralCharacter_eq_of_ne_zero_of_smul_eq ((of _ k).map_ne_zero_iff.mpr one_ne_zero)
    (by rw [smul_of]; simp)

/-- Twisting `TwistModule (AlgHom.fst k k k) k` by `AlgEquiv.prodComm` changes the value of its
central character at `(1, 0)` from `1` to `0`. -/
theorem centralCharacter_prodCommTwistFst_fstIdempotentCenter :
    TauCeti.centralCharacter k (k × k)
      (TwistModule (AlgEquiv.prodComm : (k × k) ≃ₐ[k] (k × k)).toAlgHom
        (TwistModule (AlgHom.fst k k k) k)) (fstIdempotentCenter k) = 0 := by
  rw [centralCharacter_eq]
  exact TauCeti.centralCharacter_eq_of_ne_zero_of_smul_eq ((of _ k).map_ne_zero_iff.mpr one_ne_zero)
    (by
      rw [smul_of]
      simp [Subalgebra.centerCongr_apply_coe (R := k) AlgEquiv.prodComm (fstIdempotentCenter k)])

end AlgClosedProd

/-- Over any field `k`, `Matrix (Fin 2) (Fin 2) k` admits a non-identity inner `k`-algebra
automorphism `φ` whose twist of the simple column module `Fin 2 → k` remains isomorphic to
`Fin 2 → k`. -/
theorem exists_nontrivial_innerAlgAut_twist_equiv_matrix :
    ∃ φ : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] Matrix (Fin 2) (Fin 2) k,
      φ ∈ TauCeti.innerAlgAut k (Matrix (Fin 2) (Fin 2) k) ∧ φ ≠ 1 ∧
      IsSimpleModule (Matrix (Fin 2) (Fin 2) k) (Fin 2 → k) ∧
      Nonempty (TwistModule φ.toAlgHom (Fin 2 → k) ≃ₗ[Matrix (Fin 2) (Fin 2) k] (Fin 2 → k)) := by
  let e01 : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 1 1
  have hsq : e01 * e01 = 0 := by simp [e01]
  let u : (Matrix (Fin 2) (Fin 2) k)ˣ :=
    ⟨1 + e01, 1 - e01,
      by rw [add_mul, one_mul, mul_sub, mul_one, hsq, sub_zero, sub_add_cancel],
      by rw [sub_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_sub_cancel_right]⟩
  refine ⟨Algebra.conjAlgAut k (Matrix (Fin 2) (Fin 2) k) u,
    Algebra.range_conjAlgAut k (Matrix (Fin 2) (Fin 2) k) ▸ ⟨u, rfl⟩, fun hφ ↦ ?_,
    inferInstance, ⟨conjAlgAutEquiv u (Fin 2 → k)⟩⟩
  have h00 : (1 + e01) * Matrix.single 0 0 (1 : k) * (1 - e01) = Matrix.single 0 0 1 := by
    simpa [u] using DFunLike.congr_fun hφ (Matrix.single 0 0 1)
  have hm1 : e01 * Matrix.single 0 0 (1 : k) = 0 := by simp [e01]
  have hm2 : Matrix.single 0 0 (1 : k) * e01 = e01 := by simp [e01]
  rw [add_mul, one_mul, hm1, add_zero, mul_sub, mul_one, hm2] at h00
  have hentry := congrFun (congrFun h00 0) 1
  simp [e01] at hentry

/-- Concrete rational witness on `Matrix (Fin 2) (Fin 2) ℚ`: a non-identity inner `ℚ`-algebra
automorphism twists the simple column module `Fin 2 → ℚ` to an isomorphic module. -/
theorem exists_innerAlgAut_twist_equiv_matrix_rat :
    ∃ φ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      φ ∈ TauCeti.innerAlgAut ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧ φ ≠ 1 ∧
      IsSimpleModule (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) ∧
      Nonempty (TwistModule φ.toAlgHom (Fin 2 → ℚ) ≃ₗ[Matrix (Fin 2) (Fin 2) ℚ] (Fin 2 → ℚ)) :=
  exists_nontrivial_innerAlgAut_twist_equiv_matrix ℚ

end ProdWitnesses

end TwistModule

/-- Non-vacuity and non-tautology witness for `Algebra.IsOuterTwisted` over `ℚ × ℚ`: for the
nontrivial outer class `o = TauCeti.outerAlgAutMk ℚ (ℚ × ℚ) AlgEquiv.prodComm`, the second
projection simple module is `o`-outer-twisted from the first projection simple module, whereas the
first projection simple module is *not* `o`-outer-twisted from itself. -/
theorem isOuterTwisted_prodComm_fst_snd_and_not_self_rat :
    let o := TauCeti.outerAlgAutMk ℚ (ℚ × ℚ) (AlgEquiv.prodComm : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ))
    o ≠ 1 ∧
      IsOuterTwisted o (TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) ∧
      ¬ IsOuterTwisted o (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) (TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ) := by
  refine ⟨TauCeti.prodComm_notMem_innerAlgAut_rat.2.1, ?_, ?_⟩
  · rw [isOuterTwisted_mk_iff]; exact ⟨(TwistModule.prodCommTwistFstEquivSnd ℚ).symm⟩
  · rw [isOuterTwisted_mk_iff]; rintro ⟨e⟩
    exact (TwistModule.isEmpty_prodCommTwistFst_linearEquiv_fst ℚ).false e.symm

end Algebra
