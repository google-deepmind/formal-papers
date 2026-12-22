module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.Algebra.OuterAut

/-!
# Cyclic Quotients, Morita Matrix Trace Isomorphism, and Center Actions

This module extends `TauCeti.Algebra.Algebra.CyclicQuotient` and
`TauCeti.Algebra.Algebra.OuterAut` with the complete universal, functorial, central, and Morita
matrix-trace API of the cyclic quotient `TauCeti.cyclicQuotient k A = A ⧸ [A, A]_k` (zeroth
Hochschild homology):

1. **Universal tracial correspondence**: the canonical surjective `k`-linear quotient projection
   `TauCeti.cyclicQuotientMk`, universal descent `TauCeti.cyclicQuotientLift` of tracial linear
   maps, and over a commutative ring `k` the bundled `k`-submodule
   `TauCeti.tracialLinearMapSubmodule` together with the `k`-linear equivalence
   `TauCeti.cyclicQuotientLiftEquiv`.
2. **Functoriality, outer automorphism action, commutativity, opposite rings, and products**:
   uniqueness and general composition for upstream `TauCeti.cyclicQuotientMap`, isomorphism
   transport `TauCeti.cyclicQuotientCongr` along multiplicative `k`-linear equivalences, invariance
   of cyclic classes under unit conjugation and descent to a group homomorphism
   `TauCeti.outerAlgAutToCyclicQuotientAut` on `TauCeti.OuterAlgAut k A`, vanishing of the
   commutator submodule iff `A` is commutative (`TauCeti.commutatorSubmodule_eq_bot_iff`,
   complementing upstream `TauCeti.cyclicQuotientEquivOfComm`), canonical opposite-ring
   identification `TauCeti.cyclicQuotientOpEquiv`, and direct-product splitting
   `TauCeti.cyclicQuotientProdEquiv` without unitality or associativity hypotheses.
3. **Canonical center action**: closure of `[A, A]_k` under central multiplication and the unital
   `k`-algebra homomorphism `TauCeti.centerToEndCyclicQuotient` from `Subalgebra.center k A` into
   `Module.End k (TauCeti.cyclicQuotient k A)`.
4. **Matrix commutator--trace kernel and Morita trace isomorphism**: exact identification
   `Matrix.commutatorSubmodule_eq_ker_traceLinearMap` of `[M_n(k), M_n(k)]_k` with `ker tr` over
   every commutative ring `k` and finite index type `n` (empty or nonempty), the Morita trace
   isomorphism `Matrix.cyclicQuotientTraceEquiv` for nonempty `n`, and concrete characteristic-`2`
   and characteristic-`0` matrix witnesses.

## Main declarations

* `TauCeti.cyclicQuotientMk`, `TauCeti.cyclicQuotientLift`, `TauCeti.tracialLinearMapSubmodule`,
  `TauCeti.cyclicQuotientLiftEquiv`: universal tracial quotient API and linear equivalence.
* `TauCeti.eq_cyclicQuotientMap`, `TauCeti.cyclicQuotientMap_comp_of_apply`,
  `TauCeti.cyclicQuotientCongr`: functoriality complements and isomorphism transport.
* `TauCeti.conj_sub_self_mem_commutatorSubmodule`, `TauCeti.cyclicQuotientMk_conj`,
  `TauCeti.cyclicQuotientCongr_eq_refl_of_mem_innerAlgAut`, `TauCeti.algAutToCyclicQuotientAut`,
  `TauCeti.outerAlgAutToCyclicQuotientAut`: inner conjugation invariance and outer automorphism
  representation on `A ⧸ [A, A]_k`.
* `TauCeti.commutatorSubmodule_eq_bot_iff`,
  `TauCeti.cyclicQuotientOpEquiv`, `TauCeti.mem_commutatorSubmodule_prod_iff`,
  `TauCeti.cyclicQuotientProdEquiv`: commutative, opposite, and direct-product identifications.
* `TauCeti.mul_mem_commutatorSubmodule_of_mem_center`, `TauCeti.centerToEndCyclicQuotient`:
  center stability of `[A, A]_k` and induced `k`-algebra action on `A ⧸ [A, A]_k`.
* `Matrix.single_mem_commutatorSubmodule_of_ne`,
  `Matrix.single_sub_single_mem_commutatorSubmodule`,
  `Matrix.commutatorSubmodule_eq_ker_traceLinearMap`,
  `Matrix.mem_commutatorSubmodule_iff_trace_eq_zero`, `Matrix.cyclicQuotientTraceEquiv`:
  exact commutator--trace kernel and Morita trace isomorphism for square matrices.
* `Matrix.one_mem_commutatorSubmodule_fin_two_zmod_two`,
  `Matrix.single_zero_one_mem_commutatorSubmodule_fin_two_rat`,
  `Matrix.one_notMem_commutatorSubmodule_fin_two_rat`: positive-characteristic and rational
  non-vacuity witnesses.
-/

public section

namespace TauCeti

/-! ### Quotient projection and universal tracial correspondence -/

section Universal

variable (k A : Type*) [Ring k] [NonUnitalNonAssocRing A] [Module k A]

/-- The canonical surjective `k`-linear projection `A →ₗ[k] A ⧸ [A, A]_k` onto the cyclic
quotient. -/
def cyclicQuotientMk : A →ₗ[k] cyclicQuotient k A :=
  (commutatorSubmodule k A).mkQ

/-- Explicit quotient-map definition of `TauCeti.cyclicQuotientMk`. -/
theorem cyclicQuotientMk_def : cyclicQuotientMk k A = (commutatorSubmodule k A).mkQ := by
  rfl

/-- The cyclic quotient projection `cyclicQuotientMk k A` is surjective. -/
theorem cyclicQuotientMk_surjective : Function.Surjective (cyclicQuotientMk k A) :=
  Submodule.mkQ_surjective (commutatorSubmodule k A)

/-- The kernel of `TauCeti.cyclicQuotientMk k A` is `TauCeti.commutatorSubmodule k A`. -/
@[simp, grind =]
theorem ker_cyclicQuotientMk : LinearMap.ker (cyclicQuotientMk k A) = commutatorSubmodule k A :=
  Submodule.ker_mkQ (commutatorSubmodule k A)

/-- The range of `TauCeti.cyclicQuotientMk k A` is the whole cyclic quotient `⊤`. -/
@[simp, grind =]
theorem range_cyclicQuotientMk : LinearMap.range (cyclicQuotientMk k A) = ⊤ :=
  Submodule.range_mkQ (commutatorSubmodule k A)

variable {k A}

/-- An element `x : A` maps to `0` under `TauCeti.cyclicQuotientMk k A` if and only if
`x ∈ TauCeti.commutatorSubmodule k A`. -/
@[simp, grind =]
theorem cyclicQuotientMk_eq_zero_iff {x : A} :
    cyclicQuotientMk k A x = 0 ↔ x ∈ commutatorSubmodule k A := by
  rw [← LinearMap.mem_ker, ker_cyclicQuotientMk]

/-- Two elements have the same cyclic class if and only if their difference lies in the commutator
submodule. -/
theorem cyclicQuotientMk_eq_iff {x y : A} :
    cyclicQuotientMk k A x = cyclicQuotientMk k A y ↔ x - y ∈ commutatorSubmodule k A := by
  rw [← sub_eq_zero, ← map_sub, cyclicQuotientMk_eq_zero_iff]

/-- The cyclic quotient projection is tracial: `π(x * y) = π(y * x)` for all `x, y : A`. -/
theorem cyclicQuotientMk_mul_comm (x y : A) :
    cyclicQuotientMk k A (x * y) = cyclicQuotientMk k A (y * x) :=
  cyclicQuotientMk_eq_iff.mpr (mul_sub_mul_mem_commutatorSubmodule k A x y)

/-- Two `k`-linear maps out of `cyclicQuotient k A` coincide whenever they agree on all classes
`cyclicQuotientMk k A x`. -/
theorem cyclicQuotient_hom_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {g₁ g₂ : cyclicQuotient k A →ₗ[k] M}
    (h : ∀ x : A, g₁ (cyclicQuotientMk k A x) = g₂ (cyclicQuotientMk k A x)) :
    g₁ = g₂ := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := cyclicQuotientMk_surjective k A q
  exact h x

/-- Universal descent of a tracial `k`-linear map `f : A →ₗ[k] M` satisfying
`∀ x y, f (x * y) = f (y * x)` to the cyclic quotient `cyclicQuotient k A →ₗ[k] M`. -/
def cyclicQuotientLift {M : Type*} [AddCommGroup M] [Module k M] (f : A →ₗ[k] M)
    (hf : ∀ x y : A, f (x * y) = f (y * x)) :
    cyclicQuotient k A →ₗ[k] M :=
  (commutatorSubmodule k A).liftQ f ((commutatorSubmodule_le_ker_iff f).mpr hf)

/-- Explicit `Submodule.liftQ` definition of `TauCeti.cyclicQuotientLift`. -/
theorem cyclicQuotientLift_def {M : Type*} [AddCommGroup M] [Module k M] (f : A →ₗ[k] M)
    (hf : ∀ x y : A, f (x * y) = f (y * x)) :
    cyclicQuotientLift f hf =
      (commutatorSubmodule k A).liftQ f ((commutatorSubmodule_le_ker_iff f).mpr hf) := by
  rfl

/-- Evaluating `TauCeti.cyclicQuotientLift f hf` on `cyclicQuotientMk k A x` recovers `f x`. -/
@[simp, grind =]
theorem cyclicQuotientLift_mk {M : Type*} [AddCommGroup M] [Module k M] (f : A →ₗ[k] M)
    (hf : ∀ x y : A, f (x * y) = f (y * x)) (x : A) :
    cyclicQuotientLift f hf (cyclicQuotientMk k A x) = f x := by
  rfl

/-- Precomposing `TauCeti.cyclicQuotientLift f hf` with `cyclicQuotientMk k A` recovers `f`. -/
@[simp]
theorem cyclicQuotientLift_comp_mk {M : Type*} [AddCommGroup M] [Module k M] (f : A →ₗ[k] M)
    (hf : ∀ x y : A, f (x * y) = f (y * x)) :
    (cyclicQuotientLift f hf).comp (cyclicQuotientMk k A) = f :=
  LinearMap.ext fun x ↦ cyclicQuotientLift_mk f hf x

/-- Uniqueness of universal tracial descent: any `g : cyclicQuotient k A →ₗ[k] M` satisfying
`g ∘ₗ cyclicQuotientMk k A = f` equals `cyclicQuotientLift f hf`. -/
theorem eq_cyclicQuotientLift {M : Type*} [AddCommGroup M] [Module k M] (f : A →ₗ[k] M)
    (hf : ∀ x y : A, f (x * y) = f (y * x)) {g : cyclicQuotient k A →ₗ[k] M}
    (hg : g.comp (cyclicQuotientMk k A) = f) :
    g = cyclicQuotientLift f hf :=
  cyclicQuotient_hom_ext fun x ↦ by
    rw [← LinearMap.comp_apply, hg, cyclicQuotientLift_mk]

end Universal

section TracialSubmodule

variable (k A M : Type*) [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
  [AddCommMonoid M] [Module k M]

/-- The `k`-submodule of `A →ₗ[k] M` consisting of tracial `k`-linear maps
`{f | ∀ x y : A, f (x * y) = f (y * x)}`. -/
def tracialLinearMapSubmodule : Submodule k (A →ₗ[k] M) where
  carrier := {f | ∀ x y : A, f (x * y) = f (y * x)}
  zero_mem' _ _ := rfl
  add_mem' hf hg x y := by simp [hf x y, hg x y]
  smul_mem' r f hf x y := by simp [hf x y]

/-- Explicit carrier-set characterization of `TauCeti.tracialLinearMapSubmodule`. -/
theorem tracialLinearMapSubmodule_def :
    (tracialLinearMapSubmodule k A M : Set (A →ₗ[k] M)) =
      {f | ∀ x y : A, f (x * y) = f (y * x)} := by
  rfl

variable {k A M} in
/-- Membership criterion for `TauCeti.tracialLinearMapSubmodule`: a `k`-linear map `f` belongs to
it if and only if `f (x * y) = f (y * x)` for all `x, y : A`. -/
@[grind =]
theorem mem_tracialLinearMapSubmodule_iff {f : A →ₗ[k] M} :
    f ∈ tracialLinearMapSubmodule k A M ↔ ∀ x y : A, f (x * y) = f (y * x) :=
  Iff.rfl

end TracialSubmodule

section TracialEquiv

variable (k A M : Type*) [CommRing k] [NonUnitalNonAssocRing A] [Module k A]
  [AddCommGroup M] [Module k M]

/-- Over a commutative ring `k`, precomposition with `cyclicQuotientMk k A` gives a canonical
`k`-linear equivalence between `cyclicQuotient k A →ₗ[k] M` and `tracialLinearMapSubmodule k A M`,
with inverse given by `cyclicQuotientLift`. -/
def cyclicQuotientLiftEquiv :
    (cyclicQuotient k A →ₗ[k] M) ≃ₗ[k] tracialLinearMapSubmodule k A M :=
  LinearEquiv.ofLinearMap
    { toFun := fun g ↦ ⟨g.comp (cyclicQuotientMk k A),
        mem_tracialLinearMapSubmodule_iff.mpr fun x y ↦
          congrArg g (cyclicQuotientMk_mul_comm x y)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }
    { toFun := fun f ↦ cyclicQuotientLift f.val (mem_tracialLinearMapSubmodule_iff.mp f.property)
      map_add' := fun _ _ ↦ cyclicQuotient_hom_ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ cyclicQuotient_hom_ext fun _ ↦ rfl }
    (LinearMap.ext fun f ↦ Subtype.ext <|
      cyclicQuotientLift_comp_mk f.val (mem_tracialLinearMapSubmodule_iff.mp f.property))
    (LinearMap.ext fun _ ↦ cyclicQuotient_hom_ext fun _ ↦ rfl)

variable {k A M}

/-- Explicit subtype formula for `TauCeti.cyclicQuotientLiftEquiv`. -/
theorem cyclicQuotientLiftEquiv_def (g : cyclicQuotient k A →ₗ[k] M) :
    cyclicQuotientLiftEquiv k A M g =
      ⟨g.comp (cyclicQuotientMk k A),
        mem_tracialLinearMapSubmodule_iff.mpr fun x y ↦
          congrArg g (cyclicQuotientMk_mul_comm x y)⟩ := by
  rfl

/-- The underlying `k`-linear map of `TauCeti.cyclicQuotientLiftEquiv k A M g` is
`g.comp (cyclicQuotientMk k A)`. -/
@[simp, grind =]
theorem cyclicQuotientLiftEquiv_apply (g : cyclicQuotient k A →ₗ[k] M) :
    (cyclicQuotientLiftEquiv k A M g : A →ₗ[k] M) = g.comp (cyclicQuotientMk k A) := by
  rfl

/-- Evaluating `(TauCeti.cyclicQuotientLiftEquiv k A M).symm` at a tracial linear map `f`
recovers the universal descent `TauCeti.cyclicQuotientLift` of `f`. -/
@[simp, grind =]
theorem cyclicQuotientLiftEquiv_symm_apply (f : tracialLinearMapSubmodule k A M) :
    (cyclicQuotientLiftEquiv k A M).symm f =
      cyclicQuotientLift f.val (mem_tracialLinearMapSubmodule_iff.mp f.property) := by
  rfl

end TracialEquiv

/-! ### Functoriality, inner invariance, commutativity, opposite rings, and products -/

section Functoriality

variable {k A B C F G E : Type*} [Ring k]
  [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [NonUnitalNonAssocRing C]
  [Module k A] [Module k B] [Module k C]

/-- Uniqueness of the induced map on cyclic quotients. -/
theorem eq_cyclicQuotientMap [FunLike F A B] [MulHomClass F A B] [LinearMapClass F k A B]
    (f : F) {h : cyclicQuotient k A →ₗ[k] cyclicQuotient k B}
    (hh : ∀ a : A, h (cyclicQuotientMk k A a) = cyclicQuotientMk k B (f a)) :
    h = cyclicQuotientMap k f :=
  cyclicQuotient_hom_ext fun a ↦ (hh a).trans (cyclicQuotientMap_mk k f a).symm

/-- Composition law for `cyclicQuotientMap` along composable multiplicative `k`-linear maps. -/
theorem cyclicQuotientMap_comp_of_apply {H : Type*}
    [FunLike F A B] [MulHomClass F A B] [LinearMapClass F k A B]
    [FunLike G B C] [MulHomClass G B C] [LinearMapClass G k B C]
    [FunLike H A C] [MulHomClass H A C] [LinearMapClass H k A C]
    (g : G) (f : F) (h : H) (hcomp : ∀ a : A, h a = g (f a)) :
    cyclicQuotientMap k h =
      (cyclicQuotientMap k g).comp (cyclicQuotientMap k f) :=
  cyclicQuotient_hom_ext fun a ↦ by
    simp [cyclicQuotientMk_def, hcomp]

/-- Auxiliary inverse `NonUnitalAlgHom` attached to a multiplicative `k`-linear equivalence. -/
private def invNonUnitalAlgHom [EquivLike E A B] [MulEquivClass E A B] [LinearEquivClass E k A B]
    (e : E) : B →ₙₐ[k] A where
  toFun := (LinearEquiv.ofClass e : A ≃ₗ[k] B).symm
  map_smul' := map_smul (LinearEquiv.ofClass e : A ≃ₗ[k] B).symm
  map_zero' := map_zero (LinearEquiv.ofClass e : A ≃ₗ[k] B).symm
  map_add' := map_add (LinearEquiv.ofClass e : A ≃ₗ[k] B).symm
  map_mul' x y := (MulEquivClass.toMulEquiv e).symm.map_mul' x y

/-- Functorial `k`-linear equivalence `A ⧸ [A, A]_k ≃ₗ[k] B ⧸ [B, B]_k` induced by any
multiplicative `k`-linear equivalence `e : A ≃ B`. -/
def cyclicQuotientCongr [EquivLike E A B] [MulEquivClass E A B] [LinearEquivClass E k A B]
    (e : E) :
    cyclicQuotient k A ≃ₗ[k] cyclicQuotient k B :=
  LinearEquiv.ofLinearMap
    (cyclicQuotientMap k e)
    (cyclicQuotientMap k (invNonUnitalAlgHom (k := k) e))
    (cyclicQuotient_hom_ext fun b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, cyclicQuotientMk_def,
        Submodule.mkQ_apply, cyclicQuotientMap_mk]
      exact congrArg (cyclicQuotientMk k B) (EquivLike.right_inv e b))
    (cyclicQuotient_hom_ext fun a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, cyclicQuotientMk_def,
        Submodule.mkQ_apply, cyclicQuotientMap_mk]
      exact congrArg (cyclicQuotientMk k A) (EquivLike.left_inv e a))

/-- Underlying `LinearMap` characterization of `TauCeti.cyclicQuotientCongr`. -/
theorem cyclicQuotientCongr_def [EquivLike E A B] [MulEquivClass E A B]
    [LinearEquivClass E k A B] (e : E) :
    (cyclicQuotientCongr (k := k) e : cyclicQuotient k A →ₗ[k] cyclicQuotient k B) =
      cyclicQuotientMap k e := by
  rfl

/-- `TauCeti.cyclicQuotientCongr e` sends the cyclic class of `a` to the cyclic class of
`e a`. -/
@[simp, grind =]
theorem cyclicQuotientCongr_mk [EquivLike E A B] [MulEquivClass E A B] [LinearEquivClass E k A B]
    (e : E) (a : A) :
    cyclicQuotientCongr (k := k) e (cyclicQuotientMk k A a) = cyclicQuotientMk k B (e a) := by
  exact cyclicQuotientMap_mk k e a

/-- `(TauCeti.cyclicQuotientCongr e).symm` sends the cyclic class of `b` to the cyclic class of
`EquivLike.inv e b`. -/
@[simp, grind =]
theorem cyclicQuotientCongr_symm_mk [EquivLike E A B] [MulEquivClass E A B]
    [LinearEquivClass E k A B] (e : E) (b : B) :
    (cyclicQuotientCongr (k := k) e).symm (cyclicQuotientMk k B b) =
      cyclicQuotientMk k A (EquivLike.inv e b) := by
  exact cyclicQuotientMap_mk k (invNonUnitalAlgHom (k := k) e) b

end Functoriality

section InnerAut

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- For any unit `u : Aˣ` and `x : A`, the difference `u * x * u⁻¹ - x` is the commutator
`(u * x) * u⁻¹ - u⁻¹ * (u * x)` and hence lies in `commutatorSubmodule k A`. -/
theorem conj_sub_self_mem_commutatorSubmodule (u : Aˣ) (x : A) :
    (u : A) * x * (↑u⁻¹ : A) - x ∈ commutatorSubmodule k A := by
  have h := mul_sub_mul_mem_commutatorSubmodule k A ((u : A) * x) (↑u⁻¹ : A)
  rwa [← mul_assoc (↑u⁻¹ : A), u.inv_mul, one_mul] at h

/-- Conjugation by a unit leaves cyclic classes invariant. -/
@[simp, grind =]
theorem cyclicQuotientMk_conj (u : Aˣ) (x : A) :
    cyclicQuotientMk k A ((u : A) * x * (↑u⁻¹ : A)) = cyclicQuotientMk k A x :=
  cyclicQuotientMk_eq_iff.mpr (conj_sub_self_mem_commutatorSubmodule u x)

/-- Every inner `k`-algebra automorphism acts as the identity on `cyclicQuotient k A`. -/
theorem cyclicQuotientCongr_eq_refl_of_mem_innerAlgAut {φ : A ≃ₐ[k] A}
    (hφ : φ ∈ innerAlgAut k A) :
    cyclicQuotientCongr (k := k) φ = LinearEquiv.refl k (cyclicQuotient k A) := by
  obtain ⟨u, hu⟩ := (mem_innerAlgAut_iff k A φ).mp hφ
  exact LinearEquiv.toLinearMap_injective <| cyclicQuotient_hom_ext fun x ↦ by simp [hu x]

variable (k A) in
/-- The natural group homomorphism from `A ≃ₐ[k] A` to `k`-linear automorphisms of
`cyclicQuotient k A`. -/
def algAutToCyclicQuotientAut :
    (A ≃ₐ[k] A) →* (cyclicQuotient k A ≃ₗ[k] cyclicQuotient k A) where
  toFun φ := cyclicQuotientCongr (k := k) φ
  map_one' := LinearEquiv.toLinearMap_injective <| cyclicQuotient_hom_ext fun _ ↦ by simp
  map_mul' φ ψ := LinearEquiv.toLinearMap_injective <| cyclicQuotient_hom_ext fun x ↦ by
    simp [AlgEquiv.mul_apply, mul_apply_eq_comp]

/-- Explicit evaluation formula for `TauCeti.algAutToCyclicQuotientAut`. -/
@[simp, grind =]
theorem algAutToCyclicQuotientAut_apply (φ : A ≃ₐ[k] A) :
    algAutToCyclicQuotientAut k A φ = cyclicQuotientCongr (k := k) φ := by
  rfl

variable (k A) in
/-- The group homomorphism `OuterAlgAut k A →* (cyclicQuotient k A ≃ₗ[k] cyclicQuotient k A)`
descended from `algAutToCyclicQuotientAut` modulo inner automorphisms. -/
def outerAlgAutToCyclicQuotientAut :
    OuterAlgAut k A →* (cyclicQuotient k A ≃ₗ[k] cyclicQuotient k A) :=
  QuotientGroup.lift (innerAlgAut k A) (algAutToCyclicQuotientAut k A) fun φ hφ ↦ by
    rw [MonoidHom.mem_ker, algAutToCyclicQuotientAut_apply]
    exact cyclicQuotientCongr_eq_refl_of_mem_innerAlgAut hφ

/-- Explicit `QuotientGroup.lift` definition of `TauCeti.outerAlgAutToCyclicQuotientAut`. -/
theorem outerAlgAutToCyclicQuotientAut_def :
    outerAlgAutToCyclicQuotientAut k A =
      QuotientGroup.lift (innerAlgAut k A) (algAutToCyclicQuotientAut k A) (fun φ hφ ↦ by
        rw [MonoidHom.mem_ker, algAutToCyclicQuotientAut_apply]
        exact cyclicQuotientCongr_eq_refl_of_mem_innerAlgAut hφ) := by
  rfl

/-- On the quotient class `QuotientGroup.mk φ`, `TauCeti.outerAlgAutToCyclicQuotientAut k A` acts
via `TauCeti.cyclicQuotientCongr φ`. -/
@[simp, grind =]
theorem outerAlgAutToCyclicQuotientAut_mk (φ : A ≃ₐ[k] A) :
    outerAlgAutToCyclicQuotientAut k A (QuotientGroup.mk φ) = cyclicQuotientCongr (k := k) φ := by
  rfl

/-- Uniqueness of the outer automorphism representation on `cyclicQuotient k A`. -/
theorem eq_outerAlgAutToCyclicQuotientAut
    {Ψ : OuterAlgAut k A →* (cyclicQuotient k A ≃ₗ[k] cyclicQuotient k A)}
    (hΨ : ∀ φ : A ≃ₐ[k] A, Ψ (QuotientGroup.mk φ) = cyclicQuotientCongr (k := k) φ) :
    Ψ = outerAlgAutToCyclicQuotientAut k A :=
  MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun φ ↦ hΨ φ

end InnerAut

section CommutativeSemiring

variable {k A : Type*} [Semiring k] [NonUnitalNonAssocRing A] [Module k A]

/-- Over any semiring `k`, the commutator submodule `[A, A]_k` vanishes if and only if
multiplication in `A` is commutative. -/
@[grind =]
theorem commutatorSubmodule_eq_bot_iff :
    commutatorSubmodule k A = ⊥ ↔ ∀ x y : A, x * y = y * x := by
  simpa [LinearMap.ker_id] using commutatorSubmodule_le_ker_iff (LinearMap.id : A →ₗ[k] A)

end CommutativeSemiring

section Opposite

variable (k A : Type*) [Ring k] [NonUnitalNonAssocRing A] [Module k A]

variable {k A} in
/-- An element `op a` belongs to `[Aᵐᵒᵖ, Aᵐᵒᵖ]_k` if and only if `a` belongs to `[A, A]_k`. -/
@[simp, grind =]
theorem op_mem_commutatorSubmodule_iff {a : A} :
    MulOpposite.op a ∈ commutatorSubmodule k Aᵐᵒᵖ ↔ a ∈ commutatorSubmodule k A := by
  constructor
  · intro ha
    have hf : commutatorSubmodule k Aᵐᵒᵖ ≤
        LinearMap.ker ((cyclicQuotientMk k A).comp
          (MulOpposite.opLinearEquiv k).symm.toLinearMap) :=
      (commutatorSubmodule_le_ker_iff _).mpr fun x y ↦
        cyclicQuotientMk_mul_comm (MulOpposite.unop y) (MulOpposite.unop x)
    exact cyclicQuotientMk_eq_zero_iff.mp (hf ha)
  · intro ha
    have hg : commutatorSubmodule k A ≤
        LinearMap.ker ((cyclicQuotientMk k Aᵐᵒᵖ).comp
          (MulOpposite.opLinearEquiv k).toLinearMap) :=
      (commutatorSubmodule_le_ker_iff _).mpr fun x y ↦
        cyclicQuotientMk_mul_comm (MulOpposite.op y) (MulOpposite.op x)
    exact cyclicQuotientMk_eq_zero_iff.mp (hg ha)

/-- Canonical `k`-linear isomorphism `(Aᵐᵒᵖ) ⧸ [Aᵐᵒᵖ, Aᵐᵒᵖ]_k ≃ₗ[k] A ⧸ [A, A]_k` sending the
class of `op a` to the class of `a`. -/
def cyclicQuotientOpEquiv : cyclicQuotient k Aᵐᵒᵖ ≃ₗ[k] cyclicQuotient k A :=
  LinearEquiv.ofLinearMap
    (cyclicQuotientLift
      ((cyclicQuotientMk k A).comp (MulOpposite.opLinearEquiv k).symm.toLinearMap)
      fun x y ↦ cyclicQuotientMk_mul_comm (MulOpposite.unop y) (MulOpposite.unop x))
    (cyclicQuotientLift
      ((cyclicQuotientMk k Aᵐᵒᵖ).comp (MulOpposite.opLinearEquiv k).toLinearMap)
      fun x y ↦ cyclicQuotientMk_mul_comm (MulOpposite.op y) (MulOpposite.op x))
    (cyclicQuotient_hom_ext fun _ ↦ rfl)
    (cyclicQuotient_hom_ext fun _ ↦ rfl)

variable {k A}

/-- Underlying `LinearMap` characterization of `TauCeti.cyclicQuotientOpEquiv`. -/
theorem cyclicQuotientOpEquiv_def :
    (cyclicQuotientOpEquiv k A : cyclicQuotient k Aᵐᵒᵖ →ₗ[k] cyclicQuotient k A) =
      cyclicQuotientLift
        ((cyclicQuotientMk k A).comp (MulOpposite.opLinearEquiv k).symm.toLinearMap)
        (fun x y ↦ cyclicQuotientMk_mul_comm (MulOpposite.unop y) (MulOpposite.unop x)) := by
  rfl

/-- `TauCeti.cyclicQuotientOpEquiv k A` sends the cyclic class of `MulOpposite.op a` to the
cyclic class of `a`. -/
@[simp, grind =]
theorem cyclicQuotientOpEquiv_mk (a : A) :
    cyclicQuotientOpEquiv k A (cyclicQuotientMk k Aᵐᵒᵖ (MulOpposite.op a)) =
      cyclicQuotientMk k A a := by
  rfl

/-- `(TauCeti.cyclicQuotientOpEquiv k A).symm` sends the cyclic class of `a` to the cyclic class
of `MulOpposite.op a`. -/
@[simp, grind =]
theorem cyclicQuotientOpEquiv_symm_mk (a : A) :
    (cyclicQuotientOpEquiv k A).symm (cyclicQuotientMk k A a) =
      cyclicQuotientMk k Aᵐᵒᵖ (MulOpposite.op a) := by
  rfl

end Opposite

section ProdSemiring

variable {k A B : Type*} [Semiring k]
  [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module k A] [Module k B]

/-- On a direct product `A × B` (without unitality or associativity assumptions), a pair belongs
to `[A × B, A × B]_k` if and only if its components belong to `[A, A]_k` and `[B, B]_k`. -/
@[simp, grind =]
theorem mem_commutatorSubmodule_prod_iff {p : A × B} :
    p ∈ commutatorSubmodule k (A × B) ↔
      p.1 ∈ commutatorSubmodule k A ∧ p.2 ∈ commutatorSubmodule k B := by
  constructor
  · intro hp
    exact ⟨map_mem_commutatorSubmodule (NonUnitalAlgHom.fst k A B) hp,
      map_mem_commutatorSubmodule (NonUnitalAlgHom.snd k A B) hp⟩
  · rintro ⟨hp₁, hp₂⟩
    have h₁ := map_mem_commutatorSubmodule (NonUnitalAlgHom.inl k A B) hp₁
    have h₂ := map_mem_commutatorSubmodule (NonUnitalAlgHom.inr k A B) hp₂
    simpa using add_mem h₁ h₂

end ProdSemiring

section ProdRing

variable (k A B : Type*) [Ring k]
  [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module k A] [Module k B]

/-- Canonical `k`-linear direct-product decomposition
`(A × B) ⧸ [A × B, A × B]_k ≃ₗ[k] (A ⧸ [A, A]_k) × (B ⧸ [B, B]_k)` for not necessarily unital or
associative rings `A` and `B`. -/
def cyclicQuotientProdEquiv :
    cyclicQuotient k (A × B) ≃ₗ[k] cyclicQuotient k A × cyclicQuotient k B :=
  LinearEquiv.ofLinearMap
    ((cyclicQuotientMap k (NonUnitalAlgHom.fst k A B)).prod
      (cyclicQuotientMap k (NonUnitalAlgHom.snd k A B)))
    ((cyclicQuotientMap k (NonUnitalAlgHom.inl k A B)).coprod
      (cyclicQuotientMap k (NonUnitalAlgHom.inr k A B)))
    (LinearMap.ext fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨a, rfl⟩ := cyclicQuotientMk_surjective k A q₁
      obtain ⟨b, rfl⟩ := cyclicQuotientMk_surjective k B q₂
      refine Prod.ext ?_ ?_
      · change cyclicQuotientMap k (NonUnitalAlgHom.fst k A B)
            (cyclicQuotientMap k (NonUnitalAlgHom.inl k A B) (cyclicQuotientMk k A a) +
              cyclicQuotientMap k (NonUnitalAlgHom.inr k A B) (cyclicQuotientMk k B b)) =
          cyclicQuotientMk k A a
        simp [cyclicQuotientMk_def, ← Submodule.Quotient.mk_add]
      · change cyclicQuotientMap k (NonUnitalAlgHom.snd k A B)
            (cyclicQuotientMap k (NonUnitalAlgHom.inl k A B) (cyclicQuotientMk k A a) +
              cyclicQuotientMap k (NonUnitalAlgHom.inr k A B) (cyclicQuotientMk k B b)) =
          cyclicQuotientMk k B b
        simp [cyclicQuotientMk_def, ← Submodule.Quotient.mk_add])
    (cyclicQuotient_hom_ext fun p ↦ by
      change cyclicQuotientMap k (NonUnitalAlgHom.inl k A B)
            (cyclicQuotientMap k (NonUnitalAlgHom.fst k A B) (cyclicQuotientMk k (A × B) p)) +
          cyclicQuotientMap k (NonUnitalAlgHom.inr k A B)
            (cyclicQuotientMap k (NonUnitalAlgHom.snd k A B) (cyclicQuotientMk k (A × B) p)) =
        cyclicQuotientMk k (A × B) p
      simp [cyclicQuotientMk_def, ← Submodule.Quotient.mk_add])

variable {k A B}

/-- Underlying `LinearMap` characterization of `TauCeti.cyclicQuotientProdEquiv`. -/
theorem cyclicQuotientProdEquiv_def :
    (cyclicQuotientProdEquiv k A B :
        cyclicQuotient k (A × B) →ₗ[k] cyclicQuotient k A × cyclicQuotient k B) =
      (cyclicQuotientMap k (NonUnitalAlgHom.fst k A B)).prod
        (cyclicQuotientMap k (NonUnitalAlgHom.snd k A B)) := by
  rfl

/-- `TauCeti.cyclicQuotientProdEquiv k A B` sends the cyclic class of `p : A × B` to the pair of
component cyclic classes. -/
@[simp, grind =]
theorem cyclicQuotientProdEquiv_mk (p : A × B) :
    cyclicQuotientProdEquiv k A B (cyclicQuotientMk k (A × B) p) =
      (cyclicQuotientMk k A p.1, cyclicQuotientMk k B p.2) := by
  exact Prod.ext (cyclicQuotientMap_mk k (NonUnitalAlgHom.fst k A B) p)
    (cyclicQuotientMap_mk k (NonUnitalAlgHom.snd k A B) p)

/-- `(TauCeti.cyclicQuotientProdEquiv k A B).symm` sends a pair of cyclic classes of `a` and `b`
to the cyclic class of `(a, b)`. -/
@[simp, grind =]
theorem cyclicQuotientProdEquiv_symm_mk (a : A) (b : B) :
    (cyclicQuotientProdEquiv k A B).symm (cyclicQuotientMk k A a, cyclicQuotientMk k B b) =
      cyclicQuotientMk k (A × B) (a, b) := by
  change cyclicQuotientMap k (NonUnitalAlgHom.inl k A B) (cyclicQuotientMk k A a) +
      cyclicQuotientMap k (NonUnitalAlgHom.inr k A B) (cyclicQuotientMk k B b) =
    cyclicQuotientMk k (A × B) (a, b)
  simp [cyclicQuotientMk_def, ← Submodule.Quotient.mk_add]

end ProdRing

/-! ### Canonical center action on the cyclic quotient -/

section CenterAction

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Left multiplication by an element of `Subalgebra.center k A` preserves the commutator
submodule `[A, A]_k`. -/
theorem mul_mem_commutatorSubmodule_of_mem_center {z : A} (hz : z ∈ Subalgebra.center k A)
    {c : A} (hc : c ∈ commutatorSubmodule k A) :
    z * c ∈ commutatorSubmodule k A := by
  have hle : commutatorSubmodule k A ≤
      LinearMap.ker ((cyclicQuotientMk k A).comp (LinearMap.mulLeft k z)) := by
    refine (commutatorSubmodule_le_ker_iff _).mpr fun x y ↦ ?_
    calc
      cyclicQuotientMk k A (z * (x * y))
          = cyclicQuotientMk k A ((z * x) * y) := by rw [mul_assoc]
      _ = cyclicQuotientMk k A (y * (z * x)) := cyclicQuotientMk_mul_comm (z * x) y
      _ = cyclicQuotientMk k A (z * (y * x)) := by
        rw [← mul_assoc, Subalgebra.mem_center_iff.mp hz y, mul_assoc]
  exact cyclicQuotientMk_eq_zero_iff.mp (hle hc)

variable (k A) in
/-- Left multiplication by central elements of `A` descends to a canonical unital `k`-algebra
homomorphism `Subalgebra.center k A →ₐ[k] Module.End k (cyclicQuotient k A)`. -/
def centerToEndCyclicQuotient :
    Subalgebra.center k A →ₐ[k] Module.End k (cyclicQuotient k A) where
  toFun z := Submodule.mapQ (commutatorSubmodule k A) (commutatorSubmodule k A)
    (LinearMap.mulLeft k (z : A)) fun _ hc ↦ mul_mem_commutatorSubmodule_of_mem_center z.property hc
  map_one' := cyclicQuotient_hom_ext fun x ↦ by
    change cyclicQuotientMk k A ((1 : A) * x) = cyclicQuotientMk k A x
    rw [one_mul]
  map_mul' z₁ z₂ := cyclicQuotient_hom_ext fun x ↦ by
    change cyclicQuotientMk k A (((z₁ : A) * (z₂ : A)) * x) =
      cyclicQuotientMk k A ((z₁ : A) * ((z₂ : A) * x))
    rw [mul_assoc]
  map_zero' := cyclicQuotient_hom_ext fun x ↦ by
    change cyclicQuotientMk k A ((0 : A) * x) = 0
    rw [zero_mul, map_zero]
  map_add' z₁ z₂ := cyclicQuotient_hom_ext fun x ↦ by
    change cyclicQuotientMk k A (((z₁ : A) + (z₂ : A)) * x) =
      cyclicQuotientMk k A ((z₁ : A) * x) + cyclicQuotientMk k A ((z₂ : A) * x)
    rw [add_mul, map_add]
  commutes' r := cyclicQuotient_hom_ext fun x ↦ by
    change cyclicQuotientMk k A (algebraMap k A r * x) = r • cyclicQuotientMk k A x
    rw [← Algebra.smul_def, map_smul]

/-- Explicit `Submodule.mapQ` formula for `TauCeti.centerToEndCyclicQuotient`. -/
theorem centerToEndCyclicQuotient_def (z : Subalgebra.center k A) :
    centerToEndCyclicQuotient k A z =
      Submodule.mapQ (commutatorSubmodule k A) (commutatorSubmodule k A)
        (LinearMap.mulLeft k (z : A))
        (fun _ hc ↦ mul_mem_commutatorSubmodule_of_mem_center z.property hc) := by
  rfl

/-- Central elements act on cyclic classes via left multiplication on representatives. -/
@[simp, grind =]
theorem centerToEndCyclicQuotient_apply_mk (z : Subalgebra.center k A) (a : A) :
    centerToEndCyclicQuotient k A z (cyclicQuotientMk k A a) =
      cyclicQuotientMk k A ((z : A) * a) := by
  rfl

end CenterAction

end TauCeti

/-! ### Matrix commutator--trace kernel and Morita trace isomorphism -/

namespace Matrix

section ElementaryCommutators

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k]

/-- Every off-diagonal elementary matrix `Matrix.single i j r` (`i ≠ j`) is a matrix commutator
`E_{ii}(1) E_{ij}(r) - E_{ij}(r) E_{ii}(1)` and hence belongs to
`TauCeti.commutatorSubmodule k (Matrix n n k)`. -/
theorem single_mem_commutatorSubmodule_of_ne {i j : n} (hij : i ≠ j) (r : k) :
    Matrix.single i j r ∈ TauCeti.commutatorSubmodule k (Matrix n n k) := by
  have h := TauCeti.mul_sub_mul_mem_commutatorSubmodule k (Matrix n n k)
    (Matrix.single i i 1) (Matrix.single i j r)
  simpa [hij.symm] using h

/-- Any difference `Matrix.single i i r - Matrix.single j j r` of diagonal elementary matrices is
the matrix commutator `E_{ij}(r) E_{ji}(1) - E_{ji}(1) E_{ij}(r)` and hence belongs to
`TauCeti.commutatorSubmodule k (Matrix n n k)`. -/
theorem single_sub_single_mem_commutatorSubmodule (i j : n) (r : k) :
    Matrix.single i i r - Matrix.single j j r ∈
      TauCeti.commutatorSubmodule k (Matrix n n k) := by
  have h := TauCeti.mul_sub_mul_mem_commutatorSubmodule k (Matrix n n k)
    (Matrix.single i j r) (Matrix.single j i 1)
  simpa using h

end ElementaryCommutators

section TraceKernel

variable {n k : Type*} [Fintype n] [CommRing k]

variable (n k) in
/-- Over any commutative ring `k` and any finite index type `n` (empty or nonempty), the
commutator submodule `[M_n(k), M_n(k)]_k` equals the kernel of `Matrix.traceLinearMap n k k`. -/
theorem commutatorSubmodule_eq_ker_traceLinearMap :
    TauCeti.commutatorSubmodule k (Matrix n n k) = LinearMap.ker (Matrix.traceLinearMap n k k) := by
  classical
  refine le_antisymm
    ((TauCeti.commutatorSubmodule_le_ker_iff (Matrix.traceLinearMap n k k)).mpr
      Matrix.trace_mul_comm) fun X hX ↦ ?_
  rcases isEmpty_or_nonempty n with hE | hne
  · rw [Subsingleton.elim X 0]
    exact Submodule.zero_mem _
  · obtain ⟨i₀⟩ := hne
    rw [LinearMap.mem_ker, traceLinearMap_apply] at hX
    have hdecomp : X =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, Matrix.single i j (X i j)) +
          (∑ i : n, (Matrix.single i i (X i i) - Matrix.single i₀ i₀ (X i i))) +
          Matrix.single i₀ i₀ X.trace := by
      have hdiag : (∑ i : n, Matrix.single i₀ i₀ (X i i)) = Matrix.single i₀ i₀ X.trace :=
        (map_sum
          ({ toFun := Matrix.single i₀ i₀
             map_zero' := single_zero i₀ i₀
             map_add' := single_add i₀ i₀ } : k →+ Matrix n n k)
          (fun i ↦ X i i) Finset.univ).symm
      calc
        X = ∑ i : n, ∑ j : n, Matrix.single i j (X i j) := matrix_eq_sum_single X
        _ = ∑ i : n, (Matrix.single i i (X i i) +
              ∑ j ∈ Finset.univ.erase i, Matrix.single i j (X i j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        _ = (∑ i : n, Matrix.single i i (X i i)) +
              ∑ i : n, ∑ j ∈ Finset.univ.erase i, Matrix.single i j (X i j) :=
            Finset.sum_add_distrib
        _ = (∑ i : n, ∑ j ∈ Finset.univ.erase i, Matrix.single i j (X i j)) +
              (∑ i : n, (Matrix.single i i (X i i) - Matrix.single i₀ i₀ (X i i))) +
              ∑ i : n, Matrix.single i₀ i₀ (X i i) := by
            rw [Finset.sum_sub_distrib]
            abel
        _ = _ := by rw [hdiag]
    rw [hdecomp, hX, single_zero, add_zero]
    refine add_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j hj ↦
        single_mem_commutatorSubmodule_of_ne (Finset.ne_of_mem_erase hj).symm (X i j))
      (Submodule.sum_mem _ fun i _ ↦
        single_sub_single_mem_commutatorSubmodule i i₀ (X i i))

/-- A square matrix over a commutative ring `k` is a `k`-linear combination of matrix commutators
if and only if its trace is zero. -/
@[simp, grind =]
theorem mem_commutatorSubmodule_iff_trace_eq_zero {X : Matrix n n k} :
    X ∈ TauCeti.commutatorSubmodule k (Matrix n n k) ↔ X.trace = 0 := by
  rw [commutatorSubmodule_eq_ker_traceLinearMap, LinearMap.mem_ker, traceLinearMap_apply]

end TraceKernel

section MoritaTraceEquiv

variable (n k : Type*) [Fintype n] [Nonempty n] [CommRing k]

/-- Auxiliary `k`-linear diagonal inclusion `r ↦ r E_{i₀ i₀}`. -/
private def singleDiagLinearMap [DecidableEq n] (i₀ : n) : k →ₗ[k] Matrix n n k where
  toFun r := Matrix.single i₀ i₀ r
  map_add' r s := single_add i₀ i₀ r s
  map_smul' c r := by
    ext a b
    simp [single]

/-- **Morita trace isomorphism for matrix cyclic quotients**: when `n` is nonempty, the matrix
trace descends to a canonical `k`-linear equivalence
`TauCeti.cyclicQuotient k (Matrix n n k) ≃ₗ[k] k`. -/
noncomputable def cyclicQuotientTraceEquiv :
    TauCeti.cyclicQuotient k (Matrix n n k) ≃ₗ[k] k := by
  classical
  let i₀ : n := Classical.arbitrary n
  exact LinearEquiv.ofLinearMap
    (TauCeti.cyclicQuotientLift (Matrix.traceLinearMap n k k) Matrix.trace_mul_comm)
    ((TauCeti.cyclicQuotientMk k (Matrix n n k)).comp (singleDiagLinearMap n k i₀))
    (LinearMap.ext fun r ↦ Matrix.trace_single_eq_same i₀ r)
    (TauCeti.cyclicQuotient_hom_ext fun X ↦
      TauCeti.cyclicQuotientMk_eq_iff.mpr <|
        mem_commutatorSubmodule_iff_trace_eq_zero.mpr <| by
          change (Matrix.single i₀ i₀ X.trace - X).trace = 0
          rw [trace_sub, trace_single_eq_same, sub_self])

variable {n k}

/-- Underlying `LinearMap` characterization of `Matrix.cyclicQuotientTraceEquiv`. -/
theorem cyclicQuotientTraceEquiv_def :
    (cyclicQuotientTraceEquiv n k : TauCeti.cyclicQuotient k (Matrix n n k) →ₗ[k] k) =
      TauCeti.cyclicQuotientLift (Matrix.traceLinearMap n k k) Matrix.trace_mul_comm := by
  classical
  simp only [cyclicQuotientTraceEquiv]
  rfl

/-- `Matrix.cyclicQuotientTraceEquiv` evaluates on the cyclic class of `X` to `X.trace`. -/
@[simp, grind =]
theorem cyclicQuotientTraceEquiv_mk (X : Matrix n n k) :
    cyclicQuotientTraceEquiv n k (TauCeti.cyclicQuotientMk k (Matrix n n k) X) = X.trace := by
  change (cyclicQuotientTraceEquiv n k : TauCeti.cyclicQuotient k (Matrix n n k) →ₗ[k] k)
      (TauCeti.cyclicQuotientMk k (Matrix n n k) X) = X.trace
  rw [cyclicQuotientTraceEquiv_def]
  rfl

/-- For every choice of index `i₀ : n`, the inverse of `cyclicQuotientTraceEquiv n k` sends
`r : k` to the cyclic class of the elementary matrix `Matrix.single i₀ i₀ r`. -/
theorem cyclicQuotientTraceEquiv_symm_eq_mk_single [DecidableEq n] (i₀ : n) (r : k) :
    (cyclicQuotientTraceEquiv n k).symm r =
      TauCeti.cyclicQuotientMk k (Matrix n n k) (Matrix.single i₀ i₀ r) := by
  apply (cyclicQuotientTraceEquiv n k).injective
  rw [LinearEquiv.apply_symm_apply, cyclicQuotientTraceEquiv_mk, trace_single_eq_same]

end MoritaTraceEquiv

/-! ### Characteristic-two and rational matrix commutator witnesses -/

/-- Over `ZMod 2`, the `2 × 2` identity matrix has trace `2 = 0` and therefore belongs to the
commutator submodule `[M_2(𝔽_2), M_2(𝔽_2)]_{𝔽_2}`. -/
theorem one_mem_commutatorSubmodule_fin_two_zmod_two :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      TauCeti.commutatorSubmodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  rw [mem_commutatorSubmodule_iff_trace_eq_zero, trace_one, Fintype.card_fin]
  rfl

/-- Over `ℚ`, the off-diagonal elementary matrix `E_{01}(1)` belongs to
`[M_2(ℚ), M_2(ℚ)]_ℚ`. -/
theorem single_zero_one_mem_commutatorSubmodule_fin_two_rat :
    Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∈
      TauCeti.commutatorSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  single_mem_commutatorSubmodule_of_ne (by decide) 1

/-- Over `ℚ`, the `2 × 2` identity matrix has trace `2 ≠ 0` and therefore does not belong to
`[M_2(ℚ), M_2(ℚ)]_ℚ`. -/
theorem one_notMem_commutatorSubmodule_fin_two_rat :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉
      TauCeti.commutatorSubmodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  simp

end Matrix
