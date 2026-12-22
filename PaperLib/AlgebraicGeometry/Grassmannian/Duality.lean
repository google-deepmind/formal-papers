module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Grassmannian
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.LinearAlgebra.Dual.Rank
import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Tautological Splittings, Module Functoriality, and Grassmann Biduality

This module develops tautological direct-summand splittings, boundary rank classifications,
covariant isomorphism transport, surjective-pullback closed immersions, direct-sum products,
the locally free direct-summand characterization, and Grassmann biduality for Grothendieck's
quotient Grassmannian `Module.Grassmannian R M k` (`G(k, M; R)`) over arbitrary commutative rings:

- **Boundary points and functorial constructions**: `top` ($M \in \mathrm{Gr}_0(M; R)$), `bot`
  ($\bot \in \mathrm{Gr}_n(M; R)$), linear congruence `congr`, surjective pullback
  `comapOfSurjective`, and direct-sum product `prod`, all commuting with base change (`congr_map`,
  `comapEquivOfSurjective`, `map_comapOfSurjective`, `prod_injective`, `prod_map`).
- **Tautological splittings and boundary ranks**: quotient section `mkQSection`, inclusion
  retraction `subtypeRetraction`, complement existence `exists_isCompl`, stalk-rank additivity
  `rankAtStalk_toSubmodule_add`, boundary uniqueness (`instUniqueOfSubsingleton`,
  `instUniqueZero`, `uniqueOfRankEq`), over-rank emptiness `isEmpty_of_rankAtStalk_lt`, and free
  nonemptiness `nonempty_iff_le_of_basis`.
- **Direct-summand characterization and Grassmann biduality**: `directSummandEquiv` and
  `dualEquiv : G(k, M; R) ≃ G(l, Module.Dual R M; R)` for finite projective $M$ of constant stalk
  rank $k + l$, base-change compatibility `dual_map`, and integral coordinate witnesses
  `intCoordPlane0` and `intCoordPlane1`.

## Main declarations

- `PaperLib.Module.Grassmannian.top`, `PaperLib.Module.Grassmannian.bot`,
  `PaperLib.Module.Grassmannian.congr`, `PaperLib.Module.Grassmannian.comapOfSurjective`,
  `PaperLib.Module.Grassmannian.prod`
- `PaperLib.Module.Grassmannian.mkQSection`, `PaperLib.Module.Grassmannian.subtypeRetraction`,
  `PaperLib.Module.Grassmannian.exists_isCompl`,
  `PaperLib.Module.Grassmannian.instFiniteToSubmodule`,
  `PaperLib.Module.Grassmannian.instProjectiveToSubmodule`,
  `PaperLib.Module.Grassmannian.rankAtStalk_toSubmodule_add`
- `PaperLib.Module.Grassmannian.instUniqueOfSubsingleton`,
  `PaperLib.Module.Grassmannian.instUniqueZero`, `PaperLib.Module.Grassmannian.uniqueOfRankEq`,
  `PaperLib.Module.Grassmannian.isEmpty_of_rankAtStalk_lt`,
  `PaperLib.Module.Grassmannian.nonempty_iff_le_of_basis`,
  `PaperLib.Module.Grassmannian.nonempty_iff_le_of_fin_basis`
- `PaperLib.Module.Grassmannian.congr_map`,
  `PaperLib.Module.Grassmannian.comapEquivOfSurjective`,
  `PaperLib.Module.Grassmannian.map_comapOfSurjective`,
  `PaperLib.Module.Grassmannian.prod_injective`, `PaperLib.Module.Grassmannian.prod_map`
- `PaperLib.Module.Grassmannian.directSummandEquiv`, `PaperLib.Module.Grassmannian.dual`,
  `PaperLib.Module.Grassmannian.dualEquiv`, `PaperLib.Module.Grassmannian.dual_map`
- `PaperLib.Module.Grassmannian.intCoordPlane0`, `PaperLib.Module.Grassmannian.intCoordPlane1`,
  `PaperLib.Module.Grassmannian.intCoordPlane0_ne_intCoordPlane1`,
  `PaperLib.Module.Grassmannian.dual_intCoordPlane0_ne_dual_intCoordPlane1`
-/

public section

universe u v w

open TensorProduct hiding ext
open Module Module.Grassmannian

namespace PaperLib.Module.Grassmannian

section Top

/-- The top submodule `⊤ : Submodule R M` as a point of the rank-`0` Grassmannian `G(0, M; R)`,
whose quotient `M ⧸ ⊤` is subsingleton and hence finite projective of constant stalk rank `0`. -/
def top (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] : G(0, M; R) where
  toSubmodule := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by simp [rankAtStalk_eq_zero_of_subsingleton]

/-- The underlying submodule of `top R M` is `⊤`. -/
@[simp, grind =]
theorem toSubmodule_top (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    (top R M).toSubmodule = ⊤ := by rfl

end Top

section Constructions

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- For a finite projective `R`-module `M` of constant stalk rank `n`, the bottom submodule
`⊥ : Submodule R M` defines a point of `G(n, M; R)` via `M ⧸ ⊥ ≃ₗ[R] M`. -/
def bot {n : ℕ} [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = n) : G(n, M; R) where
  toSubmodule := ⊥
  finite_quotient := Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  projective_quotient := Module.Projective.of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  rankAtStalk_eq p := by rw [rankAtStalk_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl), hM p]

/-- The underlying submodule of `bot hM` is `⊥`. -/
@[simp, grind =]
theorem toSubmodule_bot {n : ℕ} [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = n) :
    (bot hM).toSubmodule = ⊥ := by rfl

/-- Covariant bijection `G(k, M; R) ≃ G(k, M'; R)` induced by an `R`-linear equivalence
`e : M ≃ₗ[R] M'`, sending `N` to `N.map e` with inverse sending `N'` to `N'.map e.symm`. -/
def congr {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    G(k, M; R) ≃ G(k, M'; R) where
  toFun N :=
    have eqv := Submodule.Quotient.equiv N.toSubmodule (N.toSubmodule.map e.toLinearMap) e rfl
    { toSubmodule := N.toSubmodule.map e.toLinearMap
      finite_quotient := Module.Finite.equiv eqv
      projective_quotient := Module.Projective.of_equiv eqv
      rankAtStalk_eq p := by rw [← rankAtStalk_eq_of_equiv eqv, N.rankAtStalk_eq p] }
  invFun N' :=
    have eqv := Submodule.Quotient.equiv N'.toSubmodule
      (N'.toSubmodule.map e.symm.toLinearMap) e.symm rfl
    { toSubmodule := N'.toSubmodule.map e.symm.toLinearMap
      finite_quotient := Module.Finite.equiv eqv
      projective_quotient := Module.Projective.of_equiv eqv
      rankAtStalk_eq p := by rw [← rankAtStalk_eq_of_equiv eqv, N'.rankAtStalk_eq p] }
  left_inv N := by ext x; simp
  right_inv N' := by ext x; simp

/-- The underlying submodule of `congr e N` is the image `N.toSubmodule.map e.toLinearMap`. -/
@[simp, grind =]
theorem toSubmodule_congr {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    (N : G(k, M; R)) : (congr e N).toSubmodule = N.toSubmodule.map e.toLinearMap := by rfl

/-- The inverse of `congr e` is `congr e.symm`. -/
@[simp]
theorem congr_symm {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    (congr (k := k) e).symm = congr e.symm := by rfl

/-- Linear congruence along `LinearEquiv.refl R M` is the identity equivalence. -/
@[simp]
theorem congr_refl : congr (k := k) (LinearEquiv.refl R M) = Equiv.refl G(k, M; R) := by
  ext N x; simp

/-- Linear congruence on Grassmannians respects composition of linear equivalences. -/
theorem congr_trans {M' M'' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup M''] [Module R M''] (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') :
    congr (k := k) (e.trans e') = (congr e).trans (congr e') := by
  ext N x; simp

/-- Surjective pullback of a Grassmannian point `N ∈ G(k, M; R)` along a surjective linear map
`π : M' →ₗ[R] M`, sending `N` to `N.comap π ∈ G(k, M'; R)`. -/
noncomputable def comapOfSurjective {M' : Type*} [AddCommGroup M'] [Module R M']
    (π : M' →ₗ[R] M) (hπ : Function.Surjective π) (N : G(k, M; R)) : G(k, M'; R) :=
  have eqv : (M' ⧸ N.toSubmodule.comap π) ≃ₗ[R] (M ⧸ N.toSubmodule) :=
    (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
      ((N.toSubmodule.mkQ ∘ₗ π).quotKerEquivOfSurjective (N.toSubmodule.mkQ_surjective.comp hπ))
  { toSubmodule := N.toSubmodule.comap π
    finite_quotient := Module.Finite.equiv eqv.symm
    projective_quotient := Module.Projective.of_equiv eqv.symm
    rankAtStalk_eq p := by rw [rankAtStalk_eq_of_equiv eqv, N.rankAtStalk_eq p] }

/-- The underlying submodule of `comapOfSurjective π hπ N` is the preimage
`N.toSubmodule.comap π`. -/
@[simp, grind =]
theorem toSubmodule_comapOfSurjective {M' : Type*} [AddCommGroup M'] [Module R M']
    (π : M' →ₗ[R] M) (hπ : Function.Surjective π) (N : G(k, M; R)) :
    (comapOfSurjective π hπ N).toSubmodule = N.toSubmodule.comap π := by rfl

/-- Direct-sum product of Grassmannian points `N₁ ∈ G(k₁, M₁; R)` and `N₂ ∈ G(k₂, M₂; R)`,
forming `N₁ × N₂ ∈ G(k₁ + k₂, M₁ × M₂; R)`. -/
noncomputable def prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {k₁ k₂ : ℕ}
    (N₁ : G(k₁, M₁; R)) (N₂ : G(k₂, M₂; R)) : G(k₁ + k₂, M₁ × M₂; R) :=
  let φ := LinearMap.prodMap N₁.toSubmodule.mkQ N₂.toSubmodule.mkQ
  have hφ := N₁.toSubmodule.mkQ_surjective.prodMap N₂.toSubmodule.mkQ_surjective
  have eqv : ((M₁ × M₂) ⧸ N₁.toSubmodule.prod N₂.toSubmodule) ≃ₗ[R]
      (M₁ ⧸ N₁.toSubmodule) × (M₂ ⧸ N₂.toSubmodule) :=
    (Submodule.quotEquivOfEq _ _
      (by rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ])).trans
      (φ.quotKerEquivOfSurjective hφ)
  { toSubmodule := N₁.toSubmodule.prod N₂.toSubmodule
    finite_quotient := Module.Finite.equiv eqv.symm
    projective_quotient := Module.Projective.of_equiv eqv.symm
    rankAtStalk_eq p := by
      rw [rankAtStalk_eq_of_equiv eqv, rankAtStalk_prod, Pi.add_apply,
        N₁.rankAtStalk_eq p, N₂.rankAtStalk_eq p] }

/-- The underlying submodule of `prod N₁ N₂` is the product submodule
`N₁.toSubmodule.prod N₂.toSubmodule`. -/
@[simp, grind =]
theorem toSubmodule_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {k₁ k₂ : ℕ} (N₁ : G(k₁, M₁; R)) (N₂ : G(k₂, M₂; R)) :
    (prod N₁ N₂).toSubmodule = N₁.toSubmodule.prod N₂.toSubmodule := by rfl

end Constructions

section SplittingAndBoundary

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- Because `M ⧸ N.toSubmodule` is projective over `R`, the canonical quotient projection
`N.toSubmodule.mkQ : M →ₗ[R] M ⧸ N.toSubmodule` admits an `R`-linear right inverse. -/
theorem exists_rightInverse_mkQ (N : G(k, M; R)) :
    ∃ s : (M ⧸ N.toSubmodule) →ₗ[R] M, N.toSubmodule.mkQ ∘ₗ s = LinearMap.id :=
  Module.projective_lifting_property N.toSubmodule.mkQ LinearMap.id N.toSubmodule.mkQ_surjective

/-- A chosen `R`-linear right inverse `(M ⧸ N.toSubmodule) →ₗ[R] M` to the quotient projection
`N.toSubmodule.mkQ`. -/
noncomputable def mkQSection (N : G(k, M; R)) : (M ⧸ N.toSubmodule) →ₗ[R] M :=
  (exists_rightInverse_mkQ N).choose

/-- `mkQSection N` is an `R`-linear right inverse to `N.toSubmodule.mkQ`. -/
@[simp]
theorem mkQ_comp_mkQSection (N : G(k, M; R)) :
    N.toSubmodule.mkQ ∘ₗ mkQSection N = LinearMap.id :=
  (exists_rightInverse_mkQ N).choose_spec

/-- The quotient class of `mkQSection N q` in `M ⧸ N.toSubmodule` is `q`. -/
@[simp]
theorem quotient_mk_mkQSection (N : G(k, M; R)) (q : M ⧸ N.toSubmodule) :
    (Submodule.Quotient.mk (mkQSection N q) : M ⧸ N.toSubmodule) = q :=
  LinearMap.congr_fun (mkQ_comp_mkQSection N) q

/-- Pointwise evaluation of `N.toSubmodule.mkQ` on `mkQSection N`. -/
theorem mkQ_mkQSection_apply (N : G(k, M; R)) (q : M ⧸ N.toSubmodule) :
    N.toSubmodule.mkQ (mkQSection N q) = q :=
  quotient_mk_mkQSection N q

/-- The `R`-linear retraction `M →ₗ[R] N.toSubmodule` associated to `mkQSection N`, sending
`m` to `m - mkQSection N (N.toSubmodule.mkQ m)`. -/
noncomputable def subtypeRetraction (N : G(k, M; R)) : M →ₗ[R] N.toSubmodule :=
  (LinearMap.id - mkQSection N ∘ₗ N.toSubmodule.mkQ).codRestrict N.toSubmodule fun m ↦ by
    rw [← Submodule.Quotient.mk_eq_zero N.toSubmodule, ← Submodule.mkQ_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      mkQ_mkQSection_apply, sub_self]

/-- `subtypeRetraction N` is an `R`-linear left inverse to `N.toSubmodule.subtype`. -/
@[simp]
theorem subtypeRetraction_comp_subtype (N : G(k, M; R)) :
    subtypeRetraction N ∘ₗ N.toSubmodule.subtype = LinearMap.id := by
  ext ⟨m, hm⟩
  have h0 : N.toSubmodule.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
  simp [subtypeRetraction, h0]

/-- Pointwise evaluation of `subtypeRetraction N` on an element of `N.toSubmodule`. -/
@[simp]
theorem subtypeRetraction_subtype_apply (N : G(k, M; R)) (x : N.toSubmodule) :
    subtypeRetraction N (x : M) = x :=
  LinearMap.congr_fun (subtypeRetraction_comp_subtype N) x

/-- Every Grassmannian submodule `N.toSubmodule` admits an `R`-linear left inverse to its
inclusion `N.toSubmodule.subtype : N.toSubmodule →ₗ[R] M`. -/
theorem exists_leftInverse_subtype (N : G(k, M; R)) :
    ∃ r : M →ₗ[R] N.toSubmodule, r ∘ₗ N.toSubmodule.subtype = LinearMap.id :=
  ⟨subtypeRetraction N, subtypeRetraction_comp_subtype N⟩

private theorem isCompl_range_mkQSection (N : G(k, M; R)) :
    IsCompl N.toSubmodule (LinearMap.range (mkQSection N)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨?_, fun hx ↦ ⟨hx ▸ N.toSubmodule.zero_mem, 0, by simp [hx]⟩⟩
    rintro ⟨hxN, q, rfl⟩
    have hq : q = 0 := by
      rw [← mkQ_mkQSection_apply N q, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hxN]
    simp [hq]
  · ext x
    simp only [Submodule.mem_sup, LinearMap.mem_range, Submodule.mem_top, iff_true]
    refine ⟨x - mkQSection N (N.toSubmodule.mkQ x), ?_,
      mkQSection N (N.toSubmodule.mkQ x), ⟨N.toSubmodule.mkQ x, rfl⟩, sub_add_cancel _ _⟩
    rw [← Submodule.Quotient.mk_eq_zero N.toSubmodule, ← Submodule.mkQ_apply,
      map_sub, mkQ_mkQSection_apply, sub_self]

/-- Every Grassmannian point `N ∈ G(k, M; R)` is a direct summand of `M`: there exists a
submodule `C ≤ M` complementary to `N.toSubmodule`. -/
theorem exists_isCompl (N : G(k, M; R)) : ∃ C : Submodule R M, IsCompl N.toSubmodule C :=
  ⟨LinearMap.range (mkQSection N), isCompl_range_mkQSection N⟩

/-- If `M` is finitely generated over `R`, then the underlying submodule of every
`N ∈ G(k, M; R)` is a finitely generated `R`-module. -/
scoped instance instFiniteToSubmodule [Module.Finite R M] (N : G(k, M; R)) :
    Module.Finite R N.toSubmodule :=
  Module.Finite.of_surjective (subtypeRetraction N)
    (Function.LeftInverse.surjective (subtypeRetraction_subtype_apply N))

/-- If `M` is projective over `R`, then the underlying submodule of every `N ∈ G(k, M; R)` is
a projective `R`-module. -/
scoped instance instProjectiveToSubmodule [Module.Projective R M] (N : G(k, M; R)) :
    Module.Projective R N.toSubmodule :=
  Module.Projective.of_split N.toSubmodule.subtype (subtypeRetraction N)
    (subtypeRetraction_comp_subtype N)

/-- Stalk-rank additivity for Grassmannian points of a finite projective module: at every prime
`p : PrimeSpectrum R`, `rankAtStalk N.toSubmodule p + k = rankAtStalk M p`. -/
theorem rankAtStalk_toSubmodule_add [Module.Finite R M] [Module.Projective R M]
    (N : G(k, M; R)) (p : PrimeSpectrum R) :
    rankAtStalk (R := R) N.toSubmodule p + k = rankAtStalk (R := R) M p := by
  have hC := isCompl_range_mkQSection N
  let e : (N.toSubmodule × (M ⧸ N.toSubmodule)) ≃ₗ[R] M :=
    (LinearEquiv.prodCongr (LinearEquiv.refl R N.toSubmodule)
      (N.toSubmodule.quotientEquivOfIsCompl _ hC)).trans (N.toSubmodule.prodEquivOfIsCompl _ hC)
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_prod, Pi.add_apply, N.rankAtStalk_eq p]

/-- If `G(k, M; R)` contains a point `N` and `M` is finite projective, then `k` is bounded by
`rankAtStalk M p` at every prime `p`. -/
theorem le_rankAtStalk_of_mem [Module.Finite R M] [Module.Projective R M]
    (N : G(k, M; R)) (p : PrimeSpectrum R) : k ≤ rankAtStalk (R := R) M p := by
  rw [← rankAtStalk_toSubmodule_add N p]; exact Nat.le_add_left k _

/-- For `N ∈ G(k, M; R)` inside a finite projective module `M`, if `rankAtStalk M p = n` then
`rankAtStalk N.toSubmodule p = n - k` (with `k ≤ n` automatic by `le_rankAtStalk_of_mem`). -/
theorem rankAtStalk_toSubmodule_eq_sub {n : ℕ} [Module.Finite R M] [Module.Projective R M]
    (N : G(k, M; R)) {p : PrimeSpectrum R} (hp : rankAtStalk (R := R) M p = n) :
    rankAtStalk (R := R) N.toSubmodule p = n - k := by
  have h := (rankAtStalk_toSubmodule_add N p).trans hp; omega

/-- Over a subsingleton (zero) ring `R`, `G(k, M; R)` has a unique element for every `k : ℕ`. -/
scoped instance instUniqueOfSubsingleton [Subsingleton R] : Unique G(k, M; R) where
  default :=
    have : Subsingleton M := Module.subsingleton R M
    { toSubmodule := ⊤
      finite_quotient := inferInstance
      projective_quotient := inferInstance
      rankAtStalk_eq p := (IsEmpty.false p).elim }
  uniq N := by
    have : Subsingleton M := Module.subsingleton R M
    exact ext (Subsingleton.elim N.toSubmodule ⊤)

/-- Every point of the rank-`0` Grassmannian `G(0, M; R)` equals `top R M`. -/
theorem eq_top (N : G(0, M; R)) : N = top R M := by
  have : Subsingleton (M ⧸ N.toSubmodule) := by
    rw [← rankAtStalk_eq_zero_iff_subsingleton (R := R)]; ext p; exact N.rankAtStalk_eq p
  ext x
  simp only [toSubmodule_top, Submodule.mem_top, iff_true]
  rw [← Submodule.Quotient.mk_eq_zero]
  exact Subsingleton.elim _ _

/-- Over any commutative ring `R`, `G(0, M; R)` has a unique element, namely `top R M`. -/
scoped instance instUniqueZero : Unique G(0, M; R) where
  default := top R M
  uniq := eq_top

/-- For a finite projective module `M` of constant stalk rank `n`, every point of `G(n, M; R)`
equals `bot hM`. -/
theorem eq_bot {n : ℕ} [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = n) (N : G(n, M; R)) : N = bot hM := by
  have hbij := bijective_of_surjective_of_rankAtStalk_eq N.toSubmodule.mkQ_surjective fun m _ ↦
    (hM ⟨m, inferInstance⟩).trans (N.rankAtStalk_eq ⟨m, inferInstance⟩).symm
  apply ext
  rw [toSubmodule_bot, ← N.toSubmodule.ker_mkQ, LinearMap.ker_eq_bot.mpr hbij.injective]

/-- For a finite projective module `M` of constant stalk rank `n`, `G(n, M; R)` has a unique
element, namely `bot hM`. -/
@[instance_reducible]
def uniqueOfRankEq {n : ℕ} [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = n) : Unique G(n, M; R) where
  default := bot hM
  uniq := eq_bot hM

/-- Over a nontrivial ring `R`, if `M` is finite projective of constant stalk rank `n < k`, then
`G(k, M; R)` is empty. -/
theorem isEmpty_of_rankAtStalk_lt [Nontrivial R] [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} (hM : ∀ p, rankAtStalk (R := R) M p = n) (hnk : n < k) : IsEmpty G(k, M; R) := by
  refine ⟨fun N ↦ ?_⟩
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial R›
  have hle := (le_rankAtStalk_of_mem N p).trans_eq (hM p); omega

/-- Over a nontrivial ring `R`, if `M` admits a `Fin n`-indexed basis, then `G(k, M; R)` is
nonempty if and only if `k ≤ n`. -/
theorem nonempty_iff_le_of_fin_basis [Nontrivial R] {n : ℕ} (b : Module.Basis (Fin n) R M) :
    Nonempty G(k, M; R) ↔ k ≤ n := by
  have : Module.Finite R M := Module.Finite.of_basis b
  have : Module.Free R M := Module.Free.of_basis b
  have hM (p : PrimeSpectrum R) : rankAtStalk (R := R) M p = n := by
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨fun ⟨N⟩ ↦ ?_, fun hkn ↦ ?_⟩
  · obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial R›
    exact (le_rankAtStalk_of_mem N p).trans_eq (hM p)
  · let e : M ≃ₗ[R] (Fin n → R) := b.repr.trans (Finsupp.linearEquivFunOnFinite R R (Fin n))
    let π : M →ₗ[R] (Fin k → R) := LinearMap.funLeft R R (Fin.castLE hkn) ∘ₗ e.toLinearMap
    have hπ : Function.Surjective π := fun f ↦
      ⟨e.symm (fun i : Fin n ↦ if h : (i : ℕ) < k then f ⟨i, h⟩ else 0), by
        ext ⟨j, hj⟩; simp [π, hj]⟩
    exact ⟨ofSurjective π hπ (rankAtStalk_fin_fun k)⟩

/-- Over a nontrivial ring `R`, if `M` admits a finite basis indexed by `ι`, then `G(k, M; R)` is
nonempty if and only if `k ≤ Fintype.card ι`. -/
theorem nonempty_iff_le_of_basis [Nontrivial R] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R M) : Nonempty G(k, M; R) ↔ k ≤ Fintype.card ι :=
  nonempty_iff_le_of_fin_basis (b.reindex (Fintype.equivFin ι))

end SplittingAndBoundary

section Functoriality

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Linear congruence `congr` commutes with Grassmannian base change `map f` along any
`R`-algebra homomorphism `f : A →ₐ[R] B`. -/
theorem congr_map {M' : Type v} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) :
    congr (LinearEquiv.baseChange R B M M' e) (map f N) =
      map f (congr (LinearEquiv.baseChange R A M M' e) N) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  apply ext
  rw [toSubmodule_congr, ← hf, map_toAlgHom_toSubmodule, map_toAlgHom_toSubmodule,
    ker_baseChangeMkQ, ker_baseChangeMkQ, toSubmodule_congr, Submodule.map_span,
    Submodule.map_coe, ← Set.image_comp, ← Set.image_comp]
  congr 2; ext z; simp only [Function.comp_apply]
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, LinearEquiv.coe_toLinearMap] at hx hy ⊢; rw [hx, hy]

/-- Surjective pullback along `π : M' →ₗ[R] M` identifies `G(k, M; R)` bijectively with the
subtype of points `N' ∈ G(k, M'; R)` containing `LinearMap.ker π`, with inverse `N' ↦ N'.map π`. -/
noncomputable def comapEquivOfSurjective {M' : Type*} [AddCommGroup M'] [Module R M']
    (π : M' →ₗ[R] M) (hπ : Function.Surjective π) :
    G(k, M; R) ≃ {N' : G(k, M'; R) // LinearMap.ker π ≤ N'.toSubmodule} where
  toFun N := ⟨comapOfSurjective π hπ N, fun x hx ↦ by
    rw [toSubmodule_comapOfSurjective, Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact N.toSubmodule.zero_mem⟩
  invFun N' :=
    have hcomap : (N'.val.toSubmodule.map π).comap π = N'.val.toSubmodule := by
      rw [Submodule.comap_map_eq, sup_eq_left.mpr N'.property]
    have eqv : (M' ⧸ N'.val.toSubmodule) ≃ₗ[R] (M ⧸ N'.val.toSubmodule.map π) :=
      (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ, hcomap])).trans
        (((N'.val.toSubmodule.map π).mkQ ∘ₗ π).quotKerEquivOfSurjective
          ((N'.val.toSubmodule.map π).mkQ_surjective.comp hπ))
    { toSubmodule := N'.val.toSubmodule.map π
      finite_quotient := Module.Finite.equiv eqv
      projective_quotient := Module.Projective.of_equiv eqv
      rankAtStalk_eq p := by rw [← rankAtStalk_eq_of_equiv eqv, N'.val.rankAtStalk_eq p] }
  left_inv N := ext <| Submodule.map_comap_eq_self
    ((le_top : N.toSubmodule ≤ ⊤).trans (LinearMap.range_eq_top.mpr hπ).ge)
  right_inv N' := Subtype.ext <| ext <| by
    change (N'.val.toSubmodule.map π).comap π = N'.val.toSubmodule
    rw [Submodule.comap_map_eq, sup_eq_left.mpr N'.property]

/-- Applying `comapEquivOfSurjective π hπ` agrees with `comapOfSurjective π hπ` on underlying
Grassmannian points. -/
@[simp]
theorem coe_comapEquivOfSurjective_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (π : M' →ₗ[R] M) (hπ : Function.Surjective π) (N : G(k, M; R)) :
    (comapEquivOfSurjective π hπ N : G(k, M'; R)) = comapOfSurjective π hπ N := by rfl

/-- The underlying submodule of `(comapEquivOfSurjective π hπ).symm N'` is the image
`N'.1.toSubmodule.map π`. -/
@[simp, grind =]
theorem toSubmodule_comapEquivOfSurjective_symm {M' : Type*} [AddCommGroup M'] [Module R M']
    (π : M' →ₗ[R] M) (hπ : Function.Surjective π)
    (N' : {N' : G(k, M'; R) // LinearMap.ker π ≤ N'.toSubmodule}) :
    ((comapEquivOfSurjective π hπ).symm N').toSubmodule = N'.val.toSubmodule.map π := by rfl

/-- Surjective pullback `comapOfSurjective` commutes with Grassmannian base change `map f` along
every `R`-algebra homomorphism `f : A →ₐ[R] B`. -/
theorem map_comapOfSurjective {M' : Type v} [AddCommGroup M'] [Module R M']
    (π : M' →ₗ[R] M) (hπ : Function.Surjective π) (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) :
    map f (comapOfSurjective (π.baseChange A) (LinearMap.baseChange_surjective A hπ) N) =
      comapOfSurjective (π.baseChange B) (LinearMap.baseChange_surjective B hπ) (map f N) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  ext x
  rw [← hf, map_toAlgHom_toSubmodule, toSubmodule_comapOfSurjective,
    toSubmodule_comapOfSurjective, map_toAlgHom_toSubmodule, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.mem_ker]
  let eqv : (A ⊗[R] M' ⧸ N.toSubmodule.comap (π.baseChange A)) ≃ₗ[A]
      (A ⊗[R] M ⧸ N.toSubmodule) :=
    (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
      ((N.toSubmodule.mkQ ∘ₗ π.baseChange A).quotKerEquivOfSurjective
        (N.toSubmodule.mkQ_surjective.comp (LinearMap.baseChange_surjective A hπ)))
  have hcomp : (LinearEquiv.baseChange A B _ _ eqv).toLinearMap ∘ₗ
      baseChangeMkQ B (N.toSubmodule.comap (π.baseChange A)) =
      baseChangeMkQ B N.toSubmodule ∘ₗ π.baseChange B := by
    apply LinearMap.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul b m' => simp [eqv]
    | add u v hu hv => simp only [LinearMap.comp_apply, map_add] at hu hv ⊢; rw [hu, hv]
  have hker := LinearMap.congr_fun hcomp x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hker
  rw [← hker]
  exact (LinearEquiv.map_eq_zero_iff (LinearEquiv.baseChange A B _ _ eqv)).symm

/-- Direct-sum formation `(N₁, N₂) ↦ prod N₁ N₂` is jointly injective in both factors. -/
theorem prod_injective {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {k₁ k₂ : ℕ} :
    Function.Injective2 (prod (R := R) (M₁ := M₁) (M₂ := M₂) (k₁ := k₁) (k₂ := k₂)) := by
  intro N₁ N₁' N₂ N₂' h
  have hsub := congrArg toSubmodule h
  rw [toSubmodule_prod, toSubmodule_prod] at hsub
  refine ⟨ext (Submodule.ext fun x ↦ ?_), ext (Submodule.ext fun y ↦ ?_)⟩
  · simpa [Submodule.mem_prod] using SetLike.ext_iff.mp hsub (x, 0)
  · simpa [Submodule.mem_prod] using SetLike.ext_iff.mp hsub (0, y)

/-- Two direct-sum products `prod N₁ N₂` and `prod N₁' N₂'` coincide if and only if both factors
coincide. -/
@[simp]
theorem prod_eq_prod_iff {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {k₁ k₂ : ℕ}
    {N₁ N₁' : G(k₁, M₁; R)} {N₂ N₂' : G(k₂, M₂; R)} :
    prod N₁ N₂ = prod N₁' N₂' ↔ N₁ = N₁' ∧ N₂ = N₂' :=
  prod_injective.eq_iff

/-- Direct-sum formation `prod` commutes with Grassmannian base change `map f` along `f : A →ₐ[R] B`
under `TensorProduct.prodRight`. -/
theorem prod_map {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {k₁ k₂ : ℕ} (f : A →ₐ[R] B) (N₁ : G(k₁, A ⊗[R] M₁; A)) (N₂ : G(k₂, A ⊗[R] M₂; A)) :
    congr (TensorProduct.prodRight R B B M₁ M₂)
        (map f (congr (TensorProduct.prodRight R A A M₁ M₂).symm (prod N₁ N₂))) =
      prod (map f N₁) (map f N₂) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  let g := (IsScalarTower.toAlgHom R A B).toLinearMap
  have hpair (z₁ : A ⊗[R] M₁) (z₂ : A ⊗[R] M₂) :
      TensorProduct.prodRight R B B M₁ M₂
        (g.rTensor (M₁ × M₂) ((TensorProduct.prodRight R A A M₁ M₂).symm (z₁, z₂))) =
        (g.rTensor M₁ z₁, g.rTensor M₂ z₂) := by
    have ht : ∀ t : A ⊗[R] (M₁ × M₂),
        TensorProduct.prodRight R B B M₁ M₂ (g.rTensor (M₁ × M₂) t) =
          LinearMap.prodMap (g.rTensor M₁) (g.rTensor M₂)
            (TensorProduct.prodRight R A A M₁ M₂ t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a m => simp [g]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    simpa using ht ((TensorProduct.prodRight R A A M₁ M₂).symm (z₁, z₂))
  apply ext
  rw [toSubmodule_prod, toSubmodule_congr, ← hf, map_toAlgHom_toSubmodule,
    map_toAlgHom_toSubmodule, map_toAlgHom_toSubmodule, ker_baseChangeMkQ, ker_baseChangeMkQ,
    ker_baseChangeMkQ, toSubmodule_congr, toSubmodule_prod, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    change TensorProduct.prodRight R B B M₁ M₂
      (g.rTensor (M₁ × M₂) ((TensorProduct.prodRight R A A M₁ M₂).symm (z₁, z₂))) ∈
      Submodule.prod _ _
    rw [hpair z₁ z₂, Submodule.mem_prod]
    exact ⟨Submodule.subset_span ⟨z₁, hz₁, rfl⟩, Submodule.subset_span ⟨z₂, hz₂, rfl⟩⟩
  · rintro ⟨w₁, w₂⟩ hmem
    obtain ⟨hw₁, hw₂⟩ : w₁ ∈ Submodule.span B (g.rTensor M₁ '' N₁.toSubmodule) ∧
        w₂ ∈ Submodule.span B (g.rTensor M₂ '' N₂.toSubmodule) := Submodule.mem_prod.mp hmem
    rw [show (w₁, w₂) = (w₁, 0) + (0, w₂) by ext <;> simp]
    refine add_mem ?_ ?_
    · refine Submodule.span_induction (p := fun x _ ↦ (x, (0 : B ⊗[R] M₂)) ∈ _)
        ?_ (zero_mem _) (fun x y _ _ hx hy ↦ ?_) (fun b x _ hx ↦ ?_) hw₁
      · rintro _ ⟨z₁, hz₁, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨(TensorProduct.prodRight R A A M₁ M₂).symm (z₁, 0),
          ⟨(z₁, 0), ⟨hz₁, N₂.toSubmodule.zero_mem⟩, rfl⟩, rfl⟩, hpair z₁ 0⟩
      · rw [show ((x + y, (0 : B ⊗[R] M₂))) = (x, 0) + (y, 0) by ext <;> simp]; exact add_mem hx hy
      · rw [show (b • x, (0 : B ⊗[R] M₂)) = b • (x, 0) by ext <;> simp]
        exact Submodule.smul_mem _ b hx
    · refine Submodule.span_induction (p := fun x _ ↦ ((0 : B ⊗[R] M₁), x) ∈ _)
        ?_ (zero_mem _) (fun x y _ _ hx hy ↦ ?_) (fun b x _ hx ↦ ?_) hw₂
      · rintro _ ⟨z₂, hz₂, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨(TensorProduct.prodRight R A A M₁ M₂).symm (0, z₂),
          ⟨(0, z₂), ⟨N₁.toSubmodule.zero_mem, hz₂⟩, rfl⟩, rfl⟩, hpair 0 z₂⟩
      · rw [show (((0 : B ⊗[R] M₁), x + y)) = (0, x) + (0, y) by ext <;> simp]; exact add_mem hx hy
      · rw [show ((0 : B ⊗[R] M₁), b • x) = b • (0, x) by ext <;> simp]
        exact Submodule.smul_mem _ b hx

end Functoriality

section Biduality

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k l : ℕ}

/-- **Direct-summand Grassmannian equivalence.** For a finite projective `R`-module `M` of constant
stalk rank `k + l`, sending `N ∈ G(k, M; R)` to `N.toSubmodule` identifies `G(k, M; R)` with the
subtype of submodules `L ≤ M` that admit a direct-summand complement and have constant stalk rank
`l`. -/
noncomputable def directSummandEquiv [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) :
    G(k, M; R) ≃ {L : Submodule R M // (∃ C : Submodule R M, IsCompl L C) ∧
      ∀ p, rankAtStalk (R := R) L p = l} where
  toFun N := ⟨N.toSubmodule, exists_isCompl N, fun p ↦ by
    have h := (rankAtStalk_toSubmodule_add N p).trans (hM p); omega⟩
  invFun L :=
    let C := L.property.1.choose
    have hC : IsCompl L.val C := L.property.1.choose_spec
    let e : (L.val × C) ≃ₗ[R] M := L.val.prodEquivOfIsCompl C hC
    let eqv : (M ⧸ L.val) ≃ₗ[R] C := L.val.quotientEquivOfIsCompl C hC
    have : Module.Finite R (L.val × C) := Module.Finite.equiv e.symm
    have : Module.Projective R (L.val × C) := Module.Projective.of_equiv e.symm
    have : Module.Finite R L.val :=
      Module.Finite.of_surjective (LinearMap.fst R L.val C) Prod.fst_surjective
    have : Module.Projective R L.val :=
      Module.Projective.of_split (LinearMap.inl R L.val C) (LinearMap.fst R L.val C) (by ext x; rfl)
    have : Module.Finite R C :=
      Module.Finite.of_surjective (LinearMap.snd R L.val C) Prod.snd_surjective
    have : Module.Projective R C :=
      Module.Projective.of_split (LinearMap.inr R L.val C) (LinearMap.snd R L.val C) (by ext x; rfl)
    { toSubmodule := L.val
      finite_quotient := Module.Finite.equiv eqv.symm
      projective_quotient := Module.Projective.of_equiv eqv.symm
      rankAtStalk_eq p := by
        have hsum : rankAtStalk (R := R) L.val p + rankAtStalk (R := R) (M ⧸ L.val) p = k + l := by
          rw [rankAtStalk_eq_of_equiv eqv, ← Pi.add_apply, ← rankAtStalk_prod,
            rankAtStalk_eq_of_equiv e, hM p]
        have hL := L.property.2 p; omega }
  left_inv N := by ext x; rfl
  right_inv L := by ext x; rfl

/-- The underlying submodule of `directSummandEquiv hM N` is `N.toSubmodule`. -/
@[simp]
theorem coe_directSummandEquiv_apply [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) (N : G(k, M; R)) :
    (directSummandEquiv hM N : Submodule R M) = N.toSubmodule := by rfl

/-- The underlying submodule of `(directSummandEquiv hM).symm L` is `L.1`. -/
@[simp, grind =]
theorem toSubmodule_directSummandEquiv_symm [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l)
    (L : {L : Submodule R M // (∃ C : Submodule R M, IsCompl L C) ∧
      ∀ p, rankAtStalk (R := R) L p = l}) :
    ((directSummandEquiv hM).symm L).toSubmodule = L.val := by rfl

/-- For every `N ∈ G(k, M; R)`, the dual restriction map
`N.toSubmodule.subtype.dualMap : Dual R M →ₗ[R] Dual R N.toSubmodule` is surjective. -/
theorem dualMap_subtype_surjective (N : G(k, M; R)) :
    Function.Surjective N.toSubmodule.subtype.dualMap := fun ψ ↦
  ⟨(subtypeRetraction N).dualMap ψ, by
    ext x
    change ψ (subtypeRetraction N (N.toSubmodule.subtype x)) = ψ x
    rw [Submodule.coe_subtype, subtypeRetraction_subtype_apply]⟩

/-- The kernel of `N.toSubmodule.subtype.dualMap` is `N.toSubmodule.dualAnnihilator`. -/
@[simp]
theorem ker_dualMap_subtype (N : G(k, M; R)) :
    LinearMap.ker N.toSubmodule.subtype.dualMap = N.toSubmodule.dualAnnihilator :=
  N.toSubmodule.dualRestrict_ker_eq_dualAnnihilator

/-- **Grassmann duality map.** For a finite projective `R`-module `M` of constant stalk rank
`k + l`, sending `N ∈ G(k, M; R)` to its dual annihilator `N.toSubmodule.dualAnnihilator` defines
a point of `G(l, Module.Dual R M; R)`. -/
noncomputable def dual [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) (N : G(k, M; R)) :
    G(l, Module.Dual R M; R) :=
  let eqv : (Module.Dual R M ⧸ N.toSubmodule.dualAnnihilator) ≃ₗ[R] Module.Dual R N.toSubmodule :=
    (Submodule.quotEquivOfEq _ _ (ker_dualMap_subtype N).symm).trans
      (N.toSubmodule.subtype.dualMap.quotKerEquivOfSurjective (dualMap_subtype_surjective N))
  { toSubmodule := N.toSubmodule.dualAnnihilator
    finite_quotient := Module.Finite.equiv eqv.symm
    projective_quotient := Module.Projective.of_equiv eqv.symm
    rankAtStalk_eq p := by
      rw [rankAtStalk_eq_of_equiv eqv]
      have h1 := congrFun (TauCeti.Module.rankAtStalk_dual R N.toSubmodule) p
      have h2 := (rankAtStalk_toSubmodule_add N p).trans (hM p); omega }

/-- The underlying submodule of `dual hM N` is `N.toSubmodule.dualAnnihilator`. -/
@[simp, grind =]
theorem toSubmodule_dual [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) (N : G(k, M; R)) :
    (dual hM N).toSubmodule = N.toSubmodule.dualAnnihilator := by rfl

/-- For every `N ∈ G(k, M; R)` (over an arbitrary module `M`), the double annihilator
`N.toSubmodule.dualAnnihilator.dualCoannihilator` equals `N.toSubmodule` because the projective
quotient `M ⧸ N.toSubmodule` has separating dual. -/
@[simp]
theorem dualCoannihilator_dualAnnihilator_toSubmodule (N : G(k, M; R)) :
    N.toSubmodule.dualAnnihilator.dualCoannihilator = N.toSubmodule := by
  refine le_antisymm (fun m hm ↦ ?_) (Submodule.le_dualAnnihilator_dualCoannihilator _)
  rw [Submodule.mem_dualCoannihilator] at hm
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    ← Module.forall_dual_apply_eq_zero_iff R]
  exact fun ψ ↦ hm (ψ ∘ₗ N.toSubmodule.mkQ) (Submodule.comp_mkQ_mem_dualAnnihilator N.toSubmodule ψ)

/-- For a finite projective `R`-module `M` and `P ∈ G(k, Module.Dual R M; R)`, the dual annihilator
of `P.toSubmodule.dualCoannihilator` recovers `P.toSubmodule`. -/
@[simp]
theorem dualAnnihilator_dualCoannihilator_toSubmodule [Module.Finite R M] [Module.Projective R M]
    (P : G(k, Module.Dual R M; R)) :
    P.toSubmodule.dualCoannihilator.dualAnnihilator = P.toSubmodule := by
  refine le_antisymm (fun φ hφ ↦ ?_) (Submodule.le_dualCoannihilator_dualAnnihilator _)
  rw [Submodule.mem_dualAnnihilator] at hφ
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    ← Module.forall_dual_apply_eq_zero_iff R]
  intro Λ
  let m := (Module.evalEquiv R M).symm (Λ ∘ₗ P.toSubmodule.mkQ)
  have hm : m ∈ P.toSubmodule.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]; intro ψ hψ
    rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hψ, map_zero]
  have h0 := hφ m hm
  rwa [Module.apply_evalEquiv_symm_apply] at h0

/-- **Grassmann biduality.** For a finite projective `R`-module `M` of constant stalk rank `k + l`,
`dual hM` is a bijection `G(k, M; R) ≃ G(l, Module.Dual R M; R)` whose inverse sends `P` to a
point with underlying submodule `P.toSubmodule.dualCoannihilator`
(`= P.toSubmodule.dualAnnihilator.comap (Module.Dual.eval R M)`). -/
noncomputable def dualEquiv [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) :
    G(k, M; R) ≃ G(l, Module.Dual R M; R) where
  toFun := dual hM
  invFun P :=
    have hM' : ∀ p, rankAtStalk (R := R) (Module.Dual R M) p = l + k := fun p ↦ by
      rw [congrFun (TauCeti.Module.rankAtStalk_dual R M) p, hM p, add_comm]
    congr (Module.evalEquiv R M).symm (dual hM' P)
  left_inv N := ext <| by
    rw [toSubmodule_congr, ← Submodule.comap_equiv_eq_map_symm (Module.evalEquiv R M),
      toSubmodule_dual, toSubmodule_dual, Module.evalEquiv_toLinearMap,
      Submodule.comap_dualAnnihilator, dualCoannihilator_dualAnnihilator_toSubmodule]
  right_inv P := ext <| by
    rw [toSubmodule_dual, toSubmodule_congr,
      ← Submodule.comap_equiv_eq_map_symm (Module.evalEquiv R M), toSubmodule_dual,
      Module.evalEquiv_toLinearMap, Submodule.comap_dualAnnihilator,
      dualAnnihilator_dualCoannihilator_toSubmodule]

/-- Evaluating the Grassmann biduality equivalence `dualEquiv hM` at `N` gives `dual hM N`. -/
@[simp]
theorem dualEquiv_apply [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) (N : G(k, M; R)) :
    dualEquiv hM N = dual hM N := by rfl

/-- The underlying submodule of `(dualEquiv hM).symm P` is `P.toSubmodule.dualCoannihilator`. -/
@[simp, grind =]
theorem toSubmodule_dualEquiv_symm [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l) (P : G(l, Module.Dual R M; R)) :
    ((dualEquiv hM).symm P).toSubmodule = P.toSubmodule.dualCoannihilator := by
  change (congr (Module.evalEquiv R M).symm (dual _ P)).toSubmodule =
    P.toSubmodule.dualCoannihilator
  rw [toSubmodule_congr, ← Submodule.comap_equiv_eq_map_symm (Module.evalEquiv R M),
    toSubmodule_dual, Module.evalEquiv_toLinearMap, Submodule.comap_dualAnnihilator]

/-- Scalar extension preserves constant stalk rank `n` for a finite projective `R`-module `M`. -/
theorem rankAtStalk_baseChange_eq_of_eq [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} (hM : ∀ p, rankAtStalk (R := R) M p = n) (A : Type w) [CommRing A] [Algebra R A]
    (q : PrimeSpectrum A) : rankAtStalk (R := A) (A ⊗[R] M) q = n := by
  rw [rankAtStalk_baseChange, hM]

/-- **Base-change compatibility of Grassmann duality.** Under the canonical scalar-extension
evaluation equivalence `TauCeti.Module.Dual.baseChangeEvaluationEquiv`, Grassmann duality commutes
with base change along every `R`-algebra homomorphism `f : A →ₐ[R] B`. -/
theorem dual_map [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, rankAtStalk (R := R) M p = k + l)
    {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) :
    congr (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B) (M := M))
        (map f
          ((congr (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := A) (M := M))).symm
            (dual (rankAtStalk_baseChange_eq_of_eq hM A) N))) =
      dual (rankAtStalk_baseChange_eq_of_eq hM B) (map f N) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  let εA := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := A) (M := M)
  let εB := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B) (M := M)
  have hε (z : A ⊗[R] Module.Dual R M) (w : A ⊗[R] M) :
      εB ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M) z)
        ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M w) = algebraMap A B (εA z w) := by
    induction z using TensorProduct.inductionOn with
    | tmul a φ =>
      induction w using TensorProduct.inductionOn with
      | tmul a' m => simp [εA, εB, ← IsScalarTower.algebraMap_apply R A B]
      | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, hw₁, hw₂, map_add, map_add]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, LinearMap.add_apply, hz₁, hz₂, map_add, LinearMap.add_apply, map_add]
  apply ext
  rw [toSubmodule_congr, ← hf, map_toAlgHom_toSubmodule, ker_baseChangeMkQ,
    congr_symm, toSubmodule_congr, toSubmodule_dual, toSubmodule_dual,
    map_toAlgHom_toSubmodule, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨w, ⟨z, ⟨ψ, hψ, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ker_baseChangeMkQ, Submodule.mem_dualAnnihilator]
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦
        (εB.toLinearMap ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M)
          (εA.symm.toLinearMap ψ))) y = 0) ?_ (map_zero _)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun b u _ hu ↦ by rw [map_smul, hu, smul_zero]) hy
    rintro _ ⟨x, hx, rfl⟩
    change εB ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M) (εA.symm ψ))
      ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M x) = 0
    rw [hε, LinearEquiv.apply_symm_apply, (Submodule.mem_dualAnnihilator ψ).mp hψ x hx, map_zero]
  · intro Φ hΦ
    have hle : LinearMap.ker (baseChangeMkQ B N.toSubmodule) ≤ LinearMap.ker Φ := fun x hx ↦
      LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator Φ).mp hΦ x hx)
    let Q_A := (A ⊗[R] M) ⧸ N.toSubmodule
    let eqvQ := (baseChangeMkQ B N.toSubmodule).quotKerEquivOfSurjective
      (baseChangeMkQ_surjective N.toSubmodule)
    let ψQ : Module.Dual B (B ⊗[A] Q_A) :=
      ((LinearMap.ker (baseChangeMkQ B N.toSubmodule)).liftQ Φ hle) ∘ₗ eqvQ.symm.toLinearMap
    let εQ := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := A) (A := B) (M := Q_A)
    let t : B ⊗[A] Module.Dual A Q_A := εQ.symm ψQ
    have hpure (t₀ : B ⊗[A] Module.Dual A Q_A) :
        (εQ t₀) ∘ₗ baseChangeMkQ B N.toSubmodule ∈
          Submodule.span B (εB.toLinearMap ''
            ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M) ''
              (εA.symm.toLinearMap ''
                (N.toSubmodule.dualAnnihilator : Set (Module.Dual A (A ⊗[R] M)))))) := by
      induction t₀ using TensorProduct.inductionOn with
      | tmul b α =>
        have hmem := Submodule.comp_mkQ_mem_dualAnnihilator N.toSubmodule α
        have heq : (εQ (b ⊗ₜ[A] α)) ∘ₗ baseChangeMkQ B N.toSubmodule =
            b • εB ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M)
              (εA.symm (α ∘ₗ N.toSubmodule.mkQ))) := by
          apply LinearMap.ext; intro y
          induction y using TensorProduct.inductionOn with
          | tmul b' m =>
            change εQ (b ⊗ₜ[A] α) (baseChangeMkQ B N.toSubmodule (b' ⊗ₜ[R] m)) =
              b * εB ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (Module.Dual R M)
                (εA.symm (α ∘ₗ N.toSubmodule.mkQ))) (b' ⊗ₜ[R] m)
            rw [baseChangeMkQ_tmul]
            simp only [εQ, TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
              TauCeti.Module.Dual.baseChangeEvaluation_tmul]
            have hbm : (b' ⊗ₜ[R] m : B ⊗[R] M) =
                b' • (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M (1 ⊗ₜ[R] m) := by
              simp [TensorProduct.smul_tmul']
            rw [hbm, map_smul, hε, LinearEquiv.apply_symm_apply]
            change _ = b * (b' • algebraMap A B (α (Submodule.Quotient.mk (1 ⊗ₜ[R] m))))
            rw [smul_eq_mul]; ring
          | add y₁ y₂ hy₁ hy₂ => rw [map_add, hy₁, hy₂, map_add]
        rw [heq]
        exact Submodule.smul_mem _ b (Submodule.subset_span
          ⟨_, ⟨_, ⟨α ∘ₗ N.toSubmodule.mkQ, hmem, rfl⟩, rfl⟩, rfl⟩)
      | add t₁ t₂ ht₁ ht₂ => rw [map_add, LinearMap.add_comp]; exact add_mem ht₁ ht₂
    have hΦeq : (εQ t) ∘ₗ baseChangeMkQ B N.toSubmodule = Φ := by
      rw [LinearEquiv.apply_symm_apply]
      apply LinearMap.ext; intro y
      have hsymm : eqvQ.symm.toLinearMap (baseChangeMkQ B N.toSubmodule y) =
          Submodule.Quotient.mk y := eqvQ.symm_apply_eq.mpr rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hsymm, Submodule.liftQ_apply]
    rw [← hΦeq]; exact hpure t

end Biduality

section Witnesses

/-- The coordinate plane `ker(pr₀) = {0} × ℤ × ℤ` as a point of `G(1, Fin 3 → ℤ; ℤ)`. -/
noncomputable def intCoordPlane0 : G(1, Fin 3 → ℤ; ℤ) :=
  ofSurjective (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 0)
    (fun z ↦ ⟨fun _ ↦ z, rfl⟩) (fun _ ↦ by simp)

/-- The coordinate plane `ker(pr₁) = ℤ × {0} × ℤ` as a point of `G(1, Fin 3 → ℤ; ℤ)`. -/
noncomputable def intCoordPlane1 : G(1, Fin 3 → ℤ; ℤ) :=
  ofSurjective (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 1)
    (fun z ↦ ⟨fun _ ↦ z, rfl⟩) (fun _ ↦ by simp)

/-- The underlying submodule of `intCoordPlane0` is the kernel of the `0`-th coordinate
projection on `Fin 3 → ℤ`. -/
@[simp, grind =]
theorem toSubmodule_intCoordPlane0 :
    intCoordPlane0.toSubmodule =
      LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 0) :=
  toSubmodule_ofSurjective _ _ _

/-- The underlying submodule of `intCoordPlane1` is the kernel of the `1`-st coordinate
projection on `Fin 3 → ℤ`. -/
@[simp, grind =]
theorem toSubmodule_intCoordPlane1 :
    intCoordPlane1.toSubmodule =
      LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 1) :=
  toSubmodule_ofSurjective _ _ _

/-- The integral coordinate planes `intCoordPlane0` and `intCoordPlane1` are distinct points of
`G(1, Fin 3 → ℤ; ℤ)`. -/
theorem intCoordPlane0_ne_intCoordPlane1 : intCoordPlane0 ≠ intCoordPlane1 := by
  intro h
  have hmem := SetLike.ext_iff.mp (congrArg toSubmodule h) (Pi.single 0 1)
  simp [toSubmodule_intCoordPlane0, toSubmodule_intCoordPlane1] at hmem

/-- Grassmann duality over `ℤ` sends `intCoordPlane0` and `intCoordPlane1` to distinct points of
`G(2, Module.Dual ℤ (Fin 3 → ℤ); ℤ)`. -/
theorem dual_intCoordPlane0_ne_dual_intCoordPlane1 :
    dual (k := 1) (l := 2) (rankAtStalk_fin_fun (R := ℤ) 3) intCoordPlane0 ≠
      dual (k := 1) (l := 2) (rankAtStalk_fin_fun (R := ℤ) 3) intCoordPlane1 :=
  (dualEquiv (k := 1) (l := 2) (rankAtStalk_fin_fun (R := ℤ) 3)).injective.ne
    intCoordPlane0_ne_intCoordPlane1

end Witnesses

end PaperLib.Module.Grassmannian
