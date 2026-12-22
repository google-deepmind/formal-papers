module

public import PaperLib.LinearAlgebra.Multilinear.Radical
public import TauCeti.LinearAlgebra.Alternating.Conormal.Basic
public import TauCeti.LinearAlgebra.Alternating.Conormal.Wedge
public import TauCeti.LinearAlgebra.Alternating.Curry

import TauCeti.LinearAlgebra.Alternating.TopDegree

/-!
# Cauchy Radicals, Nondegeneracy, and Conormal Quotient Descent for Alternating Maps

Given a commutative semiring `R`, `R`-modules `M` and `N`, and an index type `ι`, this module
develops bundled degree-one and interior-product uncurrying equivalences, the Cauchy radical
submodule and nondegeneracy predicate of an alternating map `f : M [⋀^ι]→ₗ[R] N` built directly on
`PaperLib.LinearAlgebra.Multilinear.Radical`, vector-valued conormal submodules with their
Galois connection to joint radicals, and universal quotient descent along conormal submodules.

* In degree one (and over arbitrary `Subsingleton` index types), `AlternatingMap.ofSubsingleton`
  upgrades to an `S`-linear equivalence `AlternatingMap.ofSubsingletonLinearEquiv` (agreeing with
  `MultilinearMap.ofSubsingletonₗ` upon forgetting alternation), with inverse
  `AlternatingMap.curryLeftZeroLinearEquiv` on `Fin 1` sending `f` to `x ↦ f ![x]`.
* In degree `n + 2`, linear families `g : M →ₗ[R] M [⋀^Fin (n + 1)]→ₗ[R] N` satisfying the
  square-zero interior-product condition `∀ x, (g x).curryLeft x = 0` form an `S`-submodule
  `AlternatingMap.squareZeroCurrySubmodule`, and `AlternatingMap.curryLeftSubmoduleEquiv` upgrades
  `AlternatingMap.curryLeft` and `AlternatingMap.uncurryLeft` to an `S`-linear equivalence.
* The **Cauchy radical** `AlternatingMap.radical f` is defined as the intersection
  `⨅ i : ι, f.toMultilinearMap.slotRadical i` of the slot radicals of `f.toMultilinearMap`; by
  slot symmetry (`AlternatingMap.slotRadical_toMultilinearMap_eq_radical`), every slot radical of
  `f.toMultilinearMap` equals `f.radical`, consisting of all vectors `x : M` such that `f` vanishes
  on every tuple taking the value `x` in at least one slot. On `Fin (n + 1)`, the radical coincides
  with `LinearMap.ker f.curryLeft`. Over a finite index type, `f` is invariant under translating
  each slot by an element of `f.radical`.
* An alternating map is **nondegenerate** (`AlternatingMap.IsNondegenerate f`) when
  `f.radical = ⊥`. Over any nonempty index type `ι`, this coincides with slotwise nondegeneracy
  `f.toMultilinearMap.IsNondegenerate` (`AlternatingMap.isNondegenerate_iff_toMultilinearMap`);
  over an empty index type it is equivalent to `Subsingleton M`; on `Fin 2` it bridges directly to
  Mathlib's `LinearMap.Nondegenerate`, `LinearMap.SeparatingLeft`, and `LinearMap.SeparatingRight`;
  it is invariant under negation, post-composition by injective linear maps, and domain/codomain/
  index equivalences; and for top-degree scalar forms `ω : V [⋀^Fin (n + 1)]→ₗ[K] K` on a vector
  space of dimension `n + 1` over a field `K`, nondegeneracy is equivalent to `ω ≠ 0`.
* For a submodule `W ≤ M`, the **conormal submodule** `AlternatingMap.conormalSubmodule W ι N S`
  is defined as the preimage of `MultilinearMap.conormalSubmodule (fun _ ↦ W) N S` along
  `AlternatingMap.toMultilinearMapLM`, consisting of alternating maps `f` with `W ≤ f.radical`
  (recovering `Submodule.conormalForms W ι R` when `N = S = R`) and forming an antitone Galois
  connection with `AlternatingMap.jointRadical`.
* Over a commutative ring with `[Finite ι]`, every `f` with `W ≤ f.radical` descends uniquely along
  `W.mkQ` to `AlternatingMap.liftQ f W hf : (M ⧸ W) [⋀^ι]→ₗ[R] N`, inducing an explicit `S`-linear
  isomorphism `AlternatingMap.conormalSubmoduleEquiv` (agreeing elementwise with
  `Submodule.conormalFormsEquiv` when `N = S = R`) and identifying `(f.liftQ W hf).radical` with
  `f.radical.map W.mkQ`. In particular, `f.liftQ f.radical le_rfl` is nondegenerate on
  `M ⧸ f.radical`.

## Main declarations

* `AlternatingMap.ofSubsingletonLinearEquiv`,
  `AlternatingMap.toMultilinearMap_ofSubsingletonLinearEquiv`,
  `AlternatingMap.curryLeftZeroLinearEquiv`: `S`-linear equivalences between linear maps
  `M →ₗ[R] N` and alternating maps indexed by a subsingleton type or `Fin 1`, together with the
  Mathlib bridge to `MultilinearMap.ofSubsingletonₗ`.
* `AlternatingMap.squareZeroCurrySubmodule`, `AlternatingMap.curryLeftSubmoduleEquiv`: the
  `S`-submodule of square-zero interior-product families and its `S`-linear equivalence with
  `M [⋀^Fin (n + 2)]→ₗ[R] N`.
* `AlternatingMap.exists_mem_squareZeroCurrySubmodule_ne_zero`,
  `AlternatingMap.exists_notMem_squareZeroCurrySubmodule`: non-vacuity and non-tautology witnesses
  for `AlternatingMap.squareZeroCurrySubmodule` on `ℤ × ℤ`.
* `AlternatingMap.radical`, `AlternatingMap.radical_eq_iInf_slotRadical`,
  `AlternatingMap.slotRadical_toMultilinearMap_eq_radical`,
  `AlternatingMap.radical_eq_ker_curryLeft`, `AlternatingMap.mem_radical_fin_succ_iff`,
  `AlternatingMap.map_add_mem_radical`: Cauchy radical submodule unified onto
  `MultilinearMap.slotRadical`, its interior-product kernel characterization, and finite-index
  translation invariance.
* `AlternatingMap.IsNondegenerate`, `AlternatingMap.isNondegenerate_iff_toMultilinearMap`,
  `AlternatingMap.isNondegenerate_of_isEmpty_iff`,
  `AlternatingMap.isNondegenerate_fin_two_iff_toBilinMap_nondegenerate`,
  `AlternatingMap.isNondegenerate_fin_two_iff_toBilinMap_separatingLeft`,
  `AlternatingMap.isNondegenerate_fin_two_iff_toBilinMap_separatingRight`,
  `AlternatingMap.isNondegenerate_compAlternatingMap_of_injective`,
  `AlternatingMap.isNondegenerate_alternatingMapCongrRight_iff`,
  `AlternatingMap.isNondegenerate_neg`,
  `AlternatingMap.isNondegenerate_fin_succ_iff_curryLeft_injective`,
  `AlternatingMap.isNondegenerate_topDegree_iff_ne_zero`: nondegeneracy predicate, unification with
  `MultilinearMap.IsNondegenerate` and Mathlib's `LinearMap.Nondegenerate` /
  `LinearMap.SeparatingLeft` / `LinearMap.SeparatingRight`, invariance under negation and injective
  or equivalent codomain maps, injectivity of `curryLeft`, and the top-degree dichotomy over fields.
* `AlternatingMap.exists_isNondegenerate_fin_two`,
  `AlternatingMap.exists_not_isNondegenerate_ne_zero`: non-vacuity and non-tautology witnesses for
  `AlternatingMap.IsNondegenerate` on `ℤ × ℤ` and `ℤ × ℤ × ℤ`.
* `AlternatingMap.conormalSubmodule`, `AlternatingMap.conormalSubmodule_eq_comap`,
  `AlternatingMap.conormalSubmodule_self_eq_conormalForms`, `AlternatingMap.jointRadical`,
  `AlternatingMap.jointRadical_eq_iInf_jointSlotRadical`,
  `AlternatingMap.galoisConnection_conormalSubmodule`: vector-valued conormal submodules unified
  onto `MultilinearMap.conormalSubmodule`, bridge to `Submodule.conormalForms`, joint radical, and
  Galois connection.
* `AlternatingMap.liftQ`, `AlternatingMap.conormalSubmoduleEquiv`,
  `AlternatingMap.coe_conormalSubmoduleEquiv_self_eq_conormalFormsEquiv`,
  `AlternatingMap.radical_liftQ`, `AlternatingMap.comap_mkQ_radical_liftQ`,
  `AlternatingMap.isNondegenerate_liftQ_iff`, `AlternatingMap.isNondegenerate_liftQ_radical`:
  quotient descent of conormal alternating maps, conormal submodule equivalence with its scalar
  bridge to `Submodule.conormalFormsEquiv`, radical correspondence, and nondegeneracy modulo the
  radical.
-/

@[expose] public section

namespace AlternatingMap

/-! ### Degree-one and subsingleton bundled linear equivalences -/

section Subsingleton

variable (R M N S : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N]

/-- Over a subsingleton index type `ι` with distinguished index `i : ι`, evaluation at slot `i`
identifies `R`-linear maps `M →ₗ[R] N` `S`-linearly with alternating maps `M [⋀^ι]→ₗ[R] N`,
upgrading `AlternatingMap.ofSubsingleton` to a `LinearEquiv`. -/
def ofSubsingletonLinearEquiv {ι : Type*} [Subsingleton ι] (i : ι) :
    (M →ₗ[R] N) ≃ₗ[S] (M [⋀^ι]→ₗ[R] N) where
  __ := ofSubsingleton R M N i
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- The `S`-linear equivalence between degree-one alternating maps `M [⋀^Fin 1]→ₗ[R] N` and
`R`-linear maps `M →ₗ[R] N`, sending `f` to `x ↦ f ![x]`, constructed as the inverse of
`AlternatingMap.ofSubsingletonLinearEquiv R M N S 0`. -/
def curryLeftZeroLinearEquiv : (M [⋀^Fin 1]→ₗ[R] N) ≃ₗ[S] (M →ₗ[R] N) :=
  (ofSubsingletonLinearEquiv R M N S (0 : Fin 1)).symm

variable {R M N S}

/-- The underlying bijection of `AlternatingMap.ofSubsingletonLinearEquiv` is
`AlternatingMap.ofSubsingleton`. -/
theorem ofSubsingletonLinearEquiv_def {ι : Type*} [Subsingleton ι] (i : ι) :
    (ofSubsingletonLinearEquiv R M N S i).toEquiv = ofSubsingleton R M N i :=
  rfl

/-- Evaluating `AlternatingMap.ofSubsingletonLinearEquiv R M N S i f` on `v : ι → M` yields
`f (v i)`. -/
@[simp, grind =]
theorem ofSubsingletonLinearEquiv_apply {ι : Type*} [Subsingleton ι] (i : ι)
    (f : M →ₗ[R] N) (v : ι → M) :
    ofSubsingletonLinearEquiv R M N S i f v = f (v i) :=
  rfl

/-- Applying the inverse of `AlternatingMap.ofSubsingletonLinearEquiv R M N S i` to `f` sends
`x : M` to `f (fun _ ↦ x)`. -/
@[simp, grind =]
theorem ofSubsingletonLinearEquiv_symm_apply {ι : Type*} [Subsingleton ι] (i : ι)
    (f : M [⋀^ι]→ₗ[R] N) (x : M) :
    (ofSubsingletonLinearEquiv R M N S i).symm f x = f fun _ ↦ x :=
  rfl

/-- Forgetting alternation identifies `AlternatingMap.ofSubsingletonLinearEquiv` with
`MultilinearMap.ofSubsingletonₗ`. -/
theorem toMultilinearMap_ofSubsingletonLinearEquiv {ι : Type*} [Subsingleton ι] (i : ι)
    (f : M →ₗ[R] N) :
    (ofSubsingletonLinearEquiv R M N S i f).toMultilinearMap =
      MultilinearMap.ofSubsingletonₗ S (RingHom.id R) M N i f :=
  rfl

/-- `AlternatingMap.curryLeftZeroLinearEquiv` is the symmetric equivalence of
`AlternatingMap.ofSubsingletonLinearEquiv` at `0 : Fin 1`. -/
theorem curryLeftZeroLinearEquiv_def :
    curryLeftZeroLinearEquiv R M N S =
      (ofSubsingletonLinearEquiv R M N S (0 : Fin 1)).symm :=
  rfl

/-- Applying `AlternatingMap.curryLeftZeroLinearEquiv R M N S` to a `1`-form `f` sends `x` to
`f ![x]`. -/
@[simp, grind =]
theorem curryLeftZeroLinearEquiv_apply (f : M [⋀^Fin 1]→ₗ[R] N) (x : M) :
    curryLeftZeroLinearEquiv R M N S f x = f ![x] := by
  change f (fun _ ↦ x) = f ![x]
  exact congrArg f (funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl)

/-- Applying the inverse of `AlternatingMap.curryLeftZeroLinearEquiv R M N S` to `f : M →ₗ[R] N`
evaluates `v : Fin 1 → M` to `f (v 0)`. -/
@[simp, grind =]
theorem curryLeftZeroLinearEquiv_symm_apply (f : M →ₗ[R] N) (v : Fin 1 → M) :
    (curryLeftZeroLinearEquiv R M N S).symm f v = f (v 0) :=
  rfl

/-- Compatibility of `AlternatingMap.curryLeft` on `Fin 1` with
`AlternatingMap.curryLeftZeroLinearEquiv` and `AlternatingMap.constLinearEquivOfIsEmpty`. -/
theorem curryLeft_apply_eq_constLinearEquivOfIsEmpty (f : M [⋀^Fin 1]→ₗ[R] N) (x : M) :
    f.curryLeft x = constLinearEquivOfIsEmpty (curryLeftZeroLinearEquiv R M N R f x) := by
  ext v
  rw [curryLeftZeroLinearEquiv_apply, curryLeft_apply_apply]
  change f (Matrix.vecCons x v) = f ![x]
  exact congrArg f (funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl)

/-- Evaluating `f.curryLeft x` on the unique empty tuple `v : Fin 0 → M` agrees with
`AlternatingMap.curryLeftZeroLinearEquiv`. -/
theorem curryLeft_apply_fin_zero (f : M [⋀^Fin 1]→ₗ[R] N) (x : M) (v : Fin 0 → M) :
    f.curryLeft x v = curryLeftZeroLinearEquiv R M N R f x := by
  rw [curryLeft_apply_eq_constLinearEquivOfIsEmpty]
  rfl

end Subsingleton

/-! ### Square-zero interior-product submodule and bundled uncurrying equivalence -/

section SquareZeroCurry

variable (R M N S : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] (n : ℕ)

/-- The `S`-submodule of `R`-linear families `g : M →ₗ[R] M [⋀^Fin (n + 1)]→ₗ[R] N` whose
interior product with the parameter vanishes identically: `∀ x : M, (g x).curryLeft x = 0`. -/
def squareZeroCurrySubmodule : Submodule S (M →ₗ[R] M [⋀^Fin (n + 1)]→ₗ[R] N) where
  carrier := {g | ∀ x : M, (g x).curryLeft x = 0}
  add_mem' {g₁ g₂} hg₁ hg₂ x := by simp [hg₁ x, hg₂ x]
  zero_mem' x := by simp
  smul_mem' s {g} hg x := by
    ext v
    have hx := congr($(hg x) v)
    simpa using congrArg (s • ·) hx

/-- Left currying and `AlternatingMap.uncurryLeft` assemble into an `S`-linear equivalence between
alternating maps in `n + 2` arguments and `AlternatingMap.squareZeroCurrySubmodule R M N S n`. -/
def curryLeftSubmoduleEquiv :
    (M [⋀^Fin (n + 2)]→ₗ[R] N) ≃ₗ[S] squareZeroCurrySubmodule R M N S n where
  toFun f := ⟨f.curryLeft, f.curryLeft_same⟩
  invFun g := uncurryLeft g.val g.property
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := uncurryLeft_curryLeft f
  right_inv g := Subtype.ext (curryLeft_uncurryLeft g.val g.property)

variable {R M N S n}

/-- Underlying carrier characterization of `AlternatingMap.squareZeroCurrySubmodule`. -/
theorem squareZeroCurrySubmodule_def :
    (squareZeroCurrySubmodule R M N S n : Set (M →ₗ[R] M [⋀^Fin (n + 1)]→ₗ[R] N)) =
      {g | ∀ x : M, (g x).curryLeft x = 0} :=
  rfl

/-- Membership criterion for `AlternatingMap.squareZeroCurrySubmodule`: a family `g` belongs to it
iff `(g x).curryLeft x = 0` for all `x : M`. -/
@[grind =]
theorem mem_squareZeroCurrySubmodule_iff {g : M →ₗ[R] M [⋀^Fin (n + 1)]→ₗ[R] N} :
    g ∈ squareZeroCurrySubmodule R M N S n ↔ ∀ x : M, (g x).curryLeft x = 0 :=
  Iff.rfl

/-- Evaluation formula for `AlternatingMap.curryLeftSubmoduleEquiv` as a subtype element. -/
theorem curryLeftSubmoduleEquiv_def (f : M [⋀^Fin (n + 2)]→ₗ[R] N) :
    curryLeftSubmoduleEquiv R M N S n f = ⟨f.curryLeft, f.curryLeft_same⟩ :=
  rfl

/-- Coercion of `AlternatingMap.curryLeftSubmoduleEquiv R M N S n f` to the ambient space is
`f.curryLeft`. -/
@[simp]
theorem coe_curryLeftSubmoduleEquiv_apply (f : M [⋀^Fin (n + 2)]→ₗ[R] N) :
    (curryLeftSubmoduleEquiv R M N S n f : M →ₗ[R] M [⋀^Fin (n + 1)]→ₗ[R] N) = f.curryLeft :=
  rfl

/-- The inverse of `AlternatingMap.curryLeftSubmoduleEquiv R M N S n` sends `g` to
`AlternatingMap.uncurryLeft g.1 g.2`. -/
@[simp]
theorem curryLeftSubmoduleEquiv_symm_apply (g : squareZeroCurrySubmodule R M N S n) :
    (curryLeftSubmoduleEquiv R M N S n).symm g = uncurryLeft g.val g.property :=
  rfl

end SquareZeroCurry

section SquareZeroWitnesses

private def intDetTwoBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring)

private def intDetTwoCurry : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ :=
  (ofSubsingletonLinearEquiv ℤ (ℤ × ℤ) ℤ ℤ (0 : Fin 1)).toLinearMap ∘ₗ intDetTwoBilin

private lemma intDetTwoCurry_same (x : ℤ × ℤ) :
    (intDetTwoCurry x).curryLeft x = 0 := by
  ext v
  simp only [curryLeft_apply_apply, intDetTwoCurry, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap, ofSubsingletonLinearEquiv_apply, Matrix.cons_val_zero,
        intDetTwoBilin,
    LinearMap.mk₂_apply, zero_apply]
  ring

/-- Non-vacuity witness on `ℤ × ℤ` (`n = 0`): the 2D determinant family
`(x, y) ↦ x.1 * y.2 - x.2 * y.1` defines a nonzero element of
`AlternatingMap.squareZeroCurrySubmodule ℤ (ℤ × ℤ) ℤ ℤ 0`. -/
theorem exists_mem_squareZeroCurrySubmodule_ne_zero :
    ∃ g : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ,
      g ∈ squareZeroCurrySubmodule ℤ (ℤ × ℤ) ℤ ℤ 0 ∧ g ≠ 0 := by
  refine ⟨intDetTwoCurry, mem_squareZeroCurrySubmodule_iff.mpr intDetTwoCurry_same, fun hg ↦ ?_⟩
  have h1 : intDetTwoCurry (1, 0) ![(0, 1)] = 0 := by rw [hg]; rfl
  simp [intDetTwoCurry, intDetTwoBilin] at h1

/-- Non-tautology witness on `ℤ × ℤ` (`n = 0`): the symmetric dot-product family
`(x, y) ↦ x.1 * y.1 + x.2 * y.2` does not lie in
`AlternatingMap.squareZeroCurrySubmodule ℤ (ℤ × ℤ) ℤ ℤ 0`. -/
theorem exists_notMem_squareZeroCurrySubmodule :
    ∃ g : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ,
      g ∉ squareZeroCurrySubmodule ℤ (ℤ × ℤ) ℤ ℤ 0 := by
  let dotBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1 + x.2 * y.2)
      (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring)
  let g : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ :=
    (ofSubsingletonLinearEquiv ℤ (ℤ × ℤ) ℤ ℤ (0 : Fin 1)).toLinearMap ∘ₗ dotBilin
  refine ⟨g, fun hg ↦ ?_⟩
  rw [mem_squareZeroCurrySubmodule_iff] at hg
  have h1 := congr($(hg (1, 0)) ![])
  simp [g, dotBilin] at h1

end SquareZeroWitnesses

/-! ### Cauchy radical submodule and nondegeneracy -/

section Radical

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The **Cauchy radical** (annihilating kernel) of an alternating map `f : M [⋀^ι]→ₗ[R] N`,
defined as the intersection `⨅ i : ι, f.toMultilinearMap.slotRadical i` of the slot radicals
of its underlying multilinear map. Equivalently, `x ∈ f.radical` iff `f v = 0` whenever some
coordinate of `v` equals `x` (`AlternatingMap.mem_radical_iff`). -/
def radical (f : M [⋀^ι]→ₗ[R] N) : Submodule R M :=
  ⨅ i : ι, f.toMultilinearMap.slotRadical i

/-- Definitional unfolding of `AlternatingMap.radical` as the infimum of the multilinear slot
radicals of `f.toMultilinearMap`. -/
theorem radical_eq_iInf_slotRadical (f : M [⋀^ι]→ₗ[R] N) :
    f.radical = ⨅ i : ι, f.toMultilinearMap.slotRadical i :=
  rfl

/-- Membership criterion for `AlternatingMap.radical`: `x ∈ f.radical` iff `f` vanishes on every
tuple taking the value `x` in some coordinate. -/
@[grind =]
theorem mem_radical_iff {f : M [⋀^ι]→ₗ[R] N} {x : M} :
    x ∈ f.radical ↔ ∀ (v : ι → M) (i : ι), v i = x → f v = 0 := by
  simp only [radical, Submodule.mem_iInf, MultilinearMap.mem_slotRadical_iff]
  exact forall_comm

/-- Underlying carrier characterization of `AlternatingMap.radical`. -/
theorem radical_def (f : M [⋀^ι]→ₗ[R] N) :
    (f.radical : Set M) = {x : M | ∀ (v : ι → M) (i : ι), v i = x → f v = 0} :=
  Set.ext fun _ ↦ mem_radical_iff

/-- Every multilinear slot radical of an alternating map `f` coincides with `f.radical`. -/
@[simp]
theorem slotRadical_toMultilinearMap_eq_radical (f : M [⋀^ι]→ₗ[R] N) (i : ι) :
    f.toMultilinearMap.slotRadical i = f.radical := by
  refine le_antisymm (le_iInf fun j ↦ ?_) (iInf_le _ i)
  rw [slotRadical_toMultilinearMap_eq_slotRadical f i j]

/-- Characterization of `x ∈ f.radical` via `Function.update` when `ι` has decidable equality. -/
theorem mem_radical_iff_update [DecidableEq ι] {f : M [⋀^ι]→ₗ[R] N} {x : M} :
    x ∈ f.radical ↔ ∀ (v : ι → M) (i : ι), f (Function.update v i x) = 0 := by
  simp only [radical, Submodule.mem_iInf, MultilinearMap.mem_slotRadical_iff_update]
  exact forall_comm

/-- The Cauchy radical of the zero alternating map is the entire module `⊤`. -/
@[simp]
theorem radical_zero : (0 : M [⋀^ι]→ₗ[R] N).radical = ⊤ :=
  iInf_eq_top.mpr MultilinearMap.slotRadical_zero

/-- Over an empty index type `ι`, every vector belongs vacuously to the radical of `f`. -/
theorem radical_of_isEmpty [IsEmpty ι] (f : M [⋀^ι]→ₗ[R] N) : f.radical = ⊤ := by
  rw [radical_eq_iInf_slotRadical, iInf_of_empty]

/-- The intersection of the radicals of two alternating maps is contained in the radical of their
sum. -/
theorem inf_radical_le_radical_add (f g : M [⋀^ι]→ₗ[R] N) :
    f.radical ⊓ g.radical ≤ (f + g).radical :=
  le_iInf fun i ↦ le_trans (inf_le_inf (iInf_le _ i) (iInf_le _ i))
    (MultilinearMap.inf_slotRadical_le_slotRadical_add f.toMultilinearMap g.toMultilinearMap i)

/-- Scaling an alternating map can only enlarge its radical. -/
theorem radical_le_radical_smul {S : Type*} [Monoid S] [DistribMulAction S N]
    [SMulCommClass R S N] (c : S) (f : M [⋀^ι]→ₗ[R] N) :
    f.radical ≤ (c • f).radical :=
  le_iInf fun i ↦ le_trans (iInf_le _ i)
    (MultilinearMap.slotRadical_le_slotRadical_smul c f.toMultilinearMap i)

/-- Post-composing an alternating map with a linear map can only enlarge its radical. -/
theorem le_radical_compAlternatingMap {N₂ : Type*} [AddCommMonoid N₂] [Module R N₂]
    (g : N →ₗ[R] N₂) (f : M [⋀^ι]→ₗ[R] N) :
    f.radical ≤ (g.compAlternatingMap f).radical :=
  le_iInf fun i ↦ le_trans (iInf_le _ i)
    (MultilinearMap.le_slotRadical_compMultilinearMap g f.toMultilinearMap i)

/-- Post-composing an alternating map with an injective linear map preserves its radical. -/
theorem radical_compAlternatingMap_of_injective {N₂ : Type*} [AddCommMonoid N₂] [Module R N₂]
    (g : N →ₗ[R] N₂) (hg : Function.Injective g) (f : M [⋀^ι]→ₗ[R] N) :
    (g.compAlternatingMap f).radical = f.radical :=
  iInf_congr fun i ↦
    MultilinearMap.slotRadical_compMultilinearMap_of_injective g hg f.toMultilinearMap i

/-- The preimage of `f.radical` along a linear map `g` is contained in the radical of the pullback
`f.compLinearMap g`. -/
theorem comap_radical_le_radical_compLinearMap {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    (f : M [⋀^ι]→ₗ[R] N) (g : M₂ →ₗ[R] M) :
    f.radical.comap g ≤ (f.compLinearMap g).radical :=
  le_iInf fun i ↦ le_trans (Submodule.comap_mono (iInf_le _ i))
    (MultilinearMap.comap_slotRadical_le_slotRadical_compLinearMap f.toMultilinearMap
      (fun _ ↦ g) i)

/-- Pulling back an alternating map along a surjective linear map `g` gives the preimage of its
radical under `g`. -/
theorem radical_compLinearMap_of_surjective {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    (f : M [⋀^ι]→ₗ[R] N) (g : M₂ →ₗ[R] M) (hg : Function.Surjective g) :
    (f.compLinearMap g).radical = f.radical.comap g := by
  rw [radical_eq_iInf_slotRadical, radical_eq_iInf_slotRadical, Submodule.comap_iInf]
  exact iInf_congr fun i ↦
    MultilinearMap.slotRadical_compLinearMap_of_surjective f.toMultilinearMap (fun _ ↦ g)
      fun _ _ ↦ hg

/-- Reindexing the argument slots of an alternating map preserves its Cauchy radical. -/
@[simp]
theorem radical_domDomCongr {ι' : Type*} (σ : ι ≃ ι') (f : M [⋀^ι]→ₗ[R] N) :
    (f.domDomCongr σ).radical = f.radical := by
  rw [radical_eq_iInf_slotRadical, radical_eq_iInf_slotRadical, ← σ.iInf_comp]
  exact iInf_congr fun i ↦ MultilinearMap.slotRadical_domDomCongr σ f.toMultilinearMap i

/-- For an alternating map in `n + 1` arguments, `x` belongs to `f.radical` if and only if its
interior product `f.curryLeft x` vanishes. -/
theorem mem_radical_fin_succ_iff {n : ℕ} {f : M [⋀^Fin (n + 1)]→ₗ[R] N} {x : M} :
    x ∈ f.radical ↔ f.curryLeft x = 0 := by
  rw [mem_radical_iff]
  refine ⟨fun hx ↦ ext fun v ↦ ?_, fun hx v i hv ↦ map_eq_zero_of_curryLeft_eq_zero hx hv⟩
  rw [curryLeft_apply_apply, zero_apply]
  exact hx (Matrix.vecCons x v) 0 rfl

/-- On `Fin (n + 1)`, the Cauchy radical of `f` coincides with the kernel of `f.curryLeft`. -/
theorem radical_eq_ker_curryLeft {n : ℕ} (f : M [⋀^Fin (n + 1)]→ₗ[R] N) :
    f.radical = LinearMap.ker f.curryLeft := by
  ext x
  exact mem_radical_fin_succ_iff

/-- Over a finite index type `ι`, translating every slot of `v` by a vector `w i ∈ f.radical`
leaves `f v` unchanged. -/
theorem map_add_mem_radical [Finite ι] (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) {w : ι → M}
    (hw : ∀ i, w i ∈ f.radical) : f (v + w) = f v :=
  f.toMultilinearMap.map_add_mem_slotRadical v fun i ↦ (Submodule.mem_iInf _).mp (hw i) i

/-- An alternating map `f : M [⋀^ι]→ₗ[R] N` is **nondegenerate** when its Cauchy radical
`f.radical` is the zero submodule `⊥`. Over any nonempty index type `ι`, this is equivalent to
slotwise nondegeneracy `f.toMultilinearMap.IsNondegenerate`
(`AlternatingMap.isNondegenerate_iff_toMultilinearMap`). -/
def IsNondegenerate (f : M [⋀^ι]→ₗ[R] N) : Prop :=
  f.radical = ⊥

/-- Definitional unfolding of `AlternatingMap.IsNondegenerate`. -/
theorem isNondegenerate_def (f : M [⋀^ι]→ₗ[R] N) :
    f.IsNondegenerate ↔ f.radical = ⊥ :=
  Iff.rfl

/-- An alternating map `f` is nondegenerate iff its Cauchy radical `f.radical` is `⊥`. -/
@[simp, grind =]
theorem isNondegenerate_iff {f : M [⋀^ι]→ₗ[R] N} :
    f.IsNondegenerate ↔ f.radical = ⊥ :=
  Iff.rfl

/-- The Cauchy radical of a nondegenerate alternating map is trivial. -/
theorem IsNondegenerate.radical_eq_bot {f : M [⋀^ι]→ₗ[R] N} (hf : f.IsNondegenerate) :
    f.radical = ⊥ :=
  hf

/-- Any vector in the Cauchy radical of a nondegenerate alternating map is zero. -/
theorem IsNondegenerate.eq_zero_of_mem_radical {f : M [⋀^ι]→ₗ[R] N}
    (hf : f.IsNondegenerate) {x : M} (hx : x ∈ f.radical) : x = 0 := by
  rwa [hf.radical_eq_bot, Submodule.mem_bot] at hx

/-- Over a nonempty index type `ι`, an alternating map `f` is nondegenerate if and only if its
underlying multilinear map `f.toMultilinearMap` is slotwise nondegenerate. -/
theorem isNondegenerate_iff_toMultilinearMap [Nonempty ι] (f : M [⋀^ι]→ₗ[R] N) :
    f.IsNondegenerate ↔ f.toMultilinearMap.IsNondegenerate := by
  rw [isNondegenerate_iff, MultilinearMap.isNondegenerate_iff]
  simp only [slotRadical_toMultilinearMap_eq_radical]
  exact ⟨fun h _ ↦ h, Nonempty.elim ‹Nonempty ι›⟩

/-- Over an empty index type `ι`, an alternating map `f` is nondegenerate if and only if its
domain `M` is a subsingleton. -/
theorem isNondegenerate_of_isEmpty_iff [IsEmpty ι] (f : M [⋀^ι]→ₗ[R] N) :
    f.IsNondegenerate ↔ Subsingleton M := by
  rw [isNondegenerate_iff, radical_of_isEmpty]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_,
    fun _ ↦ eq_bot_iff.mpr fun x _ ↦ (Submodule.mem_bot R).mpr (Subsingleton.elim x 0)⟩
  have hx : x ∈ (⊥ : Submodule R M) := h ▸ Submodule.mem_top
  exact (Submodule.mem_bot R).mp hx

/-- A two-variable alternating map `f : M [⋀^Fin 2]→ₗ[R] N` is nondegenerate if and only if its
associated bilinear map `f.toMultilinearMap.toBilinMap` satisfies Mathlib's
`LinearMap.Nondegenerate`. -/
theorem isNondegenerate_fin_two_iff_toBilinMap_nondegenerate (f : M [⋀^Fin 2]→ₗ[R] N) :
    f.IsNondegenerate ↔ f.toMultilinearMap.toBilinMap.Nondegenerate :=
  (isNondegenerate_iff_toMultilinearMap f).trans
    (MultilinearMap.isNondegenerate_fin_two_iff_toBilinMap_nondegenerate f.toMultilinearMap)

/-- A two-variable alternating map `f : M [⋀^Fin 2]→ₗ[R] N` is nondegenerate if and only if its
associated bilinear map `f.toMultilinearMap.toBilinMap` satisfies Mathlib's
`LinearMap.SeparatingLeft`. -/
theorem isNondegenerate_fin_two_iff_toBilinMap_separatingLeft (f : M [⋀^Fin 2]→ₗ[R] N) :
    f.IsNondegenerate ↔ f.toMultilinearMap.toBilinMap.SeparatingLeft := by
  rw [← MultilinearMap.isSlotNondegenerate_zero_iff_separatingLeft,
    MultilinearMap.isSlotNondegenerate_def, slotRadical_toMultilinearMap_eq_radical,
    isNondegenerate_iff]

/-- A two-variable alternating map `f : M [⋀^Fin 2]→ₗ[R] N` is nondegenerate if and only if its
associated bilinear map `f.toMultilinearMap.toBilinMap` satisfies Mathlib's
`LinearMap.SeparatingRight`. -/
theorem isNondegenerate_fin_two_iff_toBilinMap_separatingRight (f : M [⋀^Fin 2]→ₗ[R] N) :
    f.IsNondegenerate ↔ f.toMultilinearMap.toBilinMap.SeparatingRight := by
  rw [← MultilinearMap.isSlotNondegenerate_one_iff_separatingRight,
    MultilinearMap.isSlotNondegenerate_def, slotRadical_toMultilinearMap_eq_radical,
    isNondegenerate_iff]

/-- Post-composing an alternating map with an injective linear map preserves nondegeneracy. -/
theorem isNondegenerate_compAlternatingMap_of_injective {N₂ : Type*} [AddCommMonoid N₂]
    [Module R N₂] (g : N →ₗ[R] N₂) (hg : Function.Injective g) (f : M [⋀^ι]→ₗ[R] N) :
    (g.compAlternatingMap f).IsNondegenerate ↔ f.IsNondegenerate := by
  rw [isNondegenerate_iff, isNondegenerate_iff, radical_compAlternatingMap_of_injective g hg f]

/-- Transfer of `AlternatingMap.IsNondegenerate` across codomain linear equivalences
`LinearEquiv.alternatingMapCongrRight`. -/
theorem isNondegenerate_alternatingMapCongrRight_iff {N₂ : Type*} [AddCommMonoid N₂]
    [Module R N₂] (e : N ≃ₗ[R] N₂) (f : M [⋀^ι]→ₗ[R] N) :
    (e.alternatingMapCongrRight f).IsNondegenerate ↔ f.IsNondegenerate :=
  isNondegenerate_compAlternatingMap_of_injective e.toLinearMap e.injective f

/-- Transfer of `AlternatingMap.IsNondegenerate` across domain linear equivalences
`AlternatingMap.domLCongr`. -/
theorem isNondegenerate_domLCongr_iff {M₂ S : Type*} [AddCommMonoid M₂] [Module R M₂]
    [Semiring S] [Module S N] [SMulCommClass R S N] (e : M ≃ₗ[R] M₂) (f : M [⋀^ι]→ₗ[R] N) :
    (domLCongr R N ι S e f).IsNondegenerate ↔ f.IsNondegenerate := by
  rw [isNondegenerate_iff, isNondegenerate_iff, domLCongr_apply,
    radical_compLinearMap_of_surjective f e.symm.toLinearMap e.symm.surjective]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ ?_⟩
  · have he : e x ∈ f.radical.comap e.symm.toLinearMap := by simp [hx]
    rw [h, Submodule.mem_bot] at he
    exact e.injective (by simpa using he)
  · simp [h, LinearMap.ker_eq_bot_of_injective e.symm.injective]

/-- Transfer of `AlternatingMap.IsNondegenerate` across index equivalences
`AlternatingMap.domDomCongr`. -/
theorem isNondegenerate_domDomCongr_iff {ι' : Type*} (σ : ι ≃ ι') (f : M [⋀^ι]→ₗ[R] N) :
    (f.domDomCongr σ).IsNondegenerate ↔ f.IsNondegenerate := by
  rw [isNondegenerate_iff, isNondegenerate_iff, radical_domDomCongr]

end Radical

section RadicalNeg

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Negating an alternating map preserves its Cauchy radical. -/
@[simp]
theorem radical_neg (f : M [⋀^ι]→ₗ[R] N) : (-f).radical = f.radical :=
  iInf_congr fun i ↦ MultilinearMap.slotRadical_neg f.toMultilinearMap i

/-- Negating an alternating map preserves nondegeneracy. Tagged `@[simp high]` so it fires before
`isNondegenerate_iff` expands the predicate. -/
@[simp high]
theorem isNondegenerate_neg (f : M [⋀^ι]→ₗ[R] N) : (-f).IsNondegenerate ↔ f.IsNondegenerate := by
  rw [isNondegenerate_iff, isNondegenerate_iff, radical_neg]

end RadicalNeg

section RadicalCurryInjective

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

/-- Over a commutative ring and additive group modules, an alternating map in `n + 1` arguments is
nondegenerate if and only if its interior-product map `f.curryLeft` is injective. -/
theorem isNondegenerate_fin_succ_iff_curryLeft_injective (f : M [⋀^Fin (n + 1)]→ₗ[R] N) :
    f.IsNondegenerate ↔ Function.Injective f.curryLeft := by
  rw [isNondegenerate_iff, radical_eq_ker_curryLeft, LinearMap.ker_eq_bot]

end RadicalCurryInjective

section TopDegree

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- **Top-degree nondegeneracy dichotomy over fields.** On a vector space `V` of dimension `n + 1`
over a field `K`, a top-degree alternating form `ω : V [⋀^Fin (n + 1)]→ₗ[K] K` is nondegenerate if
and only if `ω ≠ 0`. -/
theorem isNondegenerate_topDegree_iff_ne_zero (hn : Module.finrank K V = n + 1)
    (ω : V [⋀^Fin (n + 1)]→ₗ[K] K) : ω.IsNondegenerate ↔ ω ≠ 0 := by
  rw [isNondegenerate_iff]
  refine ⟨fun h h0 ↦ ?_, fun hω ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · subst h0
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmem : v ∈ (0 : V [⋀^Fin (n + 1)]→ₗ[K] K).radical := by simp
    rw [h, Submodule.mem_bot] at hmem
    exact hv hmem
  · rw [radical_eq_ker_curryLeft, LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra hv
    exact hω (eq_zero_of_curryLeft_eq_zero hn ω hv hx)

end TopDegree

section NondegenerateWitnesses

/-- Non-vacuity witness on `ℤ × ℤ`: the 2D integer determinant form is nondegenerate. -/
theorem exists_isNondegenerate_fin_two :
    ∃ ω : (ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ, ω.IsNondegenerate := by
  refine ⟨uncurryLeft intDetTwoCurry intDetTwoCurry_same, ?_⟩
  rw [isNondegenerate_iff, radical_eq_ker_curryLeft, curryLeft_uncurryLeft, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  have h1 : intDetTwoCurry x ![(0, 1)] = 0 := by rw [hx]; rfl
  have h2 : intDetTwoCurry x ![(1, 0)] = 0 := by rw [hx]; rfl
  simp only [intDetTwoCurry, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    ofSubsingletonLinearEquiv_apply, Matrix.cons_val_zero, intDetTwoBilin,
    LinearMap.mk₂_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  exact Prod.ext h1 h2

/-- Non-tautology witness on `ℤ × ℤ × ℤ`: pulling back the 2D integer determinant along the
projection onto the first two coordinates yields a nonzero 2-form that is degenerate (with
`(0, 0, 1)` in its radical). -/
theorem exists_not_isNondegenerate_ne_zero :
    ∃ ω : (ℤ × ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ, ¬ ω.IsNondegenerate ∧ ω ≠ 0 := by
  let det₂ : (ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ := uncurryLeft intDetTwoCurry intDetTwoCurry_same
  let p : (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    { toFun x := (x.1, x.2.1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨det₂.compLinearMap p, fun hnd ↦ ?_, fun h0 ↦ ?_⟩
  · have hz : ((0, 0, 1) : ℤ × ℤ × ℤ) ∈ (det₂.compLinearMap p).radical :=
      mem_radical_iff.mpr fun v i hv ↦ det₂.map_coord_zero i (by simp [p, hv])
    have hz0 := hnd.eq_zero_of_mem_radical hz
    exact one_ne_zero (congrArg (fun x : ℤ × ℤ × ℤ ↦ x.2.2) hz0)
  · have h1 : det₂.compLinearMap p ![(1, 0, 0), (0, 1, 0)] = 0 := by rw [h0]; rfl
    simp [det₂, p, intDetTwoCurry, intDetTwoBilin, Fin.tail] at h1

end NondegenerateWitnesses

/-! ### Vector-valued conormal submodules, Galois connection, and quotient descent -/

section Conormal

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The `S`-submodule of alternating maps `f : M [⋀^ι]→ₗ[R] N` that are **conormal** to a
submodule `W ≤ M`, defined as the preimage of `MultilinearMap.conormalSubmodule (fun _ ↦ W) N S`
along `AlternatingMap.toMultilinearMapLM`. Equivalently, `f ∈ conormalSubmodule W ι N S` iff
`W ≤ f.radical` (`AlternatingMap.mem_conormalSubmodule_iff`). -/
def conormalSubmodule (W : Submodule R M) (ι N S : Type*) [AddCommMonoid N] [Module R N]
    [Semiring S] [Module S N] [SMulCommClass R S N] : Submodule S (M [⋀^ι]→ₗ[R] N) :=
  (MultilinearMap.conormalSubmodule (fun _ : ι ↦ W) N S).comap toMultilinearMapLM

variable {ι N S : Type*} [AddCommMonoid N] [Module R N] [Semiring S] [Module S N]
  [SMulCommClass R S N]

/-- Definitional unfolding of `AlternatingMap.conormalSubmodule` as the `Submodule.comap` of
`MultilinearMap.conormalSubmodule` along `AlternatingMap.toMultilinearMapLM`. -/
theorem conormalSubmodule_eq_comap (W : Submodule R M) :
    conormalSubmodule W ι N S =
      (MultilinearMap.conormalSubmodule (fun _ : ι ↦ W) N S).comap toMultilinearMapLM :=
  rfl

/-- Membership criterion for `AlternatingMap.conormalSubmodule`: `f` belongs to
`conormalSubmodule W ι N S` iff `W ≤ f.radical`. -/
@[simp, grind =]
theorem mem_conormalSubmodule_iff {W : Submodule R M} {f : M [⋀^ι]→ₗ[R] N} :
    f ∈ conormalSubmodule W ι N S ↔ W ≤ f.radical := by
  simp only [conormalSubmodule, Submodule.mem_comap, toMultilinearMapLM_apply,
    MultilinearMap.mem_conormalSubmodule_iff, radical_eq_iInf_slotRadical, le_iInf_iff]

/-- Underlying carrier characterization of `AlternatingMap.conormalSubmodule`. -/
theorem conormalSubmodule_def (W : Submodule R M) :
    (conormalSubmodule W ι N S : Set (M [⋀^ι]→ₗ[R] N)) = {f | W ≤ f.radical} :=
  Set.ext fun _ ↦ mem_conormalSubmodule_iff

/-- Every alternating map is conormal to the zero submodule `⊥`. -/
@[simp]
theorem conormalSubmodule_bot : conormalSubmodule (⊥ : Submodule R M) ι N S = ⊤ := by
  ext f
  simp

/-- `AlternatingMap.conormalSubmodule` reverses submodule inclusion. -/
theorem conormalSubmodule_antitone :
    Antitone (fun W : Submodule R M ↦ conormalSubmodule W ι N S) :=
  fun _ _ h ↦ Submodule.comap_mono (MultilinearMap.conormalSubmodule_antitone fun _ ↦ h)

/-- The **joint radical** of a family `F` of alternating maps `M [⋀^ι]→ₗ[R] N`, defined as the
intersection `⨅ f ∈ F, f.radical` of their Cauchy radicals. -/
def jointRadical (F : Set (M [⋀^ι]→ₗ[R] N)) : Submodule R M :=
  ⨅ f ∈ F, f.radical

/-- Definitional unfolding of `AlternatingMap.jointRadical`. -/
theorem jointRadical_def (F : Set (M [⋀^ι]→ₗ[R] N)) :
    jointRadical F = ⨅ f ∈ F, f.radical :=
  rfl

/-- Membership criterion for `AlternatingMap.jointRadical`: `x ∈ jointRadical F` iff `x ∈ f.radical`
for every `f ∈ F`. -/
@[grind =]
theorem mem_jointRadical_iff {F : Set (M [⋀^ι]→ₗ[R] N)} {x : M} :
    x ∈ jointRadical F ↔ ∀ f ∈ F, x ∈ f.radical := by
  simp [jointRadical]

/-- The joint radical of a family `F` of alternating maps equals the intersection over all slots
of the multilinear joint slot radicals of `toMultilinearMap '' F`. -/
theorem jointRadical_eq_iInf_jointSlotRadical (F : Set (M [⋀^ι]→ₗ[R] N)) :
    jointRadical F = ⨅ i : ι, MultilinearMap.jointSlotRadical (toMultilinearMap '' F) i := by
  ext x
  simp only [mem_jointRadical_iff, Submodule.mem_iInf, MultilinearMap.mem_jointSlotRadical_iff,
    Set.forall_mem_image, radical_eq_iInf_slotRadical]
  exact ⟨fun h i _ hf ↦ h _ hf i, fun h _ hf i ↦ h i hf⟩

variable (R M ι N S) in
/-- `AlternatingMap.conormalSubmodule` (into the order dual of `Submodule S (M [⋀^ι]→ₗ[R] N)`) and
`AlternatingMap.jointRadical` form an antitone Galois connection between submodules of `M` and
`S`-submodules of alternating maps. -/
theorem galoisConnection_conormalSubmodule :
    GaloisConnection
      (fun W : Submodule R M ↦ OrderDual.toDual (conormalSubmodule W ι N S))
      (fun K ↦ jointRadical (SetLike.coe (OrderDual.ofDual K))) := by
  intro W K
  change OrderDual.ofDual K ≤ conormalSubmodule W ι N S ↔
    W ≤ jointRadical (SetLike.coe (OrderDual.ofDual K))
  rw [jointRadical, le_iInf₂_iff]
  exact ⟨fun h f hf ↦ mem_conormalSubmodule_iff.mp (h hf),
    fun h _ hf ↦ mem_conormalSubmodule_iff.mpr (h _ hf)⟩

end Conormal

section QuotientDescent

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Specializing `AlternatingMap.conormalSubmodule` to scalar-valued forms (`N = S = R`) recovers
`Submodule.conormalForms`. -/
@[simp]
theorem conormalSubmodule_self_eq_conormalForms {ι : Type*} (W : Submodule R M) :
    conormalSubmodule W ι R R = W.conormalForms ι R := by
  ext α
  simp only [mem_conormalSubmodule_iff, Submodule.mem_conormalForms, IsMemLE.le_iff_mem_imp_mem,
    mem_radical_iff]
  exact ⟨fun h v j hv ↦ h hv v j rfl, fun h x hx v j hv ↦ h v j (hv ▸ hx)⟩

/-- Pulling back any alternating map on the quotient `M ⧸ W` along `W.mkQ` yields an element of
`AlternatingMap.conormalSubmodule W ι N S`. -/
theorem compLinearMap_mkQ_mem_conormalSubmodule {ι N S : Type*} [AddCommMonoid N] [Module R N]
    [Semiring S] [Module S N] [SMulCommClass R S N] (W : Submodule R M)
    (g : (M ⧸ W) [⋀^ι]→ₗ[R] N) :
    g.compLinearMap W.mkQ ∈ conormalSubmodule W ι N S :=
  MultilinearMap.compLinearMap_mkQ_mem_conormalSubmodule (S := S) (fun _ : ι ↦ W)
    g.toMultilinearMap

section LiftQ

variable {ι N : Type*} [Finite ι] [AddCommMonoid N] [Module R N]

/-- Descend an alternating map `f : M [⋀^ι]→ₗ[R] N` over a finite index type `ι` to the quotient
module `M ⧸ W` along any submodule `W ≤ f.radical`, built on `MultilinearMap.liftQ`. -/
noncomputable def liftQ (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical) :
    (M ⧸ W) [⋀^ι]→ₗ[R] N where
  __ := f.toMultilinearMap.liftQ (fun _ ↦ W)
    (MultilinearMap.liftQ_hyp_of_le_slotRadical (le_iInf_iff.mp hf))
  map_eq_zero_of_eq' v i j hij hne := by
    have hout :=
      f.toMultilinearMap.liftQ_apply (fun _ ↦ W)
        (MultilinearMap.liftQ_hyp_of_le_slotRadical (le_iInf_iff.mp hf)) fun k ↦ (v k).out
    simp only [Submodule.Quotient.mk_out] at hout
    exact hout.trans (f.map_eq_zero_of_eq _ (congrArg Quotient.out hij) hne)

/-- The underlying multilinear map of `AlternatingMap.liftQ` is `MultilinearMap.liftQ`. -/
theorem liftQ_def (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical) :
    (f.liftQ W hf).toMultilinearMap =
      f.toMultilinearMap.liftQ (fun _ ↦ W)
        (MultilinearMap.liftQ_hyp_of_le_slotRadical (le_iInf_iff.mp hf)) :=
  rfl

/-- Evaluating `f.liftQ W hf` on the quotient tuple `W.mkQ ∘ v` recovers `f v`. -/
@[simp, grind =]
theorem liftQ_mk (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical)
    (v : ι → M) :
    f.liftQ W hf (W.mkQ ∘ v) = f v :=
  f.toMultilinearMap.liftQ_apply (fun _ ↦ W)
    (MultilinearMap.liftQ_hyp_of_le_slotRadical (le_iInf_iff.mp hf)) v

/-- Evaluating `f.liftQ W hf` on `i ↦ Submodule.Quotient.mk (v i)` recovers `f v`. -/
@[simp]
theorem liftQ_apply_mk (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical)
    (v : ι → M) :
    f.liftQ W hf (fun i ↦ Submodule.Quotient.mk (v i)) = f v :=
  liftQ_mk f W hf v

/-- Pulling back `f.liftQ W hf` along `W.mkQ` recovers `f`. -/
@[simp]
theorem liftQ_compLinearMap_mkQ (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical) :
    (f.liftQ W hf).compLinearMap W.mkQ = f := by
  ext v
  exact liftQ_mk f W hf v

/-- Uniqueness of the descended alternating map `AlternatingMap.liftQ`: any `g` on `M ⧸ W` whose
pullback along `W.mkQ` equals `f` coincides with `f.liftQ W hf`. -/
theorem liftQ_unique (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical)
    {g : (M ⧸ W) [⋀^ι]→ₗ[R] N} (hg : g.compLinearMap W.mkQ = f) :
    g = f.liftQ W hf :=
  coe_multilinearMap_injective <|
    f.toMultilinearMap.liftQ_unique (fun _ ↦ W)
      (MultilinearMap.liftQ_hyp_of_le_slotRadical (le_iInf_iff.mp hf)) g.toMultilinearMap
      (congrArg toMultilinearMap hg)

/-- Descending the pullback `g.compLinearMap W.mkQ` along `W.mkQ` recovers `g`. -/
@[simp]
theorem compLinearMap_mkQ_liftQ (W : Submodule R M) (g : (M ⧸ W) [⋀^ι]→ₗ[R] N)
    (hg : W ≤ (g.compLinearMap W.mkQ).radical) :
    (g.compLinearMap W.mkQ).liftQ W hg = g :=
  (liftQ_unique (g.compLinearMap W.mkQ) W hg rfl).symm

/-- Pulling back the Cauchy radical of `f.liftQ W hf` along `W.mkQ` recovers `f.radical`. -/
theorem comap_mkQ_radical_liftQ (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical) :
    (f.liftQ W hf).radical.comap W.mkQ = f.radical := by
  rw [← radical_compLinearMap_of_surjective (f.liftQ W hf) W.mkQ W.mkQ_surjective,
    liftQ_compLinearMap_mkQ]

/-- The Cauchy radical of the descended alternating map `f.liftQ W hf` is the image of `f.radical`
under the quotient map `W.mkQ`. -/
@[simp]
theorem radical_liftQ (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical) :
    (f.liftQ W hf).radical = f.radical.map W.mkQ := by
  rw [← comap_mkQ_radical_liftQ f W hf, Submodule.map_comap_eq_self]
  rw [Submodule.range_mkQ]
  exact le_top

/-- The descended alternating map `f.liftQ W hf` on `M ⧸ W` is nondegenerate if and only if
`W = f.radical`. -/
theorem isNondegenerate_liftQ_iff (f : M [⋀^ι]→ₗ[R] N) (W : Submodule R M) (hf : W ≤ f.radical) :
    (f.liftQ W hf).IsNondegenerate ↔ W = f.radical := by
  rw [isNondegenerate_iff, radical_liftQ, ← le_bot_iff, Submodule.map_le_iff_le_comap]
  change f.radical ≤ W.mkQ.ker ↔ W = f.radical
  rw [Submodule.ker_mkQ]
  exact ⟨fun h ↦ le_antisymm hf h, fun h ↦ h.ge⟩

/-- Descending an alternating map `f` modulo its own Cauchy radical `f.radical` always yields a
nondegenerate alternating map on `M ⧸ f.radical`. -/
theorem isNondegenerate_liftQ_radical (f : M [⋀^ι]→ₗ[R] N) :
    (f.liftQ f.radical le_rfl).IsNondegenerate :=
  (isNondegenerate_liftQ_iff f f.radical le_rfl).mpr rfl

end LiftQ

/-- Explicit `S`-linear equivalence between alternating maps on the quotient `M ⧸ W` and the
conormal submodule `AlternatingMap.conormalSubmodule W ι N S`, with forward map given by pullback
along `W.mkQ` and inverse given by `AlternatingMap.liftQ`. -/
noncomputable def conormalSubmoduleEquiv (W : Submodule R M) (ι N S : Type*)
    [Finite ι] [AddCommMonoid N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] :
    ((M ⧸ W) [⋀^ι]→ₗ[R] N) ≃ₗ[S] conormalSubmodule W ι N S where
  toFun g := ⟨g.compLinearMap W.mkQ, compLinearMap_mkQ_mem_conormalSubmodule W g⟩
  invFun f := f.val.liftQ W (mem_conormalSubmodule_iff.mp f.property)
  map_add' g₁ g₂ := Subtype.ext (add_compLinearMap g₁ g₂ W.mkQ)
  map_smul' _ _ := Subtype.ext (ext fun _ ↦ rfl)
  left_inv g := compLinearMap_mkQ_liftQ W g _
  right_inv f := Subtype.ext (liftQ_compLinearMap_mkQ f.val W
      (mem_conormalSubmodule_iff.mp f.property))

section ConormalSubmoduleEquivLemmas

variable {ι N S : Type*} [Finite ι] [AddCommMonoid N] [Module R N] [Semiring S] [Module S N]
  [SMulCommClass R S N]

/-- Evaluation formula for `AlternatingMap.conormalSubmoduleEquiv` as a subtype element. -/
theorem conormalSubmoduleEquiv_def (W : Submodule R M) (g : (M ⧸ W) [⋀^ι]→ₗ[R] N) :
    conormalSubmoduleEquiv W ι N S g =
      ⟨g.compLinearMap W.mkQ, compLinearMap_mkQ_mem_conormalSubmodule W g⟩ :=
  rfl

/-- Coercion of `AlternatingMap.conormalSubmoduleEquiv W ι N S g` to the ambient alternating-map
space is `g.compLinearMap W.mkQ`. -/
@[simp]
theorem coe_conormalSubmoduleEquiv_apply (W : Submodule R M) (g : (M ⧸ W) [⋀^ι]→ₗ[R] N) :
    (conormalSubmoduleEquiv W ι N S g : M [⋀^ι]→ₗ[R] N) = g.compLinearMap W.mkQ :=
  rfl

/-- Applying the inverse of `AlternatingMap.conormalSubmoduleEquiv W ι N S` to `f` descends
`f.1` along `W` via `AlternatingMap.liftQ`. -/
@[simp]
theorem conormalSubmoduleEquiv_symm_apply (W : Submodule R M)
    (f : conormalSubmodule W ι N S) :
    (conormalSubmoduleEquiv W ι N S).symm f =
        f.val.liftQ W (mem_conormalSubmodule_iff.mp f.property) :=
  rfl

/-- In the scalar specialization `N = S = R`, `AlternatingMap.conormalSubmoduleEquiv` agrees
elementwise with `Submodule.conormalFormsEquiv`. -/
theorem coe_conormalSubmoduleEquiv_self_eq_conormalFormsEquiv (W : Submodule R M)
    (g : (M ⧸ W) [⋀^ι]→ₗ[R] R) :
    (conormalSubmoduleEquiv W ι R R g : M [⋀^ι]→ₗ[R] R) =
      (W.conormalFormsEquiv g : M [⋀^ι]→ₗ[R] R) := by
  simp

end ConormalSubmoduleEquivLemmas

end QuotientDescent

end AlternatingMap
