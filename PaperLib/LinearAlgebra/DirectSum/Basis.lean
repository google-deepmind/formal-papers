module

public import PaperLib.Algebra.DirectSum.Quotient
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.DirectSum.Basis

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Direct-Sum Bases, Homogeneous Linear Independence, and Rank Additivity

Extending `Mathlib.LinearAlgebra.DirectSum.Basis`, `TauCeti.LinearAlgebra.DirectSum.Basis`, and
`PaperLib.Algebra.DirectSum.Quotient`, this module develops four foundational aspects of the
linear algebra of external direct sums `⨁ i, M i` and internal direct-sum decompositions
`ℳ : ι → Submodule R M` over semirings, rings, and division rings:

1. **Collected bases and homogeneous linear independence**: for a family of `R`-bases
   `b : ∀ i, Module.Basis (η i) R (M i)` over a semiring `R`, `DirectSum.basis b` is the collected
   `R`-basis of `⨁ i, M i` indexed by `Σ i, η i`, with coordinate evaluation
   `DirectSum.basis_repr_apply` and generator evaluation `DirectSum.basis_apply`. Componentwise
   criteria characterize linear independence of degree-indexed families in `⨁ i, M i`
   (`DirectSum.linearIndependent_lof_iff`), in an internally decomposed module over a semiring
   (`DirectSum.linearIndependent_of_mem_iff`), and in any supremum-independent family of submodules
   over a ring without assuming exhaustiveness (`iSupIndep.linearIndependent_iff`).
2. **Freeness, finiteness, projectivity, and stratified bases**: across an internal direct-sum
   decomposition `ℳ` over a semiring `R`, freeness (`DirectSum.free_of_decomposition`),
   finite generation over finite index sets (`DirectSum.finite_of_decomposition`), and projectivity
   (`DirectSum.projective_iff_of_decomposition`) transfer between `M` and the summands `ℳ i`;
   similarly, for a homogeneous submodule `U`, freeness and projectivity reduce to the degreewise
   intersections `U ⊓ ℳ i` (`Submodule.IsHomogeneous.free_of_inf`,
   `Submodule.IsHomogeneous.projective_iff_inf`). Over a division ring `K`, choosing bases on each
   `U ⊓ 𝒱 i` assembles into a degree-stratified `K`-basis `Submodule.IsHomogeneous.stratifiedBasis`
   of `U` (`Submodule.IsHomogeneous.exists_stratified_basis`).
3. **Sharpness and non-vacuity witnesses**: over `ZMod 4`, the singleton trivial internal
   decomposition `DirectSum.zmod4SingletonPiece` has a free summand and homogeneous ideal
   `Ideal.span {(2 : ZMod 4)}` that is neither projective nor free
   (`DirectSum.not_projective_span_two_zmod4`, `DirectSum.not_free_span_two_zmod4`), showing that
   ambient summand freeness does not force freeness of homogeneous submodules over general
   commutative rings. A positive witness on `ℤ × ℤ` (`DirectSum.nonvacuous_stratified_free_intProd`)
   exhibits a proper nonzero homogeneous submodule with free degreewise intersections and additive
   finite rank.
4. **Cardinal-rank and finite-rank additivity**: over a semiring `R` satisfying
   `StrongRankCondition R`, cardinal rank is additive across internal decompositions of free
   summands (`DirectSum.lift_rank_eq_sum_of_decomposition`,
   `DirectSum.rank_eq_sum_of_decomposition`), across supremum-independent free submodule families
   over a ring (`iSupIndep.lift_rank_iSup_eq_sum`, `iSupIndep.rank_iSup_eq_sum`), and across
   homogeneous submodules with free intersections (`Submodule.IsHomogeneous.lift_rank_eq_sum_inf`,
   `Submodule.IsHomogeneous.rank_eq_sum_inf`), refining to `Module.finrank` sums for homogeneous
   submodules and quotients (`Submodule.IsHomogeneous.finrank_eq_sum_inf`,
   `Submodule.IsHomogeneous.finrank_quotient_eq_sum`) and degree-by-degree dimension decompositions
   over division rings (`Submodule.finrank_piece_eq_finrank_inf_add_finrank_quotient`,
   `Submodule.IsHomogeneous.finrank_eq_finrank_add_finrank_quotient`,
   `Submodule.IsHomogeneous.finrank_eq_sum_inf_add_quotient`).

## Main declarations

* `DirectSum.basis`, `DirectSum.basis_def`, `DirectSum.basis_repr_apply`, `DirectSum.basis_apply`,
  `DirectSum.basis_repr_lof_same`, `DirectSum.basis_repr_lof_of_ne`: collected `R`-basis on
  `⨁ i, M i` indexed by `Σ i, η i`.
* `DirectSum.linearIndependent_lof_iff`, `DirectSum.linearIndependent_of_mem_iff`,
  `iSupIndep.linearIndependent_iff`: componentwise criteria for homogeneous linear independence.
* `DirectSum.free_of_decomposition`, `DirectSum.finite_of_decomposition`,
  `DirectSum.projective_iff_of_decomposition`: freeness, finiteness, and projectivity of internally
  decomposed modules.
* `Submodule.IsHomogeneous.free_of_inf`, `Submodule.IsHomogeneous.projective_iff_inf`: freeness and
  projectivity of homogeneous submodules via `U ⊓ ℳ i`.
* `Submodule.IsHomogeneous.stratifiedBasis`, `Submodule.IsHomogeneous.exists_stratified_basis`:
  degree-stratified bases of homogeneous subspaces over division rings.
* `DirectSum.zmod4SingletonPiece`, `DirectSum.isHomogeneous_span_two_zmod4`,
  `DirectSum.not_projective_span_two_zmod4`, `DirectSum.not_free_span_two_zmod4`: sharpness
  counterexample over `ZMod 4`.
* `DirectSum.nonvacuous_stratified_free_intProd`: non-vacuous positive witness on `ℤ × ℤ`.
* `DirectSum.lift_rank_eq_sum_of_decomposition`, `DirectSum.rank_eq_sum_of_decomposition`,
  `iSupIndep.lift_rank_iSup_eq_sum`, `iSupIndep.rank_iSup_eq_sum`: cardinal-rank additivity for
  internal decompositions and supremum-independent free submodule families.
* `Submodule.IsHomogeneous.lift_rank_eq_sum_inf`, `Submodule.IsHomogeneous.rank_eq_sum_inf`,
  `Submodule.IsHomogeneous.finrank_eq_sum_inf`,
  `Submodule.IsHomogeneous.finrank_quotient_eq_sum`: cardinal-rank and finite-rank additivity for
  homogeneous submodules and quotients.
* `Submodule.finrank_piece_eq_finrank_inf_add_finrank_quotient`,
  `Submodule.IsHomogeneous.finrank_eq_finrank_add_finrank_quotient`,
  `Submodule.IsHomogeneous.finrank_eq_sum_inf_add_quotient`: degreewise and global finite-rank
  decompositions over division rings.
-/

public section

open scoped DirectSum

universe u v w

namespace DirectSum

section ExternalBasis

variable {R : Type*} [Semiring R] {ι : Type*} {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {η : ι → Type*}

/-- Given a family of `R`-bases `b i : Module.Basis (η i) R (M i)` over a semiring `R`,
`DirectSum.basis b` is the collected `R`-basis of the external direct sum `⨁ i, M i` indexed by
`Σ i, η i`, defined via the composite coordinate isomorphism
`(⨁ i, M i) ≃ₗ[R] (⨁ i, η i →₀ R) ≃ₗ[R] ((Σ i, η i) →₀ R)`. -/
noncomputable def basis (b : ∀ i, Module.Basis (η i) R (M i)) :
    Module.Basis (Σ i, η i) R (⨁ i, M i) :=
  .ofRepr
    ((congrLinearEquiv fun i ↦ (b i).repr).trans (sigmaFinsuppLequivDFinsupp R).symm)

/-- Definitional specification of `DirectSum.basis` in terms of `Module.Basis.ofRepr`,
`DirectSum.congrLinearEquiv`, and `sigmaFinsuppLequivDFinsupp`. -/
theorem basis_def (b : ∀ i, Module.Basis (η i) R (M i)) :
    DirectSum.basis b =
      Module.Basis.ofRepr
        ((congrLinearEquiv fun i ↦ (b i).repr).trans (sigmaFinsuppLequivDFinsupp R).symm) :=
  (rfl)

/-- Evaluating the coordinate representation of `DirectSum.basis b` on `x : ⨁ i, M i` at index
`p = ⟨i, k⟩` returns the `k`-th coordinate of `x i` with respect to `b i`. -/
@[simp, grind =]
theorem basis_repr_apply (b : ∀ i, Module.Basis (η i) R (M i)) (x : ⨁ i, M i) (p : Σ i, η i) :
    (DirectSum.basis b).repr x p = (b p.1).repr (x p.1) p.2 :=
  (rfl)

/-- Evaluating the collected basis `DirectSum.basis b` at index `p = ⟨i, k⟩` inserts the basis
vector `b i k` into the `i`-th summand via `DirectSum.lof`. -/
@[simp, grind =]
theorem basis_apply [DecidableEq ι] (b : ∀ i, Module.Basis (η i) R (M i)) (p : Σ i, η i) :
    DirectSum.basis b p = lof R ι M p.1 (b p.1 p.2) := by
  apply (DirectSum.basis b).repr.injective
  ext ⟨j, k⟩
  rw [Module.Basis.repr_self, basis_repr_apply]
  by_cases h : p.1 = j
  · cases p
    subst h
    simp [Finsupp.single_apply_left sigma_mk_injective]
  · rw [lof_eq_of, of_eq_of_ne _ _ _ (Ne.symm h), map_zero, _root_.zero_apply,
      Finsupp.single_eq_of_ne (fun hp ↦ h (congrArg Sigma.fst hp.symm))]

/-- Evaluating the coordinate representation of `DirectSum.basis b` on a summand element
`DirectSum.lof R ι M i m` at an index `⟨i, k⟩` in the same degree `i` recovers `(b i).repr m k`. -/
theorem basis_repr_lof_same [DecidableEq ι] (b : ∀ i, Module.Basis (η i) R (M i))
    (i : ι) (m : M i) (k : η i) :
    (DirectSum.basis b).repr (lof R ι M i m) ⟨i, k⟩ = (b i).repr m k := by
  rw [basis_repr_apply, lof_apply]

/-- Evaluating the coordinate representation of `DirectSum.basis b` on a summand element
`DirectSum.lof R ι M j m` at an index `⟨i, k⟩` with `j ≠ i` yields `0`. -/
theorem basis_repr_lof_of_ne [DecidableEq ι] (b : ∀ i, Module.Basis (η i) R (M i))
    {i j : ι} (hij : j ≠ i) (m : M j) (k : η i) :
    (DirectSum.basis b).repr (lof R ι M j m) ⟨i, k⟩ = 0 := by
  rw [basis_repr_apply, lof_eq_of, of_eq_of_ne _ _ _ hij.symm, map_zero, _root_.zero_apply]

/-- Over a semiring `R`, the combined family `(i, k) ↦ DirectSum.lof R ι M i (v i k)` in
`⨁ i, M i` is `R`-linearly independent if and only if `v i` is `R`-linearly independent in `M i`
for every `i : ι`. -/
theorem linearIndependent_lof_iff [DecidableEq ι] (v : ∀ i, η i → M i) :
    LinearIndependent R (fun p : Σ i, η i ↦ lof R ι M p.1 (v p.1 p.2)) ↔
      ∀ i, LinearIndependent R (v i) :=
  DFinsupp.linearIndependent_single_iff v

end ExternalBasis

section InternalLinearIndependent

variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [Decomposition ℳ]
  {η : ι → Type*} {v : ∀ i, η i → M}

/-- Given an internal direct-sum decomposition `ℳ` of an `R`-module `M` over a semiring `R` and
degreewise families `v i : η i → M` satisfying `v i k ∈ ℳ i`, the combined family
`(p : Σ i, η i) ↦ v p.1 p.2` is `R`-linearly independent in `M` if and only if `v i` is
`R`-linearly independent in `M` for every `i : ι`. -/
theorem linearIndependent_of_mem_iff (hv : ∀ i k, v i k ∈ ℳ i) :
    LinearIndependent R (fun p : Σ i, η i ↦ v p.1 p.2) ↔ ∀ i, LinearIndependent R (v i) := by
  let w : ∀ i, η i → ℳ i := fun i k ↦ ⟨v i k, hv i k⟩
  have hdecomp :
      ((decomposeLinearEquiv ℳ).toLinearMap ∘ fun p : Σ i, η i ↦ v p.1 p.2) =
        fun p : Σ i, η i ↦ lof R ι (fun i ↦ ℳ i) p.1 (w p.1 p.2) :=
    funext fun p ↦ decomposeLinearEquiv_apply_coe ℳ p.1 (w p.1 p.2)
  rw [← (decomposeLinearEquiv ℳ).toLinearMap.linearIndependent_iff_of_injOn
    (decomposeLinearEquiv ℳ).injective.injOn, hdecomp, linearIndependent_lof_iff]
  refine forall_congr' fun i ↦ ?_
  have hsub : v i = (ℳ i).subtype ∘ w i := rfl
  rw [hsub, (ℳ i).subtype.linearIndependent_iff_of_injOn Subtype.val_injective.injOn]

end InternalLinearIndependent

end DirectSum

section iSupIndepLinearIndependent

variable {R : Type u} [Ring R] {ι : Type v} {M : Type w} [AddCommGroup M] [Module R M]
  {ℳ : ι → Submodule R M}

/-- Over a ring `R`, for any supremum-independent family `ℳ : ι → Submodule R M` (without assuming
`⨆ i, ℳ i = ⊤`) and degreewise families `v i : η i → M` satisfying `v i k ∈ ℳ i`, the combined
family `(p : Σ i, η i) ↦ v p.1 p.2` is `R`-linearly independent in `M` if and only if `v i` is
`R`-linearly independent in `M` for every `i : ι`. -/
theorem iSupIndep.linearIndependent_iff {η : ι → Type*} {v : ∀ i, η i → M}
    (hℳ : iSupIndep ℳ) (hv : ∀ i k, v i k ∈ ℳ i) :
    LinearIndependent R (fun p : Σ i, η i ↦ v p.1 p.2) ↔ ∀ i, LinearIndependent R (v i) := by
  classical
  let w : ∀ i, η i → ℳ i := fun i k ↦ ⟨v i k, hv i k⟩
  have hcoe :
      (fun p : Σ i, η i ↦ v p.1 p.2) =
        DirectSum.coeLinearMap ℳ ∘
          fun p : Σ i, η i ↦ DirectSum.lof R ι (fun i ↦ ℳ i) p.1 (w p.1 p.2) :=
    funext fun p ↦ (DirectSum.coeLinearMap_lof ℳ p.1 (w p.1 p.2)).symm
  rw [hcoe, (DirectSum.coeLinearMap ℳ).linearIndependent_iff_of_injOn
    hℳ.dfinsupp_lsum_injective.injOn, DirectSum.linearIndependent_lof_iff]
  refine forall_congr' fun i ↦ ?_
  have hsub : v i = (ℳ i).subtype ∘ w i := rfl
  rw [hsub, (ℳ i).subtype.linearIndependent_iff_of_injOn Subtype.val_injective.injOn]

/-- Over a ring `R` satisfying `StrongRankCondition R`, the lifted cardinal rank of the supremum
`⨆ i, ℳ i` of a supremum-independent family `ℳ` of free `R`-submodules equals the cardinal sum of
the summand ranks. -/
theorem iSupIndep.lift_rank_iSup_eq_sum [StrongRankCondition R]
    (hℳ : iSupIndep ℳ) [∀ i, Module.Free R (ℳ i)] :
    Cardinal.lift.{v} (Module.rank R ↥(⨆ i, ℳ i)) =
      Cardinal.sum fun i ↦ Module.rank R (ℳ i) := by
  classical
  rw [← DirectSum.range_coeLinearMap]
  have h := lift_rank_range_of_injective (DirectSum.coeLinearMap ℳ) hℳ.dfinsupp_lsum_injective
  rw [rank_directSum, Cardinal.lift_umax.{w, v}, Cardinal.lift_id'.{w, v}] at h
  exact h

end iSupIndepLinearIndependent

section iSupIndepSameUniverseRank

variable {R : Type u} [Ring R] [StrongRankCondition R]
  {ι M : Type w} [AddCommGroup M] [Module R M] {ℳ : ι → Submodule R M}

/-- Same-universe version of `iSupIndep.lift_rank_iSup_eq_sum`: when the index type `ι` and module
`M` live in the same universe, `Module.rank R ↥(⨆ i, ℳ i)` equals `Cardinal.sum` of the ranks of
`ℳ i` for any supremum-independent family of free submodules. -/
theorem iSupIndep.rank_iSup_eq_sum (hℳ : iSupIndep ℳ) [∀ i, Module.Free R (ℳ i)] :
    Module.rank R ↥(⨆ i, ℳ i) = Cardinal.sum fun i ↦ Module.rank R (ℳ i) := by
  simpa only [Cardinal.lift_id] using hℳ.lift_rank_iSup_eq_sum

end iSupIndepSameUniverseRank

namespace DirectSum

section InternalFreeProjective

variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- If an `R`-module `M` over a semiring `R` has an internal direct-sum decomposition into free
`R`-submodules `ℳ i`, then `M` is free over `R`. -/
theorem free_of_decomposition [∀ i, Module.Free R (ℳ i)] : Module.Free R M :=
  Module.Free.of_equiv (decomposeLinearEquiv ℳ).symm

/-- If an `R`-module `M` over a semiring `R` has an internal direct-sum decomposition indexed by a
finite type `ι` into finitely generated `R`-submodules `ℳ i`, then `M` is finitely generated over
`R`. -/
theorem finite_of_decomposition [Finite ι] [∀ i, Module.Finite R (ℳ i)] : Module.Finite R M :=
  Module.Finite.equiv (decomposeLinearEquiv ℳ).symm

/-- For an `R`-module `M` equipped with an internal direct-sum decomposition `ℳ` over a semiring
`R`, `M` is projective over `R` if and only if every summand `ℳ i` is projective over `R`. -/
theorem projective_iff_of_decomposition :
    Module.Projective R M ↔ ∀ i, Module.Projective R (ℳ i) := by
  rw [← Module.Projective.directSum_iff (R := R) (M := fun i ↦ ℳ i)]
  exact ⟨fun _ ↦ Module.Projective.of_equiv (decomposeLinearEquiv ℳ),
    fun _ ↦ Module.Projective.of_equiv (decomposeLinearEquiv ℳ).symm⟩

end InternalFreeProjective

section InternalRank

variable {R : Type u} [Semiring R] [StrongRankCondition R]
  {ι : Type v} [DecidableEq ι] {M : Type w} [AddCommMonoid M] [Module R M]
  (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- Over a semiring `R` satisfying `StrongRankCondition R`, the lifted cardinal rank of an
internally decomposed module `M` whose summands `ℳ i` are free equals the cardinal sum of
`Module.rank R (ℳ i)`. -/
theorem lift_rank_eq_sum_of_decomposition [∀ i, Module.Free R (ℳ i)] :
    Cardinal.lift.{v} (Module.rank R M) = Cardinal.sum fun i ↦ Module.rank R (ℳ i) := by
  have h := (decomposeLinearEquiv ℳ).lift_rank_eq
  rw [rank_directSum, Cardinal.lift_umax.{w, v}, Cardinal.lift_id'.{w, v}] at h
  exact h

end InternalRank

section InternalRankSameUniverse

variable {R : Type u} [Semiring R] [StrongRankCondition R]
  {ι M : Type w} [DecidableEq ι] [AddCommMonoid M] [Module R M]
  (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- Same-universe version of `DirectSum.lift_rank_eq_sum_of_decomposition`: when `ι` and `M` live
in a common universe, `Module.rank R M = Cardinal.sum fun i ↦ Module.rank R (ℳ i)`. -/
theorem rank_eq_sum_of_decomposition [∀ i, Module.Free R (ℳ i)] :
    Module.rank R M = Cardinal.sum fun i ↦ Module.rank R (ℳ i) := by
  rw [(decomposeLinearEquiv ℳ).rank_eq, rank_directSum]

end InternalRankSameUniverse

end DirectSum

namespace Submodule

section HomogeneousFreeProjective

variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {U : Submodule R M}

private noncomputable def homogeneousInfEquiv (hU : U.IsHomogeneous ℳ) :
    U ≃ₗ[R] ⨁ i, ↥(U ⊓ ℳ i) :=
  DirectSum.decomposeSubmoduleLinearEquiv ℳ U hU

/-- If `U` is a homogeneous `R`-submodule of an internally decomposed `R`-module `M` over a
semiring `R` and every degreewise intersection `U ⊓ ℳ i` is free over `R`, then `U` is free over
`R`. -/
theorem IsHomogeneous.free_of_inf (hU : U.IsHomogeneous ℳ) [∀ i, Module.Free R ↥(U ⊓ ℳ i)] :
    Module.Free R U :=
  Module.Free.of_equiv (homogeneousInfEquiv hU).symm

/-- For a homogeneous `R`-submodule `U` of an internally decomposed `R`-module `M` over a semiring
`R`, `U` is projective over `R` if and only if every degreewise intersection `U ⊓ ℳ i` is
projective over `R`. -/
theorem IsHomogeneous.projective_iff_inf (hU : U.IsHomogeneous ℳ) :
    Module.Projective R U ↔ ∀ i, Module.Projective R ↥(U ⊓ ℳ i) := by
  rw [← Module.Projective.directSum_iff (R := R) (M := fun i ↦ ↥(U ⊓ ℳ i))]
  exact ⟨fun _ ↦ Module.Projective.of_equiv (homogeneousInfEquiv hU),
    fun _ ↦ Module.Projective.of_equiv (homogeneousInfEquiv hU).symm⟩

end HomogeneousFreeProjective

section StratifiedBasis

variable {K : Type u} {ι : Type v} {V : Type w} [DivisionRing K] [AddCommGroup V] [Module K V]
  [DecidableEq ι] {𝒱 : ι → Submodule K V} [DirectSum.Decomposition 𝒱]
  {U : Submodule K V}

/-- Given a homogeneous `K`-subspace `U` of an internally decomposed `K`-vector space `V` over a
division ring `K` and a choice of `K`-basis `e i : Module.Basis (η i) K ↥(U ⊓ 𝒱 i)` on each
degreewise intersection, `hU.stratifiedBasis e` is the collected `K`-basis of `U` indexed by
`Σ i, η i` obtained by transporting `DirectSum.basis e` across the canonical isomorphism
`(⨁ i, ↥(U ⊓ 𝒱 i)) ≃ₗ[K] U`. -/
noncomputable def IsHomogeneous.stratifiedBasis (hU : U.IsHomogeneous 𝒱)
    {η : ι → Type*} (e : ∀ i, Module.Basis (η i) K ↥(U ⊓ 𝒱 i)) :
    Module.Basis (Σ i, η i) K U :=
  (DirectSum.basis e).map (homogeneousInfEquiv hU).symm

/-- Definitional specification of `Submodule.IsHomogeneous.stratifiedBasis` via `DirectSum.basis`
and `DirectSum.decomposeSubmoduleLinearEquiv`. -/
theorem IsHomogeneous.stratifiedBasis_def (hU : U.IsHomogeneous 𝒱)
    {η : ι → Type*} (e : ∀ i, Module.Basis (η i) K ↥(U ⊓ 𝒱 i)) :
    hU.stratifiedBasis e =
      (DirectSum.basis e).map (DirectSum.decomposeSubmoduleLinearEquiv 𝒱 U hU).symm :=
  (rfl)

/-- Coercing the basis vector `hU.stratifiedBasis e p` at index `p = ⟨i, k⟩` to the ambient space
`V` recovers the degree-`i` basis vector `(e i k : V)`. -/
@[simp, grind =]
theorem IsHomogeneous.coe_stratifiedBasis_apply (hU : U.IsHomogeneous 𝒱)
    {η : ι → Type*} (e : ∀ i, Module.Basis (η i) K ↥(U ⊓ 𝒱 i)) (p : Σ i, η i) :
    (hU.stratifiedBasis e p : V) = (e p.1 p.2 : V) := by
  have hmap :
      hU.stratifiedBasis e p = (homogeneousInfEquiv hU).symm (DirectSum.basis e p) :=
    Module.Basis.map_apply _ _ _
  rw [hmap, DirectSum.basis_apply]
  exact DirectSum.decomposeSubmoduleLinearEquiv_symm_lof 𝒱 U hU p.1 (e p.1 p.2)

/-- Every basis vector `hU.stratifiedBasis e p` at index `p = ⟨i, k⟩` lies in the degree-`i`
intersection `U ⊓ 𝒱 i`. -/
theorem IsHomogeneous.stratifiedBasis_mem_inf (hU : U.IsHomogeneous 𝒱)
    {η : ι → Type*} (e : ∀ i, Module.Basis (η i) K ↥(U ⊓ 𝒱 i)) (p : Σ i, η i) :
    (hU.stratifiedBasis e p : V) ∈ U ⊓ 𝒱 p.1 := by
  rw [hU.coe_stratifiedBasis_apply]
  exact (e p.1 p.2).property

/-- Over any division ring `K`, every homogeneous `K`-subspace `U` of an internally decomposed
`K`-vector space `V` admits a degree-stratified `K`-basis indexed by `Σ i, η i` (for degreewise
index sets `η i ⊆ ↥(U ⊓ 𝒱 i)`) whose basis vector at `(i, k)` lies in `U ⊓ 𝒱 i`. -/
theorem IsHomogeneous.exists_stratified_basis (hU : U.IsHomogeneous 𝒱) :
    ∃ (η : ι → Type w) (b : Module.Basis (Σ i, η i) K U),
      ∀ p : Σ i, η i, (b p : V) ∈ U ⊓ 𝒱 p.1 := by
  let e : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex K ↥(U ⊓ 𝒱 i)) K ↥(U ⊓ 𝒱 i) :=
    fun i ↦ Module.Free.chooseBasis K ↥(U ⊓ 𝒱 i)
  exact ⟨fun i ↦ Module.Free.ChooseBasisIndex K ↥(U ⊓ 𝒱 i), hU.stratifiedBasis e,
    hU.stratifiedBasis_mem_inf e⟩

end StratifiedBasis

section HomogeneousRank

variable {R : Type u} [Semiring R] [StrongRankCondition R]
  {ι : Type v} [DecidableEq ι] {M : Type w} [AddCommMonoid M] [Module R M]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {U : Submodule R M}

/-- Over a semiring `R` satisfying `StrongRankCondition R`, the lifted cardinal rank of a
homogeneous `R`-submodule `U` whose degreewise intersections `U ⊓ ℳ i` are free equals the cardinal
sum of `Module.rank R ↥(U ⊓ ℳ i)`. -/
theorem IsHomogeneous.lift_rank_eq_sum_inf (hU : U.IsHomogeneous ℳ)
    [∀ i, Module.Free R ↥(U ⊓ ℳ i)] :
    Cardinal.lift.{v} (Module.rank R U) = Cardinal.sum fun i ↦ Module.rank R ↥(U ⊓ ℳ i) := by
  have h := (homogeneousInfEquiv hU).lift_rank_eq
  rw [rank_directSum, Cardinal.lift_umax.{w, v}, Cardinal.lift_id'.{w, v}] at h
  exact h

/-- Over a semiring `R` satisfying `StrongRankCondition R` and a finite index type `ι`, if `U` is a
homogeneous `R`-submodule such that every `U ⊓ ℳ i` is finite and free over `R`, then
`Module.finrank R U = ∑ i, Module.finrank R ↥(U ⊓ ℳ i)`. -/
theorem IsHomogeneous.finrank_eq_sum_inf [Fintype ι] (hU : U.IsHomogeneous ℳ)
    [∀ i, Module.Free R ↥(U ⊓ ℳ i)] [∀ i, Module.Finite R ↥(U ⊓ ℳ i)] :
    Module.finrank R U = ∑ i, Module.finrank R ↥(U ⊓ ℳ i) := by
  rw [(homogeneousInfEquiv hU).finrank_eq, Module.finrank_directSum]

end HomogeneousRank

section HomogeneousRankSameUniverse

variable {R : Type u} [Semiring R] [StrongRankCondition R]
  {ι M : Type w} [DecidableEq ι] [AddCommMonoid M] [Module R M]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {U : Submodule R M}

/-- Same-universe version of `Submodule.IsHomogeneous.lift_rank_eq_sum_inf`: when `ι` and `M` live
in a common universe, `Module.rank R U = Cardinal.sum fun i ↦ Module.rank R ↥(U ⊓ ℳ i)`. -/
theorem IsHomogeneous.rank_eq_sum_inf (hU : U.IsHomogeneous ℳ)
    [∀ i, Module.Free R ↥(U ⊓ ℳ i)] :
    Module.rank R U = Cardinal.sum fun i ↦ Module.rank R ↥(U ⊓ ℳ i) := by
  rw [(homogeneousInfEquiv hU).rank_eq, rank_directSum]

end HomogeneousRankSameUniverse

section HomogeneousQuotientFinrank

variable {R : Type u} [Ring R] [StrongRankCondition R]
  {ι : Type v} [DecidableEq ι] [Fintype ι] {M : Type w} [AddCommGroup M] [Module R M]
  {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
  {U : Submodule R M}

private noncomputable def homogeneousQuotientEquiv (hU : U.IsHomogeneous ℳ) :
    (M ⧸ U) ≃ₗ[R] ⨁ i, (ℳ i ⧸ U.comap (ℳ i).subtype) :=
  DirectSum.quotientDecomposeLinearEquiv ℳ U hU

/-- Over a ring `R` satisfying `StrongRankCondition R` and a finite index type `ι`, if `U` is a
homogeneous `R`-submodule such that every degreewise quotient `ℳ i ⧸ U.comap (ℳ i).subtype` is
finitely generated and free over `R`, then `Module.finrank R (M ⧸ U)` is the sum of the degreewise
quotient `finrank`s. -/
theorem IsHomogeneous.finrank_quotient_eq_sum (hU : U.IsHomogeneous ℳ)
    [∀ i, Module.Free R (ℳ i ⧸ U.comap (ℳ i).subtype)]
    [∀ i, Module.Finite R (ℳ i ⧸ U.comap (ℳ i).subtype)] :
    Module.finrank R (M ⧸ U) = ∑ i, Module.finrank R (ℳ i ⧸ U.comap (ℳ i).subtype) := by
  rw [(homogeneousQuotientEquiv hU).finrank_eq, Module.finrank_directSum]

end HomogeneousQuotientFinrank

section DivisionRingPieceFinrank

variable {K ι V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (𝒱 : ι → Submodule K V) (U : Submodule K V)

/-- Over a division ring `K`, for any finite-dimensional `K`-vector space `V`, any family of
subspaces `𝒱 : ι → Submodule K V`, and any subspace `U : Submodule K V`, every piece `𝒱 i`
satisfies `finrank K (𝒱 i) = finrank K ↥(U ⊓ 𝒱 i) + finrank K (𝒱 i ⧸ U.comap (𝒱 i).subtype)`. -/
theorem finrank_piece_eq_finrank_inf_add_finrank_quotient (i : ι) :
    Module.finrank K (𝒱 i) =
      Module.finrank K ↥(U ⊓ 𝒱 i) + Module.finrank K (𝒱 i ⧸ U.comap (𝒱 i).subtype) := by
  let e : ↥(U.comap (𝒱 i).subtype) ≃ₗ[K] ↥(U ⊓ 𝒱 i) :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨x.property, x.val.property⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, x.property.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← (U.comap (𝒱 i).subtype).finrank_quotient_add_finrank, add_comm, e.finrank_eq]

end DivisionRingPieceFinrank

section DivisionRingHomogeneousFinrank

variable {K ι V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [DecidableEq ι] [Fintype ι]
  {𝒱 : ι → Submodule K V} [DirectSum.Decomposition 𝒱]
  {U : Submodule K V}

/-- Over a division ring `K`, for a finite-dimensional `K`-vector space `V` internally decomposed
by `𝒱` over a finite index type `ι` and a homogeneous subspace `U`, global rank--nullity
`finrank K V = finrank K U + finrank K (V ⧸ U)` coincides with the sum of the degreewise submodule
and quotient dimensions. -/
theorem IsHomogeneous.finrank_eq_finrank_add_finrank_quotient (hU : U.IsHomogeneous 𝒱) :
    Module.finrank K V = Module.finrank K U + Module.finrank K (V ⧸ U) ∧
      Module.finrank K U = ∑ i, Module.finrank K ↥(U ⊓ 𝒱 i) ∧
      Module.finrank K (V ⧸ U) = ∑ i, Module.finrank K (𝒱 i ⧸ U.comap (𝒱 i).subtype) := by
  have : ∀ i, Module.Finite K (𝒱 i ⧸ U.comap (𝒱 i).subtype) := fun i ↦ inferInstance
  exact ⟨by rw [← U.finrank_quotient_add_finrank, add_comm],
    hU.finrank_eq_sum_inf, hU.finrank_quotient_eq_sum⟩

/-- Over a division ring `K`, for a finite-dimensional `K`-vector space `V` internally decomposed
by `𝒱` over a finite index type `ι` and a homogeneous subspace `U`, the ambient dimension refines
degree by degree as
`finrank K V = ∑ i, (finrank K ↥(U ⊓ 𝒱 i) + finrank K (𝒱 i ⧸ U.comap (𝒱 i).subtype))`. -/
theorem IsHomogeneous.finrank_eq_sum_inf_add_quotient (hU : U.IsHomogeneous 𝒱) :
    Module.finrank K V =
      ∑ i, (Module.finrank K ↥(U ⊓ 𝒱 i) + Module.finrank K (𝒱 i ⧸ U.comap (𝒱 i).subtype)) := by
  obtain ⟨hV, hU_sum, hQ_sum⟩ := hU.finrank_eq_finrank_add_finrank_quotient
  rw [hV, hU_sum, hQ_sum, ← Finset.sum_add_distrib]

end DivisionRingHomogeneousFinrank

end Submodule

namespace DirectSum

section SharpnessAndWitnesses

/-- The trivial singleton (`Unit`-indexed) submodule family on `ZMod 4` sending `()` to `⊤`. -/
def zmod4SingletonPiece : Unit → Submodule (ZMod 4) (ZMod 4) :=
  fun _ ↦ ⊤

/-- Definitional specification of `DirectSum.zmod4SingletonPiece`. -/
theorem zmod4SingletonPiece_def :
    zmod4SingletonPiece = fun _ : Unit ↦ (⊤ : Submodule (ZMod 4) (ZMod 4)) :=
  (rfl)

/-- Evaluating `DirectSum.zmod4SingletonPiece` at any `u : Unit` yields `⊤`. -/
@[simp, grind =]
theorem zmod4SingletonPiece_apply (u : Unit) :
    zmod4SingletonPiece u = ⊤ :=
  (rfl)

/-- The singleton family `DirectSum.zmod4SingletonPiece` forms an internal direct-sum decomposition
of `ZMod 4`. -/
theorem isInternal_zmod4SingletonPiece : IsInternal zmod4SingletonPiece := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    ext i
    cases i
    have hx : DirectSum.coeAddMonoidHom zmod4SingletonPiece x = (x () : ZMod 4) := by
      have hself : x = of (fun i ↦ zmod4SingletonPiece i) () (x ()) :=
        DirectSum.ext fun j ↦ by
          cases j
          exact (of_eq_same (β := fun i ↦ zmod4SingletonPiece i) () (x ())).symm
      conv_lhs => rw [hself]
      exact DirectSum.coeAddMonoidHom_of zmod4SingletonPiece () (x ())
    have hy : DirectSum.coeAddMonoidHom zmod4SingletonPiece y = (y () : ZMod 4) := by
      have hself : y = of (fun i ↦ zmod4SingletonPiece i) () (y ()) :=
        DirectSum.ext fun j ↦ by
          cases j
          exact (of_eq_same (β := fun i ↦ zmod4SingletonPiece i) () (y ())).symm
      conv_lhs => rw [hself]
      exact DirectSum.coeAddMonoidHom_of zmod4SingletonPiece () (y ())
    exact hx.symm.trans (hxy.trans hy)
  · intro m
    exact ⟨of (fun i ↦ zmod4SingletonPiece i) () ⟨m, Submodule.mem_top⟩,
      DirectSum.coeAddMonoidHom_of zmod4SingletonPiece () ⟨m, Submodule.mem_top⟩⟩

/-- Internal direct-sum decomposition instance for the singleton family
`DirectSum.zmod4SingletonPiece` on `ZMod 4`. -/
noncomputable instance instDecompositionZMod4SingletonPiece :
    Decomposition zmod4SingletonPiece :=
  isInternal_zmod4SingletonPiece.chooseDecomposition

/-- Every summand of `DirectSum.zmod4SingletonPiece` is a free `ZMod 4`-module. -/
instance instFreeZMod4SingletonPiece (u : Unit) :
    Module.Free (ZMod 4) (zmod4SingletonPiece u) :=
  Module.Free.of_equiv (LinearEquiv.ofTop (⊤ : Submodule (ZMod 4) (ZMod 4)) rfl).symm

/-- The ideal `2 • (ZMod 4) = Ideal.span {(2 : ZMod 4)}` is homogeneous with respect to the
singleton internal decomposition `DirectSum.zmod4SingletonPiece`. -/
theorem isHomogeneous_span_two_zmod4 :
    (Ideal.span {(2 : ZMod 4)}).IsHomogeneous zmod4SingletonPiece := by
  intro i m hm
  have hm_top : m ∈ zmod4SingletonPiece i := Submodule.mem_top
  rwa [decompose_of_mem_same zmod4SingletonPiece hm_top]

/-- Sharpness counterexample over `ZMod 4`: although `ZMod 4` is internally decomposed into the
free summand `DirectSum.zmod4SingletonPiece ()` and `Ideal.span {(2 : ZMod 4)}` is homogeneous,
`Ideal.span {(2 : ZMod 4)}` is not projective over `ZMod 4`. -/
theorem not_projective_span_two_zmod4 :
    ¬ Module.Projective (ZMod 4) ↥(Ideal.span {(2 : ZMod 4)}) := by
  intro hproj
  let U : Submodule (ZMod 4) (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have h2mem : (2 : ZMod 4) ∈ U := Ideal.subset_span (Set.mem_singleton _)
  let π : ZMod 4 →ₗ[ZMod 4] U :=
    { toFun := fun r ↦ ⟨r * 2, by rw [← smul_eq_mul]; exact U.smul_mem r h2mem⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext (add_mul r₁ r₂ 2)
      map_smul' := fun c r ↦ Subtype.ext (mul_assoc c r 2) }
  have hsurj : Function.Surjective π := by
    rintro ⟨u, hu⟩
    rw [Ideal.mem_span_singleton'] at hu
    obtain ⟨r, rfl⟩ := hu
    exact ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let u2 : U := ⟨2, h2mem⟩
  have hpi : (s u2) * 2 = (2 : ZMod 4) :=
    congrArg Subtype.val (DFunLike.congr_fun hs u2)
  have h2u2 : (2 : ZMod 4) • u2 = 0 := by
    apply Subtype.ext
    change (2 : ZMod 4) * 2 = 0
    decide
  have h2s : (2 : ZMod 4) * s u2 = 0 := by
    simpa [map_smul, smul_eq_mul] using congrArg s h2u2
  have hcontra : (2 : ZMod 4) = 0 := by
    rw [← hpi, mul_comm, h2s]
  exact absurd hcontra (by decide)

/-- Sharpness counterexample over `ZMod 4`: the homogeneous submodule `Ideal.span {(2 : ZMod 4)}`
inside the free summand `DirectSum.zmod4SingletonPiece ()` is not free over `ZMod 4`. -/
theorem not_free_span_two_zmod4 :
    ¬ Module.Free (ZMod 4) ↥(Ideal.span {(2 : ZMod 4)}) := by
  intro hfree
  exact not_projective_span_two_zmod4 Module.Projective.of_free

open scoped Pointwise

private def intProdCoordPiece : Bool → Submodule ℤ (ℤ × ℤ)
  | false => (⊤ : Submodule ℤ ℤ).prod ⊥
  | true => (⊥ : Submodule ℤ ℤ).prod ⊤

private theorem isInternal_intProdCoordPiece : IsInternal intProdCoordPiece := by
  rw [isInternal_submodule_iff_isCompl intProdCoordPiece Bool.false_ne_true
    (by ext b; cases b <;> simp)]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext ⟨x, y⟩
    simp only [intProdCoordPiece, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top,
      Submodule.mem_bot, true_and, Prod.mk_eq_zero, and_comm]
  · ext ⟨x, y⟩
    simp only [Submodule.mem_top, iff_true]
    have hsplit : ((x, y) : ℤ × ℤ) = (x, 0) + (0, y) := by ext <;> simp
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨Submodule.mem_top, rfl⟩ ⟨rfl, Submodule.mem_top⟩

private noncomputable instance instDecompositionIntProdCoordPiece :
    Decomposition intProdCoordPiece :=
  isInternal_intProdCoordPiece.chooseDecomposition

/-- Non-vacuous positive witness on `ℤ × ℤ`: under the coordinate internal decomposition into two
rank-one `ℤ`-submodules, the proper nonzero lattice `U = (2ℤ) × (3ℤ)` is homogeneous, has free
degreewise intersections `U ⊓ ℳ i`, and hence is free of `ℤ`-`finrank` `2 = 1 + 1`. -/
theorem nonvacuous_stratified_free_intProd :
    ∃ (ℳ : Bool → Submodule ℤ (ℤ × ℤ)) (_ : Decomposition ℳ) (U : Submodule ℤ (ℤ × ℤ)),
      U.IsHomogeneous ℳ ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧
      Module.Free ℤ U ∧ Module.Projective ℤ U ∧
      Module.finrank ℤ U = 2 := by
  let U : Submodule ℤ (ℤ × ℤ) :=
    ((2 : ℤ) • (⊤ : Submodule ℤ ℤ)).prod ((3 : ℤ) • (⊤ : Submodule ℤ ℤ))
  have hmem2 : ∀ z : ℤ, z ∈ (2 : ℤ) • (⊤ : Submodule ℤ ℤ) ↔ ∃ k : ℤ, 2 * k = z := by
    intro z
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hmem3 : ∀ z : ℤ, z ∈ (3 : ℤ) • (⊤ : Submodule ℤ ℤ) ↔ ∃ k : ℤ, 3 * k = z := by
    intro z
    simp [Submodule.mem_smul_pointwise_iff_exists]
  have hdecomp_false :
      ∀ p : ℤ × ℤ, (decompose intProdCoordPiece p false : ℤ × ℤ) = (p.1, 0) := by
    rintro ⟨a, b⟩
    have ha : ((a, 0) : ℤ × ℤ) ∈ intProdCoordPiece false := ⟨Submodule.mem_top, rfl⟩
    have hb : ((0, b) : ℤ × ℤ) ∈ intProdCoordPiece true := ⟨rfl, Submodule.mem_top⟩
    have hab : ((a, b) : ℤ × ℤ) = (a, 0) + (0, b) := by ext <;> simp
    conv_lhs => rw [hab]
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      decompose_of_mem_same intProdCoordPiece ha,
      decompose_of_mem_ne intProdCoordPiece hb (by decide), add_zero]
  have hdecomp_true :
      ∀ p : ℤ × ℤ, (decompose intProdCoordPiece p true : ℤ × ℤ) = (0, p.2) := by
    rintro ⟨a, b⟩
    have ha : ((a, 0) : ℤ × ℤ) ∈ intProdCoordPiece false := ⟨Submodule.mem_top, rfl⟩
    have hb : ((0, b) : ℤ × ℤ) ∈ intProdCoordPiece true := ⟨rfl, Submodule.mem_top⟩
    have hab : ((a, b) : ℤ × ℤ) = (a, 0) + (0, b) := by ext <;> simp
    conv_lhs => rw [hab]
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add,
      decompose_of_mem_ne intProdCoordPiece ha (by decide),
      decompose_of_mem_same intProdCoordPiece hb, zero_add]
  have hU : U.IsHomogeneous intProdCoordPiece := by
    intro b p hp
    cases b with
    | false =>
      rw [hdecomp_false]
      exact ⟨hp.1, Submodule.zero_mem _⟩
    | true =>
      rw [hdecomp_true]
      exact ⟨Submodule.zero_mem _, hp.2⟩
  let eFalse : ℤ ≃ₗ[ℤ] ↥(U ⊓ intProdCoordPiece false) :=
    { toFun := fun k ↦ ⟨(2 * k, 0), ⟨⟨(hmem2 (2 * k)).mpr ⟨k, rfl⟩, Submodule.zero_mem _⟩,
        ⟨Submodule.mem_top, rfl⟩⟩⟩
      invFun := fun x ↦ x.val.1 / 2
      map_add' := fun a b ↦ Subtype.ext (Prod.ext (mul_add 2 a b) (add_zero 0).symm)
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext (by dsimp; ring) (smul_zero c).symm)
      left_inv := fun k ↦ by dsimp; omega
      right_inv := by
        rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨_, hb⟩⟩⟩
        obtain ⟨k, rfl⟩ := (hmem2 a).mp ha
        change b = 0 at hb
        subst hb
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        dsimp
        omega }
  let eTrue : ℤ ≃ₗ[ℤ] ↥(U ⊓ intProdCoordPiece true) :=
    { toFun := fun k ↦ ⟨(0, 3 * k), ⟨⟨Submodule.zero_mem _, (hmem3 (3 * k)).mpr ⟨k, rfl⟩⟩,
        ⟨rfl, Submodule.mem_top⟩⟩⟩
      invFun := fun x ↦ x.val.2 / 3
      map_add' := fun a b ↦ Subtype.ext (Prod.ext (add_zero 0).symm (mul_add 3 a b))
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext (smul_zero c).symm (by dsimp; ring))
      left_inv := fun k ↦ by dsimp; omega
      right_inv := by
        rintro ⟨⟨a, b⟩, ⟨⟨_, hb⟩, ⟨ha, _⟩⟩⟩
        obtain ⟨k, rfl⟩ := (hmem3 b).mp hb
        change a = 0 at ha
        subst ha
        apply Subtype.ext
        refine Prod.ext rfl ?_
        dsimp
        omega }
  have hfree : ∀ b : Bool, Module.Free ℤ ↥(U ⊓ intProdCoordPiece b) := by
    intro b
    cases b
    · exact Module.Free.of_equiv eFalse
    · exact Module.Free.of_equiv eTrue
  have hfin : ∀ b : Bool, Module.Finite ℤ ↥(U ⊓ intProdCoordPiece b) := by
    intro b
    cases b
    · exact Module.Finite.equiv eFalse
    · exact Module.Finite.equiv eTrue
  have hfreeU : Module.Free ℤ U := hU.free_of_inf
  have hprojU : Module.Projective ℤ U := by
    rw [hU.projective_iff_inf]
    intro b
    exact Module.Projective.of_free
  have hfinrankU : Module.finrank ℤ U = 2 := by
    rw [hU.finrank_eq_sum_inf, Fintype.sum_bool, ← eTrue.finrank_eq, ← eFalse.finrank_eq,
      Module.finrank_self]
  have h23 : ((2, 3) : ℤ × ℤ) ∈ U := ⟨(hmem2 2).mpr ⟨1, by ring⟩, (hmem3 3).mpr ⟨1, by ring⟩⟩
  refine ⟨intProdCoordPiece, inferInstance, U, hU, ?_, ?_, hfreeU, hprojU, hfinrankU⟩
  · intro hbot
    rw [hbot, Submodule.mem_bot] at h23
    exact absurd (congrArg Prod.fst h23) (by decide)
  · intro htop
    have h11 : ((1, 1) : ℤ × ℤ) ∈ U := htop ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := (hmem2 1).mp h11.1
    omega

end SharpnessAndWitnesses

end DirectSum
