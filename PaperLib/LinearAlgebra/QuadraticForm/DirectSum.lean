/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Arbitrary Indexed Orthogonal Direct Sums of Quadratic Maps

For an arbitrary (possibly infinite) index type `ι` and a family of `R`-modules `M i` equipped with
quadratic maps `Q i : QuadraticMap R (M i) P` into a common target module `P`, the direct sum
`⨁ i, M i` carries a canonical orthogonal direct-sum quadratic map
`PaperLib.QuadraticMap.directSum Q` evaluating on `x : ⨁ i, M i` as the finitely supported sum of
`Q i (x i)` over the support of `x`.

Unlike `QuadraticMap.pi` on the full Cartesian product `∀ i, M i`, which requires `[Fintype ι]`,
`PaperLib.QuadraticMap.directSum` requires no finiteness hypotheses on `ι` and works over any
commutative semiring `R`. Over a finite index type `[Fintype ι]`,
`DirectSum.linearEquivFunOnFintype` furnishes a canonical isometric equivalence
`PaperLib.QuadraticMap.IsometryEquiv.directSumPi` onto `QuadraticMap.pi Q`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.QuadraticMap.directSum`: orthogonal direct sum of a family of quadratic maps on
  `⨁ i, M i`.
- `PaperLib.QuadraticMap.directSumLinearMap`: `PaperLib.QuadraticMap.directSum` bundled as an
  `R`-linear map.
- `PaperLib.QuadraticMap.Isometry.lof`: canonical `i`-th summand inclusion as an injective isometry.
- `PaperLib.QuadraticMap.Isometry.directSum`: functorial assembly of summand isometries on direct
  sums.
- `PaperLib.QuadraticMap.IsometryEquiv.directSum`: functorial assembly of summand isometric
  equivalences.
- `PaperLib.QuadraticMap.IsometryEquiv.directSumReindex`: reindexing isometric equivalence along
  `σ : κ ≃ ι`.
- `PaperLib.QuadraticMap.IsometryEquiv.directSumPi`: isometric equivalence with `QuadraticMap.pi`
  when `[Fintype ι]`.

## Main results

- `PaperLib.QuadraticMap.mem_ker_polarBilin_directSum_iff`: coordinatewise characterization of the
  polar kernel of `PaperLib.QuadraticMap.directSum`.
- `PaperLib.QuadraticMap.mem_radical_directSum_iff_of_isSMulRegular`: coordinatewise
  characterization of the quadratic radical when scalar multiplication by `2` is regular on `P`.
- `PaperLib.QuadraticMap.nondegenerate_directSum_iff`: when `2` is invertible in `R`,
  `directSum Q` is nondegenerate if and only if every `Q i` is nondegenerate.
- `PaperLib.QuadraticMap.exists_mem_radical_directSum_not_forall_mem_radical_zmod_two`:
  characteristic-`2` counterexample showing coordinatewise radical membership is strictly stronger
  without `2`-regularity.
- `PaperLib.QuadraticMap.posDef_directSum_iff`: `directSum Q` is positive definite if and only if
  every `Q i` is positive definite.
- `PaperLib.QuadraticMap.posDef_and_anisotropic_directSum_sq_int_nat`: positive-definite and
  anisotropic sum-of-squares form on the infinitely generated `ℤ`-module `⨁ _ : ℕ, ℤ`.

## References

- Nicolas Bourbaki, *Algèbre. Chapitre IX: Formes sesquilinéaires et formes quadratiques*,
  Springer, 2007, ISBN 978-3-540-35338-6.
- Max-Albert Knus, *Quadratic and Hermitian Forms over Rings*, Grundlehren der mathematischen
  Wissenschaften 294, Springer, 1991, doi:10.1007/978-3-642-75401-2.
* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

open QuadraticMap
open scoped DirectSum

namespace PaperLib.QuadraticMap

variable {ι κ R S : Type*} {M N K : ι → Type*} {P : Type*}

section Semiring

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [AddCommMonoid P] [Module R P]

private lemma classical_dfinsuppSum_eq [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) (x : ⨁ i, M i) :
    @DFinsupp.sum ι P M (Classical.decEq ι) _ (fun _ m ↦ Classical.dec (m ≠ 0)) _ x
      (fun i xᵢ ↦ Q i xᵢ) = DFinsupp.sum x fun i xᵢ ↦ Q i xᵢ := by
  congr!

/-- The orthogonal direct sum of a family of `R`-quadratic maps `Q i : QuadraticMap R (M i) P`
over an arbitrary index type `ι`, evaluating on `x : ⨁ i, M i` as the finitely supported sum of
`Q i (x i)`. -/
noncomputable def directSum (Q : ∀ i, QuadraticMap R (M i) P) :
    QuadraticMap R (⨁ i, M i) P where
  toFun x :=
    @DFinsupp.sum ι P M (Classical.decEq ι) _ (fun _ m ↦ Classical.dec (m ≠ 0)) _ x
      fun i xᵢ ↦ Q i xᵢ
  toFun_smul a x := by
    classical
    rw [classical_dfinsuppSum_eq, classical_dfinsuppSum_eq,
      DFinsupp.sum_of_support_subset (DFinsupp.support_smul a x) (fun i _ ↦ map_zero (Q i)),
      DFinsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Q i).map_smul a (x i)
  exists_companion' := by
    classical
    choose B hB using fun i ↦ (Q i).exists_companion
    refine ⟨DirectSum.toModule R ι ((⨁ j, M j) →ₗ[R] P) fun i ↦
      (B i).compl₂ (DirectSum.component R ι M i), fun x y ↦ ?_⟩
    let s : Finset ι := x.support ∪ y.support ∪ (x + y).support
    have hx : x.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
    have hy : y.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
    have hxy : (x + y).support ⊆ s := Finset.subset_union_right
    rw [classical_dfinsuppSum_eq, classical_dfinsuppSum_eq, classical_dfinsuppSum_eq,
      DFinsupp.sum_of_support_subset hxy (fun i _ ↦ map_zero (Q i)),
      DFinsupp.sum_of_support_subset hx (fun i _ ↦ map_zero (Q i)),
      DFinsupp.sum_of_support_subset hy (fun i _ ↦ map_zero (Q i))]
    have hB_apply : (DirectSum.toModule R ι ((⨁ j, M j) →ₗ[R] P)
        (fun i ↦ (B i).compl₂ (DirectSum.component R ι M i)) x) y =
        ∑ i ∈ s, B i (x i) (y i) := by
      change (DFinsupp.sumAddHom
        (fun i ↦ ((B i).compl₂ (DirectSum.component R ι M i)).toAddMonoidHom) x) y = _
      rw [DFinsupp.sumAddHom_apply, LinearMap.dfinsuppSum_apply,
        DFinsupp.sum_of_support_subset hx (fun i _ ↦ by simp)]
      rfl
    rw [hB_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hB i (x i) (y i)

/-- Evaluating `QuadraticMap.directSum` as a `DFinsupp.sum`. -/
@[simp, grind =]
theorem directSum_apply [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) (x : ⨁ i, M i) :
    directSum Q x = DFinsupp.sum x fun i xᵢ ↦ Q i xᵢ :=
  classical_dfinsuppSum_eq Q x

/-- Evaluating `QuadraticMap.directSum` as a finite sum over `DFinsupp.support`. -/
theorem directSum_eq_sum_support [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) (x : ⨁ i, M i) :
    directSum Q x = ∑ i ∈ x.support, Q i (x i) :=
  directSum_apply Q x

/-- Evaluating `QuadraticMap.directSum` over any finite index set containing the support of `x`. -/
theorem directSum_eq_sum_of_support_subset [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) {x : ⨁ i, M i} {s : Finset ι} (hs : x.support ⊆ s) :
    directSum Q x = ∑ i ∈ s, Q i (x i) := by
  rw [directSum_apply, DFinsupp.sum_of_support_subset hs (fun i _ ↦ map_zero (Q i))]

/-- Evaluating `QuadraticMap.directSum Q` on `DFinsupp.single i u` recovers `Q i u`. -/
@[simp]
theorem directSum_single [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) (u : M i) :
    directSum Q (DFinsupp.single i u) = Q i u := by
  classical
  rw [directSum_apply, DFinsupp.sum_single_index (map_zero (Q i))]

/-- Evaluating `QuadraticMap.directSum Q` on `DirectSum.of M i u` recovers `Q i u`. -/
@[simp]
theorem directSum_of [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) (u : M i) :
    directSum Q (DirectSum.of M i u) = Q i u :=
  directSum_single Q i u

/-- Evaluating the orthogonal direct sum on the `i`-th canonical linear inclusion recovers `Q i`. -/
@[simp]
theorem directSum_lof [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) (u : M i) :
    directSum Q (DirectSum.lof R ι M i u) = Q i u :=
  directSum_single Q i u

/-- The orthogonal direct sum of the zero family of quadratic maps is zero. -/
@[simp]
theorem directSum_zero : directSum (0 : ∀ i, QuadraticMap R (M i) P) = 0 := by
  classical
  ext x
  simp [directSum_apply]

/-- `QuadraticMap.directSum` preserves pointwise addition of families of quadratic maps. -/
@[simp]
theorem directSum_add (Q Q' : ∀ i, QuadraticMap R (M i) P) :
    directSum (Q + Q') = directSum Q + directSum Q' := by
  classical
  ext x
  simp [directSum_apply, DFinsupp.sum, Finset.sum_add_distrib]

/-- `QuadraticMap.directSum` commutes with scalar multiplication by a monoid `S`. -/
@[simp]
theorem directSum_smul [Monoid S] [DistribMulAction S P] [SMulCommClass S R P]
    (c : S) (Q : ∀ i, QuadraticMap R (M i) P) :
    directSum (c • Q) = c • directSum Q := by
  classical
  ext x
  simp [directSum_apply, DFinsupp.sum, Finset.smul_sum]

variable (R M P) in
/-- The orthogonal direct sum of quadratic maps bundled as an `R`-linear map in the family `Q`. -/
@[expose]
noncomputable def directSumLinearMap :
    (∀ i, QuadraticMap R (M i) P) →ₗ[R] QuadraticMap R (⨁ i, M i) P where
  toFun := directSum
  map_add' := directSum_add
  map_smul' := directSum_smul

/-- Applying `directSumLinearMap R M P` to a family `Q` returns `directSum Q`. -/
@[simp, grind =]
theorem directSumLinearMap_apply (Q : ∀ i, QuadraticMap R (M i) P) :
    directSumLinearMap R M P Q = directSum Q :=
  rfl

/-- The `i`-th canonical linear inclusion `DirectSum.lof R ι M i` as a quadratic isometry from
`Q i` into `PaperLib.QuadraticMap.directSum Q`. -/
@[expose]
noncomputable def Isometry.lof [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) :
    Q i →qᵢ PaperLib.QuadraticMap.directSum Q where
  toLinearMap := DirectSum.lof R ι M i
  map_app' := directSum_lof Q i

/-- The underlying linear map of `Isometry.lof Q i` is `DirectSum.lof R ι M i`. -/
@[simp]
theorem Isometry.toLinearMap_lof [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) :
    (Isometry.lof Q i).toLinearMap = DirectSum.lof R ι M i :=
  rfl

/-- Applying `Isometry.lof Q i` to `u` yields `DirectSum.lof R ι M i u`. -/
@[simp, grind =]
theorem Isometry.lof_apply [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) (u : M i) :
    Isometry.lof Q i u = DirectSum.lof R ι M i u :=
  rfl

/-- Each canonical summand isometry `PaperLib.QuadraticMap.Isometry.lof Q i` is injective. -/
theorem Isometry.lof_injective [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) (i : ι) :
    Function.Injective (Isometry.lof Q i) :=
  DirectSum.of_injective i

/-- Distinct summands in `PaperLib.QuadraticMap.directSum` are mutually orthogonal: for `i ≠ j`,
the direct-sum quadratic map on `DirectSum.lof R ι M i x + DirectSum.lof R ι M j y` is
`Q i x + Q j y`. -/
theorem directSum_lof_add_lof_of_ne [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    {i j : ι} (hij : i ≠ j) (x : M i) (y : M j) :
    directSum Q (DirectSum.lof R ι M i x + DirectSum.lof R ι M j y) = Q i x + Q j y := by
  classical
  have hsub : (DirectSum.lof R ι M i x + DirectSum.lof R ι M j y).support ⊆ {i, j} := by
    refine DFinsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact DFinsupp.support_single_subset.trans (Finset.subset_union_left (s₂ := {j}))
    · exact DFinsupp.support_single_subset.trans (Finset.subset_union_right (s₁ := {i}))
  rw [directSum_eq_sum_of_support_subset Q hsub, Finset.sum_pair hij]
  simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j x hij.symm,
    DirectSum.of_eq_of_ne j i y hij]

/-- Vectors in distinct summands of `PaperLib.QuadraticMap.directSum` are orthogonal in the sense of
`QuadraticMap.IsOrtho`. -/
theorem IsOrtho.lof_lof_of_ne [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    {i j : ι} (hij : i ≠ j) (x : M i) (y : M j) :
    (directSum Q).IsOrtho (DirectSum.lof R ι M i x) (DirectSum.lof R ι M j y) := by
  rw [isOrtho_def, directSum_lof_add_lof_of_ne Q hij x y, directSum_lof, directSum_lof]

/-- Two vectors in the same summand `i` are orthogonal in `directSum Q` if and only if they are
orthogonal for `Q i`. -/
@[simp]
theorem isOrtho_lof_lof_same_iff [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    (i : ι) (x y : M i) :
    (directSum Q).IsOrtho (DirectSum.lof R ι M i x) (DirectSum.lof R ι M i y) ↔
      (Q i).IsOrtho x y := by
  rw [isOrtho_def, isOrtho_def, ← map_add (DirectSum.lof R ι M i),
    directSum_lof, directSum_lof, directSum_lof]

end Semiring

section Functorial

variable [CommSemiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  [AddCommMonoid P] [Module R P]

/-- A family of quadratic isometries `f i : Q i →qᵢ Q' i` assembles to an isometry between the
orthogonal direct sums `PaperLib.QuadraticMap.directSum Q` and
`PaperLib.QuadraticMap.directSum Q'`. -/
@[expose]
noncomputable def Isometry.directSum
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (f : ∀ i, Q i →qᵢ Q' i) :
    PaperLib.QuadraticMap.directSum Q →qᵢ PaperLib.QuadraticMap.directSum Q' where
  toLinearMap := DirectSum.lmap fun i ↦ (f i).toLinearMap
  map_app' x := by
    classical
    change PaperLib.QuadraticMap.directSum Q'
      (DFinsupp.mapRange (fun i m ↦ f i m) (fun i ↦ map_zero (f i)) x) =
      PaperLib.QuadraticMap.directSum Q x
    rw [directSum_apply, directSum_apply,
      DFinsupp.sum_mapRange_index (fun i ↦ map_zero (Q' i))]
    exact Finset.sum_congr rfl fun i _ ↦ (f i).map_app (x i)

/-- The underlying linear map of `Isometry.directSum f` is `DirectSum.lmap` of the summand linear
maps. -/
@[simp]
theorem Isometry.toLinearMap_directSum
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (f : ∀ i, Q i →qᵢ Q' i) :
    (Isometry.directSum f).toLinearMap = DirectSum.lmap fun i ↦ (f i).toLinearMap :=
  rfl

/-- The `i`-th coordinate of `Isometry.directSum f x` is `f i (x i)`. -/
@[simp, grind =]
theorem Isometry.directSum_apply
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (f : ∀ i, Q i →qᵢ Q' i) (x : ⨁ i, M i) (i : ι) :
    Isometry.directSum f x i = f i (x i) :=
  rfl

/-- `Isometry.directSum f` sends `DirectSum.lof R ι M i u` to `DirectSum.lof R ι N i (f i u)`. -/
@[simp]
theorem Isometry.directSum_lof [DecidableEq ι]
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (f : ∀ i, Q i →qᵢ Q' i) (i : ι) (u : M i) :
    Isometry.directSum f (DirectSum.lof R ι M i u) = DirectSum.lof R ι N i (f i u) :=
  DirectSum.lmap_lof (fun j ↦ (f j).toLinearMap) i u

/-- Assembling the identity isometries on each summand gives the identity isometry on
`PaperLib.QuadraticMap.directSum Q`. -/
@[simp]
theorem Isometry.directSum_id (Q : ∀ i, QuadraticMap R (M i) P) :
    Isometry.directSum (fun i ↦ QuadraticMap.Isometry.id (Q i)) =
      QuadraticMap.Isometry.id (PaperLib.QuadraticMap.directSum Q) :=
  QuadraticMap.Isometry.ext fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- `Isometry.directSum` is functorial with respect to composition of summand isometries. -/
@[simp]
theorem Isometry.directSum_comp [∀ i, AddCommMonoid (K i)] [∀ i, Module R (K i)]
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    {Q'' : ∀ i, QuadraticMap R (K i) P}
    (g : ∀ i, Q' i →qᵢ Q'' i) (f : ∀ i, Q i →qᵢ Q' i) :
    Isometry.directSum (fun i ↦ (g i).comp (f i)) =
      (Isometry.directSum g).comp (Isometry.directSum f) :=
  QuadraticMap.Isometry.ext fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- A family of quadratic isometric equivalences `e i : (Q i).IsometryEquiv (Q' i)` assembles to
an isometric equivalence between `PaperLib.QuadraticMap.directSum Q` and
`PaperLib.QuadraticMap.directSum Q'`. -/
@[expose]
noncomputable def IsometryEquiv.directSum
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) :
    (PaperLib.QuadraticMap.directSum Q).IsometryEquiv (PaperLib.QuadraticMap.directSum Q') where
  toLinearEquiv := DirectSum.congrLinearEquiv fun i ↦ (e i).toLinearEquiv
  map_app' x := (Isometry.directSum fun i ↦ (e i).toIsometry).map_app x

/-- The underlying linear equivalence of `IsometryEquiv.directSum e` is
`DirectSum.congrLinearEquiv` of the summand linear equivalences. -/
@[simp]
theorem IsometryEquiv.toLinearEquiv_directSum
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) :
    (IsometryEquiv.directSum e).toLinearEquiv =
      DirectSum.congrLinearEquiv fun i ↦ (e i).toLinearEquiv :=
  rfl

/-- The `i`-th coordinate of `IsometryEquiv.directSum e x` is `e i (x i)`. -/
@[simp, grind =]
theorem IsometryEquiv.directSum_apply
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) (x : ⨁ i, M i) (i : ι) :
    IsometryEquiv.directSum e x i = e i (x i) :=
  rfl

/-- The inverse of `IsometryEquiv.directSum e` is the direct sum of the inverses `(e i).symm`. -/
@[simp]
theorem IsometryEquiv.directSum_symm
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) :
    (IsometryEquiv.directSum e).symm = IsometryEquiv.directSum fun i ↦ (e i).symm :=
  rfl

/-- The `i`-th coordinate of `(IsometryEquiv.directSum e).symm y` is `(e i).symm (y i)`. -/
@[simp, grind =]
theorem IsometryEquiv.directSum_symm_apply
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) (y : ⨁ i, N i) (i : ι) :
    (IsometryEquiv.directSum e).symm y i = (e i).symm (y i) :=
  rfl

/-- `IsometryEquiv.directSum e` sends `DirectSum.lof R ι M i u` to `DirectSum.lof R ι N i (e i u)`.
-/
@[simp]
theorem IsometryEquiv.directSum_lof [DecidableEq ι]
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (e : ∀ i, (Q i).IsometryEquiv (Q' i)) (i : ι) (u : M i) :
    IsometryEquiv.directSum e (DirectSum.lof R ι M i u) = DirectSum.lof R ι N i (e i u) :=
  DirectSum.lmap_lof (fun j ↦ (e j).toLinearMap) i u

/-- Assembling the reflexive isometric equivalences on each summand gives `IsometryEquiv.refl`. -/
@[simp]
theorem IsometryEquiv.directSum_refl (Q : ∀ i, QuadraticMap R (M i) P) :
    IsometryEquiv.directSum (fun i ↦ QuadraticMap.IsometryEquiv.refl (Q i)) =
      QuadraticMap.IsometryEquiv.refl (PaperLib.QuadraticMap.directSum Q) :=
  DFunLike.ext _ _ fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- `IsometryEquiv.directSum` is functorial with respect to transitivity of isometric equivalences.
-/
@[simp]
theorem IsometryEquiv.directSum_trans [∀ i, AddCommMonoid (K i)] [∀ i, Module R (K i)]
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    {Q'' : ∀ i, QuadraticMap R (K i) P}
    (e₁ : ∀ i, (Q i).IsometryEquiv (Q' i)) (e₂ : ∀ i, (Q' i).IsometryEquiv (Q'' i)) :
    IsometryEquiv.directSum (fun i ↦ (e₁ i).trans (e₂ i)) =
      (IsometryEquiv.directSum e₁).trans (IsometryEquiv.directSum e₂) :=
  DFunLike.ext _ _ fun _ ↦ DFinsupp.ext fun _ ↦ rfl

/-- If each summand `Q i` is equivalent to `Q' i`, then `PaperLib.QuadraticMap.directSum Q` is
equivalent to `PaperLib.QuadraticMap.directSum Q'`. -/
theorem Equivalent.directSum
    {Q : ∀ i, QuadraticMap R (M i) P} {Q' : ∀ i, QuadraticMap R (N i) P}
    (h : ∀ i, (Q i).Equivalent (Q' i)) :
    (PaperLib.QuadraticMap.directSum Q).Equivalent (PaperLib.QuadraticMap.directSum Q') :=
  ⟨IsometryEquiv.directSum fun i ↦ Classical.choice (h i)⟩

/-- Reindexing an orthogonal direct sum of quadratic maps along an equivalence `σ : κ ≃ ι` defines
an isometric equivalence from `PaperLib.QuadraticMap.directSum (fun k ↦ Q (σ k))` to
`PaperLib.QuadraticMap.directSum Q`. -/
@[expose]
noncomputable def IsometryEquiv.directSumReindex
    (Q : ∀ i, QuadraticMap R (M i) P) (σ : κ ≃ ι) :
    (PaperLib.QuadraticMap.directSum fun k ↦ Q (σ k)).IsometryEquiv
      (PaperLib.QuadraticMap.directSum Q) where
  toLinearEquiv := (DirectSum.lequivCongrLeft R σ.symm).symm
  map_app' x := by
    classical
    change PaperLib.QuadraticMap.directSum Q ((DirectSum.lequivCongrLeft R σ.symm).symm x) =
      PaperLib.QuadraticMap.directSum (fun k ↦ Q (σ k)) x
    set y : ⨁ i, M i := (DirectSum.lequivCongrLeft R σ.symm).symm x
    have hyx : DirectSum.lequivCongrLeft R σ.symm y = x :=
      (DirectSum.lequivCongrLeft R σ.symm).apply_symm_apply x
    rw [← hyx, directSum_eq_sum_support Q y, directSum_eq_sum_support (fun k ↦ Q (σ k))]
    symm
    refine Finset.sum_bij (fun k _ ↦ σ k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ σ.injective h)
      (fun i hi ↦ ?_) (fun k _ ↦ rfl)
    · rw [DFinsupp.mem_support_toFun] at hk ⊢
      exact hk
    · obtain ⟨k, rfl⟩ := σ.surjective i
      refine ⟨k, ?_, rfl⟩
      rw [DFinsupp.mem_support_toFun] at hi ⊢
      exact hi

/-- The underlying linear equivalence of `IsometryEquiv.directSumReindex Q σ` is
`(DirectSum.lequivCongrLeft R σ.symm).symm`. -/
@[simp]
theorem IsometryEquiv.toLinearEquiv_directSumReindex
    (Q : ∀ i, QuadraticMap R (M i) P) (σ : κ ≃ ι) :
    (IsometryEquiv.directSumReindex Q σ).toLinearEquiv =
      (DirectSum.lequivCongrLeft R σ.symm).symm :=
  rfl

/-- The `σ k`-th coordinate of `IsometryEquiv.directSumReindex Q σ x` is `x k`. -/
@[simp, grind =]
theorem IsometryEquiv.directSumReindex_apply
    (Q : ∀ i, QuadraticMap R (M i) P) (σ : κ ≃ ι) (x : ⨁ k, M (σ k)) (k : κ) :
    IsometryEquiv.directSumReindex Q σ x (σ k) = x k := by
  change (DirectSum.lequivCongrLeft R σ.symm)
    ((DirectSum.lequivCongrLeft R σ.symm).symm x) k = x k
  rw [LinearEquiv.apply_symm_apply]

/-- The `k`-th coordinate of `(IsometryEquiv.directSumReindex Q σ).symm y` is `y (σ k)`. -/
@[simp, grind =]
theorem IsometryEquiv.directSumReindex_symm_apply
    (Q : ∀ i, QuadraticMap R (M i) P) (σ : κ ≃ ι) (y : ⨁ i, M i) (k : κ) :
    (IsometryEquiv.directSumReindex Q σ).symm y k = y (σ k) :=
  DirectSum.lequivCongrLeft_apply R σ.symm y k

/-- Reindexing `PaperLib.QuadraticMap.directSum Q` along `Equiv.refl ι` is
`IsometryEquiv.refl`. -/
@[simp]
theorem IsometryEquiv.directSumReindex_refl (Q : ∀ i, QuadraticMap R (M i) P) :
    IsometryEquiv.directSumReindex Q (Equiv.refl ι) =
      QuadraticMap.IsometryEquiv.refl (PaperLib.QuadraticMap.directSum Q) :=
  DFunLike.ext _ _ fun x ↦ DFinsupp.ext fun i ↦
    IsometryEquiv.directSumReindex_apply Q (Equiv.refl ι) x i

/-- Reindexing an orthogonal direct sum along `σ : κ ≃ ι` yields an equivalent quadratic map. -/
theorem Equivalent.directSum_reindex
    (Q : ∀ i, QuadraticMap R (M i) P) (σ : κ ≃ ι) :
    (PaperLib.QuadraticMap.directSum fun k ↦ Q (σ k)).Equivalent
      (PaperLib.QuadraticMap.directSum Q) :=
  ⟨IsometryEquiv.directSumReindex Q σ⟩

/-- Over a finite index type `ι`, the canonical linear isomorphism
`DirectSum.linearEquivFunOnFintype` between `⨁ i, M i` and `∀ i, M i` is an isometric equivalence
from `PaperLib.QuadraticMap.directSum Q` onto the product quadratic map `QuadraticMap.pi Q`. -/
@[expose]
noncomputable def IsometryEquiv.directSumPi [Fintype ι]
    (Q : ∀ i, QuadraticMap R (M i) P) :
    (PaperLib.QuadraticMap.directSum Q).IsometryEquiv (pi Q) where
  toLinearEquiv := DFinsupp.linearEquivFunOnFintype
  map_app' x := by
    classical
    rw [pi_apply, PaperLib.QuadraticMap.directSum_apply,
      DFinsupp.sum_eq_sum_fintype x (fun i ↦ map_zero (Q i))]
    rfl

/-- The underlying linear equivalence of `IsometryEquiv.directSumPi Q` is
`DirectSum.linearEquivFunOnFintype R ι M`. -/
@[simp]
theorem IsometryEquiv.toLinearEquiv_directSumPi [Fintype ι]
    (Q : ∀ i, QuadraticMap R (M i) P) :
    (IsometryEquiv.directSumPi Q).toLinearEquiv = DirectSum.linearEquivFunOnFintype R ι M :=
  rfl

/-- The `i`-th coordinate of `IsometryEquiv.directSumPi Q x` is `x i`. -/
@[simp, grind =]
theorem IsometryEquiv.directSumPi_apply [Fintype ι]
    (Q : ∀ i, QuadraticMap R (M i) P) (x : ⨁ i, M i) (i : ι) :
    IsometryEquiv.directSumPi Q x i = x i :=
  rfl

/-- The `i`-th coordinate of `(IsometryEquiv.directSumPi Q).symm x` is `x i`. -/
@[simp, grind =]
theorem IsometryEquiv.directSumPi_symm_apply [Fintype ι]
    (Q : ∀ i, QuadraticMap R (M i) P) (x : ∀ i, M i) (i : ι) :
    (IsometryEquiv.directSumPi Q).symm x i = x i :=
  rfl

/-- Over a finite index type `ι`, `PaperLib.QuadraticMap.directSum Q` is equivalent to
`QuadraticMap.pi Q`. -/
theorem Equivalent.directSum_pi [Fintype ι] (Q : ∀ i, QuadraticMap R (M i) P) :
    (PaperLib.QuadraticMap.directSum Q).Equivalent (pi Q) :=
  ⟨IsometryEquiv.directSumPi Q⟩

end Functorial

section Ring

variable [CommRing R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [AddCommGroup P] [Module R P]

/-- `PaperLib.QuadraticMap.directSum` commutes with negation of families of quadratic maps. -/
@[simp]
theorem directSum_neg (Q : ∀ i, QuadraticMap R (M i) P) :
    directSum (-Q) = -directSum Q := by
  classical
  ext x
  simp [directSum_apply, DFinsupp.sum, Finset.sum_neg_distrib]

/-- `PaperLib.QuadraticMap.directSum` commutes with subtraction of families of quadratic maps. -/
@[simp]
theorem directSum_sub (Q Q' : ∀ i, QuadraticMap R (M i) P) :
    directSum (Q - Q') = directSum Q - directSum Q' := by
  rw [sub_eq_add_neg, directSum_add, directSum_neg, ← sub_eq_add_neg]

/-- The polar bilinear map of `PaperLib.QuadraticMap.directSum Q` evaluates on `x, y : ⨁ i, M i`
as the finitely supported sum of `polar (Q i) (x i) (y i)` over `x.support ∪ y.support`. -/
theorem polar_directSum [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) (x y : ⨁ i, M i) :
    polar (directSum Q) x y =
      ∑ i ∈ x.support ∪ y.support, polar (Q i) (x i) (y i) := by
  have hx : x.support ⊆ x.support ∪ y.support := Finset.subset_union_left
  have hy : y.support ⊆ x.support ∪ y.support := Finset.subset_union_right
  have hxy : (x + y).support ⊆ x.support ∪ y.support := DFinsupp.support_add
  rw [polar, directSum_eq_sum_of_support_subset Q hxy,
    directSum_eq_sum_of_support_subset Q hx,
    directSum_eq_sum_of_support_subset Q hy,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rfl

/-- The polar bilinear map of `PaperLib.QuadraticMap.directSum Q` expressed as a `DFinsupp.sum`
over the first argument `x`. -/
theorem polar_directSum_eq_dfinsuppSum_left [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) (x y : ⨁ i, M i) :
    polar (directSum Q) x y = DFinsupp.sum x fun i xᵢ ↦ polar (Q i) xᵢ (y i) := by
  rw [polar_directSum, DFinsupp.sum_of_support_subset Finset.subset_union_left
    (fun i _ ↦ polar_zero_left (Q i) (y i))]

/-- The polar bilinear map of `PaperLib.QuadraticMap.directSum Q` expressed as a `DFinsupp.sum`
over the second argument `y`. -/
theorem polar_directSum_eq_dfinsuppSum_right [DecidableEq ι] [∀ i (m : M i), Decidable (m ≠ 0)]
    (Q : ∀ i, QuadraticMap R (M i) P) (x y : ⨁ i, M i) :
    polar (directSum Q) x y = DFinsupp.sum y fun i yᵢ ↦ polar (Q i) (x i) yᵢ := by
  rw [polar_directSum, DFinsupp.sum_of_support_subset Finset.subset_union_right
    (fun i _ ↦ polar_zero_right (Q i) (x i))]

/-- Without decidable non-zeroness on the summand modules, the polar form of
`PaperLib.QuadraticMap.directSum Q` evaluates via `DFinsupp.sumAddHom`. -/
theorem polar_directSum_eq_sumAddHom [DecidableEq ι]
    (Q : ∀ i, QuadraticMap R (M i) P) (x y : ⨁ i, M i) :
    polar (directSum Q) x y =
      DFinsupp.sumAddHom (fun i ↦ ((Q i).polarBilin.flip (y i)).toAddMonoidHom) x := by
  classical
  rw [DFinsupp.sumAddHom_apply, polar_directSum_eq_dfinsuppSum_left]
  rfl

/-- Evaluating the polar form of `PaperLib.QuadraticMap.directSum Q` with a canonical summand
inclusion on the left extracts the `i`-th coordinate of the right argument. -/
@[simp]
theorem polar_directSum_lof_left [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    (i : ι) (u : M i) (y : ⨁ j, M j) :
    polar (directSum Q) (DirectSum.lof R ι M i u) y = polar (Q i) u (y i) := by
  classical
  rw [polar_directSum_eq_dfinsuppSum_left, ← DirectSum.single_eq_lof,
    DFinsupp.sum_single_index (polar_zero_left (Q i) (y i))]

/-- Evaluating the polar form of `PaperLib.QuadraticMap.directSum Q` with a canonical summand
inclusion on the right extracts the `i`-th coordinate of the left argument. -/
@[simp]
theorem polar_directSum_lof_right [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    (x : ⨁ j, M j) (i : ι) (v : M i) :
    polar (directSum Q) x (DirectSum.lof R ι M i v) = polar (Q i) (x i) v := by
  rw [polar_comm, polar_directSum_lof_left, polar_comm]

/-- Evaluating the polar form of `PaperLib.QuadraticMap.directSum Q` on two canonical summand
inclusions gives `polar (Q i)` when the indices coincide and `0` when they are distinct. -/
theorem polar_directSum_lof_lof [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    (i j : ι) (u : M i) (v : M j) :
    polar (directSum Q) (DirectSum.lof R ι M i u) (DirectSum.lof R ι M j v) =
      if h : j = i then polar (Q i) u (h ▸ v) else 0 := by
  rw [polar_directSum_lof_left, DirectSum.lof_eq_of, DirectSum.of_apply]
  split_ifs with h
  · subst h
    rfl
  · exact polar_zero_right (Q i) u

/-- The polar form of `PaperLib.QuadraticMap.directSum Q` vanishes on canonical inclusions from
distinct summands `i ≠ j`. -/
theorem polar_directSum_lof_lof_of_ne [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    {i j : ι} (hij : i ≠ j) (u : M i) (v : M j) :
    polar (directSum Q) (DirectSum.lof R ι M i u) (DirectSum.lof R ι M j v) = 0 := by
  rw [polar_directSum_lof_right, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j u hij.symm,
    polar_zero_left]

/-- The bundled polar bilinear map of `PaperLib.QuadraticMap.directSum Q` factors through
`DirectSum.toModule` and the coordinate projections `DirectSum.component`. -/
theorem polarBilin_directSum [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P) :
    (directSum Q).polarBilin =
      DirectSum.toModule R ι ((⨁ j, M j) →ₗ[R] P) fun i ↦
        (Q i).polarBilin.compl₂ (DirectSum.component R ι M i) := by
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun u ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, polarBilin_apply_apply, polar_directSum_lof_left,
    DirectSum.toModule_lof, LinearMap.compl₂_apply]
  rfl

/-- Evaluating `(directSum Q).polarBilin x` vanishes if and only if every coordinate
`(Q i).polarBilin (x i)` vanishes. -/
theorem polarBilin_directSum_apply_eq_zero_iff (Q : ∀ i, QuadraticMap R (M i) P) (x : ⨁ i, M i) :
    (directSum Q).polarBilin x = 0 ↔ ∀ i, (Q i).polarBilin (x i) = 0 := by
  classical
  simp only [LinearMap.ext_iff, polarBilin_apply_apply, LinearMap.zero_apply]
  refine ⟨fun h i u ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [polar_directSum_lof_right] using h (DirectSum.lof R ι M i u)
  · rw [polar_directSum_eq_dfinsuppSum_left]
    exact Finset.sum_eq_zero fun i _ ↦ h i (y i)

/-- Without any characteristic assumption, an element `x : ⨁ i, M i` lies in the kernel of the
polar bilinear map of `PaperLib.QuadraticMap.directSum Q` if and only if each coordinate `x i` lies
in the kernel of `(Q i).polarBilin`. -/
theorem mem_ker_polarBilin_directSum_iff (Q : ∀ i, QuadraticMap R (M i) P) (x : ⨁ i, M i) :
    x ∈ LinearMap.ker (directSum Q).polarBilin ↔ ∀ i, x i ∈ LinearMap.ker (Q i).polarBilin := by
  simp only [LinearMap.mem_ker, polarBilin_directSum_apply_eq_zero_iff]

/-- The polar bilinear map of `PaperLib.QuadraticMap.directSum Q` has trivial kernel if and only
if every `(Q i).polarBilin` has trivial kernel. -/
theorem ker_polarBilin_directSum_eq_bot_iff (Q : ∀ i, QuadraticMap R (M i) P) :
    LinearMap.ker (directSum Q).polarBilin = ⊥ ↔ ∀ i, LinearMap.ker (Q i).polarBilin = ⊥ := by
  classical
  simp_rw [Submodule.eq_bot_iff, mem_ker_polarBilin_directSum_iff]
  refine ⟨fun h i u hu ↦ ?_, fun h x hx ↦ DFinsupp.ext fun i ↦ h i (x i) (hx i)⟩
  have hlof : DirectSum.lof R ι M i u = 0 := h (DirectSum.lof R ι M i u) fun j ↦ by
    rw [DirectSum.lof_eq_of, DirectSum.of_apply]
    split_ifs with hji
    · subst hji
      exact hu
    · exact (LinearMap.ker (Q j).polarBilin).zero_mem
  exact (injective_iff_map_eq_zero (DirectSum.lof R ι M i)).mp (DirectSum.of_injective i) u hlof

/-- If every coordinate `x i` of `x : ⨁ i, M i` belongs to `(Q i).radical`, then `x` belongs to
`(PaperLib.QuadraticMap.directSum Q).radical`. -/
theorem mem_radical_directSum_of_forall (Q : ∀ i, QuadraticMap R (M i) P) {x : ⨁ i, M i}
    (hx : ∀ i, x i ∈ (Q i).radical) : x ∈ (directSum Q).radical := by
  classical
  refine ⟨?_, (mem_ker_polarBilin_directSum_iff Q x).mpr fun i ↦ (hx i).2⟩
  rw [directSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ (hx i).1

/-- A canonical summand element `DirectSum.lof R ι M i u` belongs to the radical of
`PaperLib.QuadraticMap.directSum Q` if and only if `u` belongs to `(Q i).radical`. -/
@[simp]
theorem lof_mem_radical_directSum_iff [DecidableEq ι] (Q : ∀ i, QuadraticMap R (M i) P)
    (i : ι) (u : M i) :
    DirectSum.lof R ι M i u ∈ (directSum Q).radical ↔ u ∈ (Q i).radical := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun hu ↦ ?_⟩
  · simpa only [directSum_lof] using h.1
  · have hker := (mem_ker_polarBilin_directSum_iff Q (DirectSum.lof R ι M i u)).mp h.2 i
    rw [DirectSum.lof_apply] at hker
    exact LinearMap.mem_ker.mp hker
  · refine mem_radical_directSum_of_forall Q fun j ↦ ?_
    rw [DirectSum.lof_eq_of, DirectSum.of_apply]
    split_ifs with h
    · subst h
      exact hu
    · exact (Q j).radical.zero_mem

/-- When scalar multiplication by `2 : R` is injective on the target module `P` (`IsSMulRegular`),
an element `x : ⨁ i, M i` lies in `(PaperLib.QuadraticMap.directSum Q).radical` if and only if
every coordinate `x i` lies in `(Q i).radical`. -/
theorem mem_radical_directSum_iff_of_isSMulRegular (Q : ∀ i, QuadraticMap R (M i) P)
    (h2 : IsSMulRegular P (2 : R)) (x : ⨁ i, M i) :
    x ∈ (directSum Q).radical ↔ ∀ i, x i ∈ (Q i).radical := by
  refine ⟨fun hx i ↦ ?_, mem_radical_directSum_of_forall Q⟩
  have hker : x i ∈ LinearMap.ker (Q i).polarBilin :=
    (mem_ker_polarBilin_directSum_iff Q x).mp hx.2 i
  refine ⟨?_, LinearMap.mem_ker.mp hker⟩
  have hself : (2 : R) • Q i (x i) = (2 : R) • 0 := by
    rw [smul_zero, ofNat_smul_eq_nsmul, ← polar_self, ← polarBilin_apply_apply,
      LinearMap.mem_ker.mp hker, LinearMap.zero_apply]
  exact h2 hself

/-- When scalar multiplication by `2 : R` is injective on `P`, the radical of
`PaperLib.QuadraticMap.directSum Q` is trivial if and only if every `(Q i).radical` is trivial. -/
theorem radical_directSum_eq_bot_iff_of_isSMulRegular (Q : ∀ i, QuadraticMap R (M i) P)
    (h2 : IsSMulRegular P (2 : R)) :
    (directSum Q).radical = ⊥ ↔ ∀ i, (Q i).radical = ⊥ := by
  classical
  simp_rw [Submodule.eq_bot_iff]
  refine ⟨fun h i u hu ↦ ?_, fun h x hx ↦ DFinsupp.ext fun i ↦
    h i (x i) ((mem_radical_directSum_iff_of_isSMulRegular Q h2 x).mp hx i)⟩
  have hlof := h (DirectSum.lof R ι M i u) ((lof_mem_radical_directSum_iff Q i u).mpr hu)
  exact (injective_iff_map_eq_zero (DirectSum.lof R ι M i)).mp (DirectSum.of_injective i) u hlof

/-- When `2 : R` is invertible, an element `x : ⨁ i, M i` lies in
`(PaperLib.QuadraticMap.directSum Q).radical` if and only if every coordinate `x i` lies in
`(Q i).radical`. -/
theorem mem_radical_directSum_iff [Invertible (2 : R)] (Q : ∀ i, QuadraticMap R (M i) P)
    (x : ⨁ i, M i) :
    x ∈ (directSum Q).radical ↔ ∀ i, x i ∈ (Q i).radical :=
  mem_radical_directSum_iff_of_isSMulRegular Q
    ((isUnit_of_invertible (2 : R)).isSMulRegular P) x

/-- When `2 : R` is invertible, the radical of `PaperLib.QuadraticMap.directSum Q` is trivial if
and only if every `(Q i).radical` is trivial. -/
theorem radical_directSum_eq_bot_iff [Invertible (2 : R)] (Q : ∀ i, QuadraticMap R (M i) P) :
    (directSum Q).radical = ⊥ ↔ ∀ i, (Q i).radical = ⊥ :=
  radical_directSum_eq_bot_iff_of_isSMulRegular Q
    ((isUnit_of_invertible (2 : R)).isSMulRegular P)

/-- When `2 : R` is invertible, the orthogonal direct sum `PaperLib.QuadraticMap.directSum Q` is
nondegenerate if and only if every summand `Q i` is nondegenerate. -/
theorem nondegenerate_directSum_iff [Invertible (2 : R)] (Q : ∀ i, QuadraticMap R (M i) P) :
    (directSum Q).Nondegenerate ↔ ∀ i, (Q i).Nondegenerate := by
  simp_rw [nondegenerate_iff_radical_eq_bot, radical_directSum_eq_bot_iff]

end Ring

section CharTwoCounterexample

/-- Over `ZMod 2`, the squaring quadratic form `QuadraticMap.sq` has trivial radical `⊥`. -/
theorem radical_sq_zmod_two :
    (sq (R := ZMod 2) (A := ZMod 2)).radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  have hdec : ∀ a : ZMod 2, a * a = 0 → a = 0 := by decide
  exact fun x hx ↦ hdec x hx.1

/-- Over `ZMod 2`, the diagonal vector `(1, 1)` in `⨁ _ : Fin 2, ZMod 2` belongs to the radical of
the orthogonal direct sum of two copies of `QuadraticMap.sq`. -/
theorem lof_zero_add_lof_one_mem_radical_directSum_sq_zmod_two :
    DirectSum.lof (ZMod 2) (Fin 2) (fun _ ↦ ZMod 2) 0 1 +
        DirectSum.lof (ZMod 2) (Fin 2) (fun _ ↦ ZMod 2) 1 1 ∈
      (directSum fun _ : Fin 2 ↦ sq (R := ZMod 2) (A := ZMod 2)).radical := by
  refine ⟨?_, ?_⟩
  · rw [directSum_lof_add_lof_of_ne _ (by decide : (0 : Fin 2) ≠ 1) 1 1]
    decide
  · rw [← LinearMap.mem_ker, mem_ker_polarBilin_directSum_iff]
    intro i
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y ↦ ?_
    change polar (sq (R := ZMod 2) (A := ZMod 2)) _ y = 0
    have hpolar : ∀ a b : ZMod 2, polar (sq (R := ZMod 2) (A := ZMod 2)) a b = 0 := by
      decide
    exact hpolar _ y

/-- **Characteristic-`2` counterexample to naive coordinatewise radical splitting.** Over `ZMod 2`
on `⨁ _ : Fin 2, ZMod 2` with `Q i = QuadraticMap.sq`, every summand `Q i` has trivial radical `⊥`,
yet there exists an element `x ∈ (directSum Q).radical` whose coordinates do not lie in
`(Q i).radical` (so `(directSum Q).radical ≠ ⊥`). -/
theorem exists_mem_radical_directSum_not_forall_mem_radical_zmod_two :
    (∀ i : Fin 2,
      ((fun _ : Fin 2 ↦ sq (R := ZMod 2) (A := ZMod 2)) i).radical = ⊥) ∧
      ∃ x : ⨁ _ : Fin 2, ZMod 2,
        x ∈ (directSum fun _ : Fin 2 ↦ sq (R := ZMod 2) (A := ZMod 2)).radical ∧
          ¬ ∀ i : Fin 2,
            x i ∈ ((fun _ : Fin 2 ↦ sq (R := ZMod 2) (A := ZMod 2)) i).radical := by
  refine ⟨fun _ ↦ radical_sq_zmod_two,
    DirectSum.lof (ZMod 2) (Fin 2) (fun _ ↦ ZMod 2) 0 1 +
      DirectSum.lof (ZMod 2) (Fin 2) (fun _ ↦ ZMod 2) 1 1,
    lof_zero_add_lof_one_mem_radical_directSum_sq_zmod_two, fun h ↦ ?_⟩
  have h0 := h 0
  rw [radical_sq_zmod_two, Submodule.mem_bot, DirectSum.add_apply, DirectSum.lof_apply,
    DirectSum.lof_eq_of, DirectSum.of_eq_of_ne 1 0 1 (by decide)] at h0
  exact one_ne_zero h0

end CharTwoCounterexample

section OrderAndAnisotropy

section Nonneg

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [AddCommMonoid P] [Preorder P] [AddLeftMono P] [Module R P]

/-- The orthogonal direct sum `PaperLib.QuadraticMap.directSum Q` is nonnegative everywhere if and
only if every summand `Q i` is nonnegative everywhere. -/
theorem nonneg_directSum_iff {Q : ∀ i, QuadraticMap R (M i) P} :
    (∀ x, 0 ≤ directSum Q x) ↔ ∀ i u, 0 ≤ Q i u := by
  classical
  refine ⟨fun h i u ↦ by simpa only [directSum_lof] using h (DirectSum.lof R ι M i u),
    fun h x ↦ ?_⟩
  rw [directSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ h i (x i)

end Nonneg

section Anisotropic

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [AddCommMonoid P] [Module R P]

/-- If the orthogonal direct sum `PaperLib.QuadraticMap.directSum Q` is anisotropic, then every
summand `Q i` is anisotropic. -/
theorem anisotropic_of_directSum {Q : ∀ i, QuadraticMap R (M i) P}
    (h : (directSum Q).Anisotropic) : ∀ i, (Q i).Anisotropic := by
  classical
  intro i u hu
  have hlof : DirectSum.lof R ι M i u = 0 := h (DirectSum.lof R ι M i u) (by
    rw [directSum_lof, hu])
  exact DirectSum.of_injective i (hlof.trans (map_zero (DirectSum.of M i)).symm)

end Anisotropic

section PosDef

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [AddCommMonoid P] [PartialOrder P] [AddLeftMono P] [Module R P]

/-- The orthogonal direct sum `PaperLib.QuadraticMap.directSum Q` is positive definite if and only
if every summand `Q i` is positive definite. -/
theorem posDef_directSum_iff {Q : ∀ i, QuadraticMap R (M i) P} :
    (directSum Q).PosDef ↔ ∀ i, (Q i).PosDef := by
  classical
  have : IsOrderedAddMonoid P := IsOrderedAddMonoid.of_addLeftMono
  simp_rw [posDef_iff_nonneg, nonneg_directSum_iff]
  refine ⟨fun ⟨hle, ha⟩ i ↦ ⟨hle i, anisotropic_of_directSum ha i⟩, fun h ↦
    ⟨fun i ↦ (h i).1, fun x hx ↦ DFinsupp.ext fun i ↦ (h i).2 (x i) ?_⟩⟩
  rw [directSum_eq_sum_support,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (h j).1 (x j))] at hx
  by_cases hi : i ∈ x.support
  · exact hx i hi
  · rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

/-- If every summand `Q i` is positive definite, then `PaperLib.QuadraticMap.directSum Q` is
positive definite. -/
theorem PosDef.directSum {Q : ∀ i, QuadraticMap R (M i) P} (h : ∀ i, (Q i).PosDef) :
    (directSum Q).PosDef :=
  posDef_directSum_iff.mpr h

end PosDef

section InfiniteWitness

/-- On the countable direct sum `⨁ _ : ℕ, ℤ`, the standard sum-of-squares quadratic form
`PaperLib.QuadraticMap.directSum (fun _ : ℕ ↦ QuadraticMap.sq)` is positive definite and
anisotropic, while the underlying `ℤ`-module `⨁ _ : ℕ, ℤ` is not finitely generated. -/
theorem posDef_and_anisotropic_directSum_sq_int_nat :
    (directSum fun _ : ℕ ↦ sq (R := ℤ) (A := ℤ)).PosDef ∧
      (directSum fun _ : ℕ ↦ sq (R := ℤ) (A := ℤ)).Anisotropic ∧
      ¬ Module.Finite ℤ (⨁ _ : ℕ, ℤ) := by
  have hsq : (sq (R := ℤ) (A := ℤ)).PosDef := fun x hx ↦ mul_self_pos.mpr hx
  have hpos : (directSum fun _ : ℕ ↦ sq (R := ℤ) (A := ℤ)).PosDef :=
    posDef_directSum_iff.mpr fun _ ↦ hsq
  refine ⟨hpos, hpos.anisotropic, fun hfin ↦ ?_⟩
  have hset :
      {x : ⨁ _ : ℕ, ℤ |
        directSum (fun _ : ℕ ↦ sq (R := ℤ) (A := ℤ)) x ≤ 1}.Finite :=
    hpos.finite_setOf_apply_le 1
  let e : ℕ → ⨁ _ : ℕ, ℤ := fun n ↦ DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) n 1
  have he_inj : Function.Injective e := fun m n hmn ↦ by
    by_contra hne
    have hm : e m m = e n m := DFunLike.congr_fun hmn m
    dsimp only [e] at hm
    rw [DirectSum.lof_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne n m 1 hne] at hm
    exact one_ne_zero hm
  have he_mem : Set.range e ⊆
      {x : ⨁ _ : ℕ, ℤ | directSum (fun _ : ℕ ↦ sq (R := ℤ) (A := ℤ)) x ≤ 1} := by
    rintro x ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, e, directSum_lof, sq_apply]
    omega
  have hfin_univ : (Set.univ : Set ℕ).Finite := by
    simpa only [Set.preimage_range] using (hset.subset he_mem).preimage he_inj.injOn
  exact Set.infinite_univ hfin_univ

end InfiniteWitness

end OrderAndAnisotropy

end PaperLib.QuadraticMap
