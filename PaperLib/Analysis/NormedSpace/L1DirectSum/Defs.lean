module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Algebraic $\ell^1$-Direct Sums of Normed Spaces, Coordinate Operators, and Coproducts

This module defines the non-completed (algebraic) $\ell^1$-direct sum
`NormedSpace.L1DirectSum 𝕜 X` ($(\bigoplus_{i \in \iota} X_i)_1$) of an arbitrary family
`(X : ι → Type*)` of normed `𝕜`-vector spaces: finitely supported dependent families
`x : ⨁ i, X i` endowed with the finite sum norm `‖x‖ = ∑ i, ‖x i‖`.

We establish the normed `𝕜`-vector space instances without `[DecidableEq ι]` leakage, coordinate
isometric inclusions `NormedSpace.L1DirectSum.singleLI` / `NormedSpace.L1DirectSum.single`,
coordinate projections `NormedSpace.L1DirectSum.proj` and finite-block projections
`NormedSpace.L1DirectSum.projFinset`, exact finite-support decompositions, the categorical
coproduct `NormedSpace.L1DirectSum.coprod` into arbitrary (not necessarily complete) normed
spaces, reindexing, currying, finite-index identification with `PiLp 1 X`, and finite-prefix
equivalences.

Continuous dual identification with `lp (fun i ↦ StrongDual 𝕜 (X i)) ∞`, dense isometric
embedding into the completed `ℓ¹`-direct sum `lp X 1`, tensor-product distribution
`E ⊗[𝕜] L1DirectSum 𝕜 X`, and non-completeness of `L1DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜)` are
developed in `PaperLib.Analysis.NormedSpace.L1DirectSum.Theory`.

## Main declarations

- `NormedSpace.L1DirectSum`: the algebraic $\ell^1$-direct sum of a family of normed `𝕜`-vector
  spaces.
- `NormedSpace.L1DirectSum.instNormedAddCommGroup`, `NormedSpace.L1DirectSum.instNormedSpace`,
  `NormedSpace.L1DirectSum.instNontrivial`: normed space and nontriviality instances.
- `NormedSpace.L1DirectSum.norm_eq_sum_of_support_subset`, `NormedSpace.L1DirectSum.norm_eq_tsum`,
  `NormedSpace.L1DirectSum.norm_eq_sum_fintype`, `NormedSpace.L1DirectSum.hasSum_norm`: norm
  formulas.
- `NormedSpace.L1DirectSum.singleLI`, `NormedSpace.L1DirectSum.single`,
  `NormedSpace.L1DirectSum.proj`, `NormedSpace.L1DirectSum.projFinset`,
  `NormedSpace.L1DirectSum.hasSum_single`, `NormedSpace.L1DirectSum.linearMap_ext`,
  `NormedSpace.L1DirectSum.continuousLinearMap_ext`: coordinate operators, finite-support
  expansions, and extensionality.
- `NormedSpace.L1DirectSum.coprodLM`, `NormedSpace.L1DirectSum.coprod`,
  `NormedSpace.L1DirectSum.norm_coprod_eq_ciSup`,
  `NormedSpace.L1DirectSum.coprodContractionEquiv`: universal coproduct property in normed spaces
  and contractions.
- `NormedSpace.L1DirectSum.toDirectSumEquiv`, `NormedSpace.L1DirectSum.congr`,
  `NormedSpace.L1DirectSum.curryEquiv`, `NormedSpace.L1DirectSum.fintypeEquivPiLp`,
  `NormedSpace.L1DirectSum.finPrefixEquiv`: structural equivalences.

## References

* A. Ya. Helemskii, T. Oikhberg, *Free and projective generalized multinormed spaces*,
  arXiv:2109.01786 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators DirectSum ENNReal NNReal

namespace NormedSpace

/-- The **algebraic $\ell^1$-direct sum** `(⨁ i, X i)_1` of a family of normed `𝕜`-vector spaces:
finitely supported dependent families `x : ⨁ i, X i` endowed with coordinatewise operations and
the finite $\ell^1$-sum norm `‖x‖ = ∑ i, ‖x i‖`. -/
structure L1DirectSum (𝕜 : Type*) {ι : Type*} (X : ι → Type*)
    [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] where
  /-- The underlying finitely supported direct-sum element. -/
  toDirectSum : ⨁ i, X i

namespace L1DirectSum

section Core

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

/-- Function coercion viewing `x : L1DirectSum 𝕜 X` as a dependent function `∀ i, X i`. -/
instance : CoeFun (L1DirectSum 𝕜 X) (fun _ ↦ ∀ i, X i) :=
  ⟨fun x i ↦ x.toDirectSum i⟩

/-- Coordinate evaluation of `L1DirectSum.mk f` at index `i`. -/
theorem mk_apply (f : ⨁ i, X i) (i : ι) : (L1DirectSum.mk (𝕜 := 𝕜) f) i = f i :=
  rfl

/-- Extensionality for `L1DirectSum 𝕜 X` at individual coordinates. -/
@[ext]
theorem ext {x y : L1DirectSum 𝕜 X} (h : ∀ i, x i = y i) : x = y := by
  cases x with
  | mk a =>
    cases y with
    | mk b =>
      congr 1
      exact DirectSum.ext h

/-- `L1DirectSum.toDirectSum` is injective. -/
theorem toDirectSum_injective : Function.Injective (toDirectSum : L1DirectSum 𝕜 X → ⨁ i, X i) :=
  fun _ _ h ↦ ext fun i ↦ congrArg (fun z : ⨁ i, X i ↦ z i) h

/-- Every element of `L1DirectSum 𝕜 X` has finite support. -/
theorem finite_support (x : L1DirectSum 𝕜 X) : {i : ι | x i ≠ 0}.Finite := by
  classical
  exact x.toDirectSum.support.finite_toSet.subset fun i hi ↦ DFinsupp.mem_support_iff.2 hi

/-- Zero element of `L1DirectSum 𝕜 X`. -/
instance : Zero (L1DirectSum 𝕜 X) :=
  ⟨⟨0⟩⟩

/-- Coordinatewise addition on `L1DirectSum 𝕜 X`. -/
instance : Add (L1DirectSum 𝕜 X) :=
  ⟨fun x y ↦ ⟨x.toDirectSum + y.toDirectSum⟩⟩

/-- Coordinatewise negation on `L1DirectSum 𝕜 X`. -/
instance : Neg (L1DirectSum 𝕜 X) :=
  ⟨fun x ↦ ⟨-x.toDirectSum⟩⟩

/-- Coordinatewise subtraction on `L1DirectSum 𝕜 X`. -/
instance : Sub (L1DirectSum 𝕜 X) :=
  ⟨fun x y ↦ ⟨x.toDirectSum - y.toDirectSum⟩⟩

/-- Natural-number scalar multiplication on `L1DirectSum 𝕜 X`. -/
instance : SMul ℕ (L1DirectSum 𝕜 X) :=
  ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

/-- Integer scalar multiplication on `L1DirectSum 𝕜 X`. -/
instance : SMul ℤ (L1DirectSum 𝕜 X) :=
  ⟨fun n x ↦ ⟨n • x.toDirectSum⟩⟩

/-- Scalar multiplication by `𝕜` on `L1DirectSum 𝕜 X`. -/
instance : SMul 𝕜 (L1DirectSum 𝕜 X) :=
  ⟨fun c x ↦ ⟨c • x.toDirectSum⟩⟩

/-- Coordinate value of `0 : L1DirectSum 𝕜 X` at index `i`. -/
@[simp, grind =]
theorem zero_apply (i : ι) : (0 : L1DirectSum 𝕜 X) i = 0 :=
  rfl

/-- Coordinate value of `x + y` in `L1DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem add_apply (x y : L1DirectSum 𝕜 X) (i : ι) : (x + y) i = x i + y i :=
  rfl

/-- Coordinate value of `-x` in `L1DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem neg_apply (x : L1DirectSum 𝕜 X) (i : ι) : (-x) i = -x i :=
  rfl

/-- Coordinate value of `x - y` in `L1DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem sub_apply (x y : L1DirectSum 𝕜 X) (i : ι) : (x - y) i = x i - y i :=
  rfl

/-- Coordinate value of `c • x` in `L1DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem smul_apply (c : 𝕜) (x : L1DirectSum 𝕜 X) (i : ι) : (c • x) i = c • x i :=
  rfl

/-- Additive commutative group structure on `L1DirectSum 𝕜 X`. -/
instance instAddCommGroup : AddCommGroup (L1DirectSum 𝕜 X) where
  add_assoc x y z := by ext i; exact add_assoc (x i) (y i) (z i)
  zero_add x := by ext i; exact zero_add (x i)
  add_zero x := by ext i; exact add_zero (x i)
  nsmul := (· • ·)
  nsmul_zero x := by ext i; exact zero_smul ℕ (x i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x i) n
  zsmul := (· • ·)
  zsmul_zero' x := by ext i; exact zero_smul ℤ (x i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x i)
  add_comm x y := by ext i; exact add_comm (x i) (y i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x i) (y i)

/-- Coordinate evaluation commutes with finite sums in `L1DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → L1DirectSum 𝕜 X) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private theorem sum_support_eq_sum_of_support_subset (x : L1DirectSum 𝕜 X) {s : Finset ι}
    (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    (let _ : DecidableEq ι := Classical.decEq ι
    let _ : ∀ i (v : X i), Decidable (v ≠ 0) := fun _ v ↦ Classical.propDecidable (v ≠ 0)
    ∑ i ∈ x.toDirectSum.support, ‖x i‖) = ∑ i ∈ s, ‖x i‖ := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : ∀ i (v : X i), Decidable (v ≠ 0) := fun _ v ↦ Classical.propDecidable (v ≠ 0)
  refine Finset.sum_subset (fun i hi ↦ hs i (DFinsupp.mem_support_iff.1 hi)) fun i _ hni ↦ ?_
  rw [norm_eq_zero]
  exact DFinsupp.notMem_support_iff.1 hni

/-- Normed additive commutative group structure on `L1DirectSum 𝕜 X` with finite $\ell^1$-sum norm.
-/
instance instNormedAddCommGroup : NormedAddCommGroup (L1DirectSum 𝕜 X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦
        let _ : DecidableEq ι := Classical.decEq ι
        let _ : ∀ i (v : X i), Decidable (v ≠ 0) := fun _ v ↦ Classical.propDecidable (v ≠ 0)
        ∑ i ∈ x.toDirectSum.support, ‖x i‖
      map_zero' := by
        rw [sum_support_eq_sum_of_support_subset 0 (s := ∅) (fun _ h ↦ (h rfl).elim)]
        simp
      add_le' := fun x y ↦ by
        classical
        let s : Finset ι := x.finite_support.toFinset ∪ y.finite_support.toFinset
        have hx : ∀ i, x i ≠ 0 → i ∈ s := fun i hi ↦
          Finset.mem_union_left _ (x.finite_support.mem_toFinset.2 hi)
        have hy : ∀ i, y i ≠ 0 → i ∈ s := fun i hi ↦
          Finset.mem_union_right _ (y.finite_support.mem_toFinset.2 hi)
        have hxy : ∀ i, (x + y) i ≠ 0 → i ∈ s := fun i hi ↦ by
          by_contra hnot
          have hxi : x i = 0 := not_not.1 fun h ↦ hnot (hx i h)
          have hyi : y i = 0 := not_not.1 fun h ↦ hnot (hy i h)
          exact hi (by simp [hxi, hyi])
        rw [sum_support_eq_sum_of_support_subset (x + y) hxy,
          sum_support_eq_sum_of_support_subset x hx, sum_support_eq_sum_of_support_subset y hy,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ norm_add_le (x i) (y i)
      neg' := fun x ↦ by
        classical
        let s : Finset ι := x.finite_support.toFinset
        have hx : ∀ i, x i ≠ 0 → i ∈ s := fun i hi ↦ x.finite_support.mem_toFinset.2 hi
        have hnx : ∀ i, (-x) i ≠ 0 → i ∈ s := fun i hi ↦
          hx i (fun h ↦ hi (by simp [h]))
        rw [sum_support_eq_sum_of_support_subset (-x) hnx,
          sum_support_eq_sum_of_support_subset x hx]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        classical
        ext i
        let s : Finset ι := insert i x.finite_support.toFinset
        have hx : ∀ j, x j ≠ 0 → j ∈ s := fun j hj ↦
          Finset.mem_insert_of_mem (x.finite_support.mem_toFinset.2 hj)
        have hsum : ∑ j ∈ s, ‖x j‖ = 0 :=
          (sum_support_eq_sum_of_support_subset x hx).symm.trans h
        have hle : ‖x i‖ ≤ ∑ j ∈ s, ‖x j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_insert_self i _)
        exact norm_eq_zero.1 (le_antisymm (hle.trans hsum.le) (norm_nonneg _)) }

/-- The norm of `x : L1DirectSum 𝕜 X` equals `∑ i ∈ s, ‖x i‖` for any finite set `s` containing
the support of `x`. -/
theorem norm_eq_sum_of_support_subset (x : L1DirectSum 𝕜 X) {s : Finset ι}
    (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    ‖x‖ = ∑ i ∈ s, ‖x i‖ :=
  sum_support_eq_sum_of_support_subset x hs

/-- Definitional formula for the norm on `L1DirectSum 𝕜 X` as a sum over `x.toDirectSum.support`.
-/
theorem norm_eq_sum_support [DecidableEq ι] [∀ i (v : X i), Decidable (v ≠ 0)]
    (x : L1DirectSum 𝕜 X) :
    ‖x‖ = ∑ i ∈ x.toDirectSum.support, ‖x i‖ :=
  norm_eq_sum_of_support_subset x fun _ hi ↦ DFinsupp.mem_support_iff.2 hi

/-- On a finite index type `ι`, `‖x‖ = ∑ i, ‖x i‖`. -/
theorem norm_eq_sum_fintype [Fintype ι] (x : L1DirectSum 𝕜 X) :
    ‖x‖ = ∑ i : ι, ‖x i‖ :=
  norm_eq_sum_of_support_subset x fun i _ ↦ Finset.mem_univ i

/-- Every element `x : L1DirectSum 𝕜 X` has summable coordinate norms summing to `‖x‖`. -/
theorem hasSum_norm (x : L1DirectSum 𝕜 X) : HasSum (fun i ↦ ‖x i‖) ‖x‖ := by
  classical
  let s : Finset ι := x.finite_support.toFinset
  rw [norm_eq_sum_of_support_subset x (fun i hi ↦ x.finite_support.mem_toFinset.2 hi)]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  have hxi : x i = 0 := not_not.1 fun h ↦ hi (x.finite_support.mem_toFinset.2 h)
  simp [hxi]

/-- The norm of `x : L1DirectSum 𝕜 X` equals `∑' i, ‖x i‖`. -/
theorem norm_eq_tsum (x : L1DirectSum 𝕜 X) : ‖x‖ = ∑' i, ‖x i‖ :=
  (hasSum_norm x).tsum_eq.symm

/-- Every finite sum of coordinate norms of `x : L1DirectSum 𝕜 X` is bounded by `‖x‖`. -/
theorem sum_norm_apply_le_norm (x : L1DirectSum 𝕜 X) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ ≤ ‖x‖ := by
  classical
  let t : Finset ι := s ∪ x.finite_support.toFinset
  rw [norm_eq_sum_of_support_subset x (fun i hi ↦
    Finset.mem_union_right _ (x.finite_support.mem_toFinset.2 hi))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ norm_nonneg _

/-- Every coordinate norm of `x : L1DirectSum 𝕜 X` is bounded by `‖x‖`. -/
theorem norm_apply_le_norm (x : L1DirectSum 𝕜 X) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  simpa using sum_norm_apply_le_norm x {i}

/-- `𝕜`-module structure on `L1DirectSum 𝕜 X`. -/
instance instModule : Module 𝕜 (L1DirectSum 𝕜 X) where
  smul := (· • ·)
  one_smul x := by ext i; exact one_smul 𝕜 (x i)
  mul_smul c d x := by ext i; exact mul_smul c d (x i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x i) (y i)
  add_smul c d x := by ext i; exact add_smul c d (x i)
  zero_smul x := by ext i; exact zero_smul 𝕜 (x i)

/-- Normed `𝕜`-vector space structure on `L1DirectSum 𝕜 X`. -/
instance instNormedSpace : NormedSpace 𝕜 (L1DirectSum 𝕜 X) where
  norm_smul_le c x := by
    classical
    let s : Finset ι := x.finite_support.toFinset
    have hx : ∀ i, x i ≠ 0 → i ∈ s := fun i hi ↦ x.finite_support.mem_toFinset.2 hi
    have hcx : ∀ i, (c • x) i ≠ 0 → i ∈ s := fun i hi ↦
      hx i fun h ↦ hi (by simp [h])
    rw [norm_eq_sum_of_support_subset (c • x) hcx, norm_eq_sum_of_support_subset x hx,
      Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ norm_smul c (x i))

/-- `L1DirectSum 𝕜 X` is nontrivial whenever at least one fiber `X i` is nontrivial. -/
theorem nontrivial_of_nontrivial_fiber (i : ι) [Nontrivial (X i)] :
    Nontrivial (L1DirectSum 𝕜 X) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : X i)
  refine ⟨⟨⟨DirectSum.of X i v⟩, 0, fun h ↦ hv ?_⟩⟩
  simpa using congrArg (fun z : L1DirectSum 𝕜 X ↦ z i) h

/-- `L1DirectSum 𝕜 X` is nontrivial over a nonempty index type with nontrivial fibers. -/
instance instNontrivial [Nonempty ι] [∀ i, Nontrivial (X i)] : Nontrivial (L1DirectSum 𝕜 X) :=
  nontrivial_of_nontrivial_fiber (Classical.arbitrary ι)

end Core

/-! ### Coordinate inclusions, projections, finite-support expansions, and coproducts -/

section Operators

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

/-- Coordinate inclusion `X i →ₗᵢ[𝕜] L1DirectSum 𝕜 X` placing `v` at index `i` and `0` elsewhere.
-/
def singleLI (i : ι) : X i →ₗᵢ[𝕜] L1DirectSum 𝕜 X := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact
    { toFun := fun v ↦ mk (DirectSum.lof 𝕜 ι X i v)
      map_add' := fun u v ↦ by
        ext j
        change DirectSum.lof 𝕜 ι X i (u + v) j =
          (DirectSum.lof 𝕜 ι X i u + DirectSum.lof 𝕜 ι X i v) j
        rw [(DirectSum.lof 𝕜 ι X i).map_add]
      map_smul' := fun c v ↦ by
        ext j
        change DirectSum.lof 𝕜 ι X i (c • v) j = (c • DirectSum.lof 𝕜 ι X i v) j
        rw [(DirectSum.lof 𝕜 ι X i).map_smul]
      norm_map' := fun v ↦ by
        have hsupp : ∀ j, (mk (𝕜 := 𝕜) (DirectSum.lof 𝕜 ι X i v)) j ≠ 0 → j ∈ ({i} : Finset ι) :=
          fun j hj ↦ by
            by_contra hji
            have hne : j ≠ i := by simpa using hji
            have hz : (mk (𝕜 := 𝕜) (DirectSum.lof 𝕜 ι X i v)) j = 0 := by
              change DirectSum.of X i v j = 0
              exact DirectSum.of_eq_of_ne i j v hne
            exact hj hz
        change ‖mk (𝕜 := 𝕜) (DirectSum.lof 𝕜 ι X i v)‖ = ‖v‖
        rw [norm_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton]
        change ‖DirectSum.of X i v i‖ = ‖v‖
        rw [DirectSum.of_eq_same] }

/-- Coordinate inclusion `X i →L[𝕜] L1DirectSum 𝕜 X` as a continuous linear map. -/
def single (i : ι) : X i →L[𝕜] L1DirectSum 𝕜 X :=
  (singleLI i).toContinuousLinearMap

/-- Definitional equality between `single i v` and `singleLI i v`. -/
theorem single_def (i : ι) (v : X i) :
    single (𝕜 := 𝕜) i v = (singleLI (𝕜 := 𝕜) i v) :=
  rfl

/-- The `i`-th coordinate of `single i v` is `v`. -/
@[simp, grind =]
theorem single_eq_same (i : ι) (v : X i) : (single (𝕜 := 𝕜) i v) i = v := by
  let _ : DecidableEq ι := Classical.decEq ι
  change DirectSum.of X i v i = v
  exact DirectSum.of_eq_same i v

/-- Any coordinate `j ≠ i` of `single i v` is `0`. -/
@[simp, grind =]
theorem single_eq_of_ne {i j : ι} (h : j ≠ i) (v : X i) : (single (𝕜 := 𝕜) i v) j = 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  change DirectSum.of X i v j = 0
  exact DirectSum.of_eq_of_ne i j v h

/-- Coordinatewise formula for `single i v` with decidable equality on `ι`. -/
theorem single_apply [DecidableEq ι] (i j : ι) (v : X i) :
    (single (𝕜 := 𝕜) i v) j = if h : i = j then h ▸ v else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, single_eq_of_ne (Ne.symm h)]

/-- The norm of `single i v` equals `‖v‖`. -/
@[simp, grind =]
theorem norm_single (i : ι) (v : X i) : ‖single (𝕜 := 𝕜) i v‖ = ‖v‖ :=
  (singleLI i).norm_map v

/-- Coordinate evaluation of a finite sum `∑ i ∈ s, single i (f i)` at `j`. -/
theorem sum_single_apply [DecidableEq ι] (s : Finset ι) (f : ∀ i, X i) (j : ι) :
    (∑ i ∈ s, single (𝕜 := 𝕜) i (f i)) j = if j ∈ s then f j else 0 := by
  rw [sum_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · exact single_eq_same j (f j)
    · intro i _ hij; exact single_eq_of_ne (Ne.symm hij) (f i)
    · intro hjn; exact (hjn hj).elim
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro i hi
    exact single_eq_of_ne (fun heq ↦ hj (by subst heq; exact hi)) (f i)

/-- The norm of a finite sum `∑ i ∈ s, single i (f i)` is `∑ i ∈ s, ‖f i‖`. -/
theorem norm_sum_single (s : Finset ι) (f : ∀ i, X i) :
    ‖∑ i ∈ s, single (𝕜 := 𝕜) i (f i)‖ = ∑ i ∈ s, ‖f i‖ := by
  classical
  rw [norm_eq_sum_of_support_subset (∑ i ∈ s, single (𝕜 := 𝕜) i (f i)) (s := s) (fun j hj ↦ ?_)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sum_single_apply, ite_eq_left hj]
  · rw [sum_single_apply] at hj
    by_contra hjn
    exact hj (ite_eq_right hjn)

/-- Expansion of `x : L1DirectSum 𝕜 X` as a finite sum over any `Finset` containing its support.
-/
theorem sum_single_eq_self_of_support_subset (x : L1DirectSum 𝕜 X) {s : Finset ι}
    (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    ∑ i ∈ s, single (𝕜 := 𝕜) i (x i) = x := by
  classical
  ext j
  rw [sum_single_apply]
  split_ifs with hj
  · rfl
  · exact (not_not.1 fun h ↦ hj (hs j h)).symm

/-- Every `x : L1DirectSum 𝕜 X` equals a finite sum of coordinate vectors `single i (x i)`. -/
theorem exists_finset_eq_sum_single (x : L1DirectSum 𝕜 X) :
    ∃ s : Finset ι, x = ∑ i ∈ s, single (𝕜 := 𝕜) i (x i) := by
  classical
  exact ⟨x.finite_support.toFinset,
    (sum_single_eq_self_of_support_subset x fun i hi ↦ x.finite_support.mem_toFinset.2 hi).symm⟩

/-- Every `x : L1DirectSum 𝕜 X` is the unconditional sum of its coordinate vectors
`single i (x i)`. -/
theorem hasSum_single (x : L1DirectSum 𝕜 X) :
    HasSum (fun i ↦ single (𝕜 := 𝕜) i (x i)) x := by
  classical
  refine (tendsto_const_nhds (x := x)).congr' ?_
  filter_upwards [eventually_atTop.2 ⟨x.finite_support.toFinset, fun _ hs ↦ hs⟩] with s hs
  exact (sum_single_eq_self_of_support_subset x fun i hi ↦
    hs (x.finite_support.mem_toFinset.2 hi)).symm

/-- Linear maps out of `L1DirectSum 𝕜 X` are determined by their values on coordinate inclusions.
-/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module 𝕜 M]
    {φ ψ : L1DirectSum 𝕜 X →ₗ[𝕜] M}
    (h : ∀ i (v : X i), φ (single (𝕜 := 𝕜) i v) = ψ (single (𝕜 := 𝕜) i v)) : φ = ψ := by
  ext x
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_single x
  calc φ x = φ (∑ i ∈ s, single (𝕜 := 𝕜) i (x i)) := congrArg φ hs
    _ = ∑ i ∈ s, φ (single (𝕜 := 𝕜) i (x i)) := map_sum _ _ _
    _ = ∑ i ∈ s, ψ (single (𝕜 := 𝕜) i (x i)) := Finset.sum_congr rfl fun i _ ↦ h i _
    _ = ψ (∑ i ∈ s, single (𝕜 := 𝕜) i (x i)) := (map_sum _ _ _).symm
    _ = ψ x := congrArg ψ hs.symm

/-- Continuous linear maps out of `L1DirectSum 𝕜 X` are determined by their values on coordinate
inclusions. -/
theorem continuousLinearMap_ext {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    {φ ψ : L1DirectSum 𝕜 X →L[𝕜] M}
    (h : ∀ i (v : X i), φ (single (𝕜 := 𝕜) i v) = ψ (single (𝕜 := 𝕜) i v)) : φ = ψ :=
  ContinuousLinearMap.ext fun x ↦ congrArg (fun f : L1DirectSum 𝕜 X →ₗ[𝕜] M ↦ f x) (linearMap_ext h)

variable (𝕜 X) in
/-- Coordinate projection `L1DirectSum 𝕜 X →L[𝕜] X i`. -/
def proj (i : ι) : L1DirectSum 𝕜 X →L[𝕜] X i :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x i‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact norm_apply_le_norm x i

/-- Definitional formula for the coordinate projection `proj 𝕜 X i`. -/
theorem proj_def (i : ι) (x : L1DirectSum 𝕜 X) : proj 𝕜 X i x = x i :=
  rfl

/-- Coordinate evaluation of `proj 𝕜 X i x`. -/
@[simp, grind =]
theorem proj_apply (i : ι) (x : L1DirectSum 𝕜 X) : proj 𝕜 X i x = x i :=
  rfl

/-- Every coordinate projection `proj 𝕜 X i` is norm-contractive (`‖proj 𝕜 X i‖ ≤ 1`). -/
theorem norm_proj_le (i : ι) : ‖proj 𝕜 X i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Composing `proj 𝕜 X i` with `single i` gives the identity on `X i`. -/
@[simp, grind =]
theorem proj_comp_single_same (i : ι) :
    (proj 𝕜 X i).comp (single (𝕜 := 𝕜) i) = ContinuousLinearMap.id 𝕜 (X i) := by
  ext v; simp

/-- Evaluating `proj 𝕜 X j` at `single i v` gives `0` when `j ≠ i`. -/
theorem proj_single_of_ne {i j : ι} (h : j ≠ i) (v : X i) :
    proj 𝕜 X j (single (𝕜 := 𝕜) i v) = 0 := by
  simp [h]

variable (𝕜 X) in
/-- Finite-block coordinate projection `P_s : L1DirectSum 𝕜 X →L[𝕜] L1DirectSum 𝕜 X` keeping
coordinates in `s : Finset ι` and zeroing outside `s`. -/
def projFinset (s : Finset ι) : L1DirectSum 𝕜 X →L[𝕜] L1DirectSum 𝕜 X := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i ∈ s, single (𝕜 := 𝕜) i (x i)
      map_add' := fun x y ↦ by
        simp only [add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
    1 fun x ↦ by
      change ‖∑ i ∈ s, single (𝕜 := 𝕜) i (x i)‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_sum_single]
      exact sum_norm_apply_le_norm x s

/-- For `i ∈ s`, the `i`-th coordinate of `projFinset 𝕜 X s x` is `x i`. -/
@[simp, grind =]
theorem projFinset_apply_mem {s : Finset ι} {i : ι} (hi : i ∈ s) (x : L1DirectSum 𝕜 X) :
    projFinset 𝕜 X s x i = x i := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (∑ j ∈ s, single (𝕜 := 𝕜) j (x j)) i = x i
  rw [sum_single_apply, ite_eq_left hi]

/-- For `i ∉ s`, the `i`-th coordinate of `projFinset 𝕜 X s x` is `0`. -/
@[simp, grind =]
theorem projFinset_apply_notMem {s : Finset ι} {i : ι} (hi : i ∉ s) (x : L1DirectSum 𝕜 X) :
    projFinset 𝕜 X s x i = 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (∑ j ∈ s, single (𝕜 := 𝕜) j (x j)) i = 0
  rw [sum_single_apply, ite_eq_right hi]

/-- Coordinatewise formula for `projFinset 𝕜 X s x` with decidable membership in `s`. -/
theorem projFinset_apply [DecidableEq ι] (s : Finset ι) (x : L1DirectSum 𝕜 X) (i : ι) :
    projFinset 𝕜 X s x i = if i ∈ s then x i else 0 := by
  by_cases hi : i ∈ s <;> simp [hi]

/-- Every finite-block projection `projFinset 𝕜 X s` is norm-contractive (`‖projFinset 𝕜 X s‖ ≤ 1`).
-/
theorem norm_projFinset_le (s : Finset ι) : ‖projFinset 𝕜 X s‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖∑ i ∈ s, single (𝕜 := 𝕜) i (x i)‖ ≤ ‖x‖
  rw [norm_sum_single]
  exact sum_norm_apply_le_norm x s

/-- Expansion of `projFinset 𝕜 X s x` as the finite sum `∑ i ∈ s, single i (x i)`. -/
theorem projFinset_eq_sum_single (s : Finset ι) (x : L1DirectSum 𝕜 X) :
    projFinset 𝕜 X s x = ∑ i ∈ s, single (𝕜 := 𝕜) i (x i) := by
  classical
  ext i
  rw [projFinset_apply, sum_single_apply]

/-- The finite-block projections `projFinset 𝕜 X s x` eventually equal `x` and converge to `x` along
`atTop : Filter (Finset ι)`. -/
theorem tendsto_projFinset (x : L1DirectSum 𝕜 X) :
    Tendsto (fun s : Finset ι ↦ projFinset 𝕜 X s x) atTop (𝓝 x) := by
  simpa only [HasSum, SummationFilter.unconditional_filter, projFinset_eq_sum_single] using
    hasSum_single x

section Coprod

variable {M : Type*} [AddCommMonoid M] [Module 𝕜 M]

/-- Universal linear map out of `L1DirectSum 𝕜 X` induced by a family `φ : ∀ i, X i →ₗ[𝕜] M`.
Works without completeness on `M` because elements of `L1DirectSum 𝕜 X` have finite support. -/
def coprodLM (φ : ∀ i, X i →ₗ[𝕜] M) : L1DirectSum 𝕜 X →ₗ[𝕜] M := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact (DirectSum.toModule 𝕜 ι M φ).comp
    ({ toFun := toDirectSum
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : L1DirectSum 𝕜 X →ₗ[𝕜] ⨁ i, X i)

/-- Evaluating `coprodLM φ` at a coordinate vector `single i v` gives `φ i v`. -/
@[simp, grind =]
theorem coprodLM_single (φ : ∀ i, X i →ₗ[𝕜] M) (i : ι) (v : X i) :
    coprodLM φ (single (𝕜 := 𝕜) i v) = φ i v := by
  let _ : DecidableEq ι := Classical.decEq ι
  change DirectSum.toModule 𝕜 ι M φ (DirectSum.lof 𝕜 ι X i v) = φ i v
  exact DirectSum.toModule_lof 𝕜 i v

/-- Composing `coprodLM φ` with `single i` recovers `φ i`. -/
theorem coprodLM_comp_single (φ : ∀ i, X i →ₗ[𝕜] M) (i : ι) :
    (coprodLM φ).comp (single (𝕜 := 𝕜) i).toLinearMap = φ i := by
  ext v; exact coprodLM_single φ i v

/-- On any finite subset `s` containing the support of `x`, `coprodLM φ x` equals
`∑ i ∈ s, φ i (x i)`. -/
theorem coprodLM_eq_sum_of_support_subset (φ : ∀ i, X i →ₗ[𝕜] M) (x : L1DirectSum 𝕜 X)
    {s : Finset ι} (hs : ∀ i, x i ≠ 0 → i ∈ s) :
    coprodLM φ x = ∑ i ∈ s, φ i (x i) := by
  have hx := (sum_single_eq_self_of_support_subset x hs).symm
  calc coprodLM φ x = coprodLM φ (∑ i ∈ s, single (𝕜 := 𝕜) i (x i)) := congrArg (coprodLM φ) hx
    _ = ∑ i ∈ s, coprodLM φ (single (𝕜 := 𝕜) i (x i)) := map_sum _ _ _
    _ = ∑ i ∈ s, φ i (x i) := Finset.sum_congr rfl fun i _ ↦ coprodLM_single φ i (x i)

end Coprod

section NormedCoprod

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]

/-- If `∀ i, ‖φ i‖ ≤ C`, then `coprodLM` satisfies
`‖coprodLM (fun i ↦ (φ i).toLinearMap) x‖ ≤ C * ‖x‖`. -/
theorem norm_coprodLM_le (φ : ∀ i, X i →L[𝕜] M) {C : ℝ} (hC : ∀ i, ‖φ i‖ ≤ C)
    (x : L1DirectSum 𝕜 X) :
    ‖coprodLM (fun i ↦ (φ i).toLinearMap) x‖ ≤ C * ‖x‖ := by
  classical
  let s : Finset ι := x.finite_support.toFinset
  have hs : ∀ i, x i ≠ 0 → i ∈ s := fun i hi ↦ x.finite_support.mem_toFinset.2 hi
  rw [coprodLM_eq_sum_of_support_subset _ x hs, norm_eq_sum_of_support_subset x hs, Finset.mul_sum]
  refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ((φ i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg (x i)))

/-- Universal continuous linear map `L1DirectSum 𝕜 X →L[𝕜] M` induced by a norm-bounded family of
continuous linear maps `φ : ∀ i, X i →L[𝕜] M`. Requires no completeness assumption on `M`. -/
def coprod (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    L1DirectSum 𝕜 X →L[𝕜] M :=
  let C : ℝ := max 0 (⨆ i, ‖φ i‖)
  (coprodLM (fun i ↦ (φ i).toLinearMap)).mkContinuous C fun x ↦
    norm_coprodLM_le φ (fun i ↦ by
      rcases isEmpty_or_nonempty ι with hι | _
      · exact False.elim (IsEmpty.false i)
      · exact (le_ciSup hφ i).trans (le_max_right _ _)) x

/-- Definitional formula evaluating `coprod φ hφ` at `x` via `coprodLM`. -/
theorem coprod_def (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (x : L1DirectSum 𝕜 X) :
    coprod φ hφ x = coprodLM (fun i ↦ (φ i).toLinearMap) x :=
  rfl

/-- Evaluating `coprod φ hφ` on a coordinate vector `single i v` returns `φ i v`. -/
@[simp, grind =]
theorem coprod_single (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (i : ι) (v : X i) :
    coprod φ hφ (single (𝕜 := 𝕜) i v) = φ i v :=
  coprodLM_single (fun j ↦ (φ j).toLinearMap) i v

/-- Composing `coprod φ hφ` with `single i` recovers `φ i`. -/
@[simp, grind =]
theorem coprod_comp_single (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    (i : ι) :
    (coprod φ hφ).comp (single (𝕜 := 𝕜) i) = φ i :=
  ContinuousLinearMap.ext fun v ↦ coprod_single φ hφ i v

/-- Uniqueness of the coproduct map: any `Φ : L1DirectSum 𝕜 X →L[𝕜] M` satisfies
`Φ = coprod (fun i ↦ Φ.comp (single i)) ...`. -/
theorem coprod_unique (Φ : L1DirectSum 𝕜 X →L[𝕜] M) :
    Φ = coprod (fun i ↦ Φ.comp (single (𝕜 := 𝕜) i)) ⟨‖Φ‖, by
      rintro _ ⟨i, rfl⟩
      calc ‖Φ.comp (single (𝕜 := 𝕜) i)‖ ≤ ‖Φ‖ * ‖single (𝕜 := 𝕜) i‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
            (norm_nonneg Φ)
        _ = ‖Φ‖ := mul_one _⟩ :=
  continuousLinearMap_ext fun i v ↦
    (coprod_single (fun j ↦ Φ.comp (single (𝕜 := 𝕜) j)) _ i v).symm

/-- Left composition distributes into a coproduct: `ψ ∘L coprod φ hφ = coprod (fun i ↦ ψ ∘L φ i)`.
-/
theorem comp_coprod {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
    (ψ : M →L[𝕜] N) (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    ψ.comp (coprod φ hφ) =
      coprod (fun i ↦ ψ.comp (φ i)) (by
        obtain ⟨C, hC⟩ := hφ
        refine ⟨‖ψ‖ * max 0 C, ?_⟩
        rintro _ ⟨i, rfl⟩
        calc ‖ψ.comp (φ i)‖ ≤ ‖ψ‖ * ‖φ i‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖ψ‖ * max 0 C := mul_le_mul_of_nonneg_left
              ((hC ⟨i, rfl⟩).trans (le_max_right _ _)) (norm_nonneg ψ)) :=
  continuousLinearMap_ext fun i v ↦ by simp

/-- Upper bound for `‖coprod φ hφ‖` when every component satisfies `‖φ i‖ ≤ C` (`0 ≤ C`). -/
theorem norm_coprod_le (φ : ∀ i, X i →L[𝕜] M) (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖φ i‖ ≤ C) :
    ‖coprod φ hφ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun x ↦ norm_coprodLM_le φ hC x

/-- On a nonempty index type, `‖coprod φ hφ‖ = ⨆ i, ‖φ i‖`. -/
theorem norm_coprod_eq_ciSup [Nonempty ι] (φ : ∀ i, X i →L[𝕜] M)
    (hφ : BddAbove (Set.range fun i ↦ ‖φ i‖)) :
    ‖coprod φ hφ‖ = ⨆ i, ‖φ i‖ := by
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · refine norm_coprod_le φ hφ (le_ciSup_of_le hφ (Classical.arbitrary ι) (norm_nonneg _))
      fun i ↦ le_ciSup hφ i
  · calc ‖φ i‖ = ‖(coprod φ hφ).comp (single (𝕜 := 𝕜) i)‖ := by simp
      _ ≤ ‖coprod φ hφ‖ * ‖single (𝕜 := 𝕜) i‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖coprod φ hφ‖ * 1 := mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
          (norm_nonneg _)
      _ = ‖coprod φ hφ‖ := mul_one _

/-- If `‖φ i‖ ≤ 1` for all `i`, then `coprod φ hφ` is a contraction (`‖coprod φ hφ‖ ≤ 1`). -/
theorem norm_coprod_le_one (φ : ∀ i, X i →L[𝕜] M) (hφ : ∀ i, ‖φ i‖ ≤ 1) :
    ‖coprod φ ⟨1, by rintro _ ⟨i, rfl⟩; exact hφ i⟩‖ ≤ 1 :=
  norm_coprod_le φ _ zero_le_one hφ

variable (𝕜 X M) in
/-- Categorical coproduct equivalence for contractions out of `L1DirectSum 𝕜 X`: families of
contractions `(φ : ∀ i, X i →L[𝕜] M)` with `‖φ i‖ ≤ 1` correspond bijectively to contractions
`L1DirectSum 𝕜 X →L[𝕜] M`. -/
def coprodContractionEquiv :
    {φ : ∀ i, X i →L[𝕜] M // ∀ i, ‖φ i‖ ≤ 1} ≃
      {Φ : L1DirectSum 𝕜 X →L[𝕜] M // ‖Φ‖ ≤ 1} where
  toFun φ := ⟨coprod φ.val ⟨1, by rintro _ ⟨i, rfl⟩; exact φ.property i⟩,
    norm_coprod_le_one φ.val φ.property⟩
  invFun Φ := ⟨fun i ↦ Φ.val.comp (single (𝕜 := 𝕜) i), fun i ↦ by
    calc ‖Φ.val.comp (single (𝕜 := 𝕜) i)‖ ≤ ‖Φ.val‖ * ‖single (𝕜 := 𝕜) i‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul Φ.property
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
          (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1⟩
  left_inv φ := Subtype.ext <| funext fun i ↦
    coprod_comp_single φ.val ⟨1, by rintro _ ⟨j, rfl⟩; exact φ.property j⟩ i
  right_inv Φ := Subtype.ext <| (coprod_unique Φ.val).symm

/-- Forward map of `coprodContractionEquiv` evaluated on a vector. -/
@[simp, grind =]
theorem coprodContractionEquiv_apply (φ : {φ : ∀ i, X i →L[𝕜] M // ∀ i, ‖φ i‖ ≤ 1})
    (i : ι) (v : X i) :
    (coprodContractionEquiv 𝕜 X M φ).val (single (𝕜 := 𝕜) i v) = φ.val i v :=
  coprod_single φ.val ⟨1, by rintro _ ⟨j, rfl⟩; exact φ.property j⟩ i v

/-- Inverse map of `coprodContractionEquiv` at index `i`. -/
@[simp, grind =]
theorem coprodContractionEquiv_symm_apply (Φ : {Φ : L1DirectSum 𝕜 X →L[𝕜] M // ‖Φ‖ ≤ 1})
    (i : ι) :
    ((coprodContractionEquiv 𝕜 X M).symm Φ).val i = Φ.val.comp (single (𝕜 := 𝕜) i) :=
  rfl

end NormedCoprod

end Operators

/-! ### Structural equivalences, reindexing, currying, and finite `PiLp 1` identification -/

section Equivs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

variable (𝕜) in
/-- Canonical underlying `𝕜`-linear equivalence `L1DirectSum 𝕜 X ≃ₗ[𝕜] ⨁ i, X i`. -/
def toDirectSumEquiv {ι : Type*} (X : ι → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    L1DirectSum 𝕜 X ≃ₗ[𝕜] ⨁ i, X i where
  toFun := toDirectSum
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `toDirectSumEquiv` recovers `toDirectSum`. -/
@[simp, grind =]
theorem toDirectSumEquiv_apply {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (x : L1DirectSum 𝕜 X) :
    toDirectSumEquiv 𝕜 X x = x.toDirectSum :=
  rfl

/-- Inverse of `toDirectSumEquiv` recovers `L1DirectSum.mk`. -/
@[simp, grind =]
theorem toDirectSumEquiv_symm_apply {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (y : ⨁ i, X i) :
    (toDirectSumEquiv 𝕜 X).symm y = mk y :=
  rfl

private theorem norm_eqRec {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
    {a b : ι} (h : a = b) (v : X a) : ‖(h ▸ v : X b)‖ = ‖v‖ := by
  subst h; rfl

private theorem eqRec_add {ι : Type*} {X : ι → Type*} [∀ i, Add (X i)]
    {a b : ι} (h : a = b) (u v : X a) : (h ▸ (u + v) : X b) = (h ▸ u) + (h ▸ v) := by
  subst h; rfl

omit [NontriviallyNormedField 𝕜] in
private theorem eqRec_smul {ι : Type*} {X : ι → Type*} [∀ i, SMul 𝕜 (X i)]
    {a b : ι} (h : a = b) (c : 𝕜) (v : X a) : (h ▸ (c • v) : X b) = c • (h ▸ v) := by
  subst h; rfl

private theorem eqRec_apply {ι : Type*} {X : ι → Type*} {a b : ι} (h : a = b) (f : ∀ i, X i) :
    (h ▸ f a : X b) = f b := by
  subst h; rfl

private theorem eqRec_congrArg {α β : Type*} {X : β → Type*} (f : α → β) {a b : α} (h : a = b)
    (x : ∀ t, X (f t)) : (congrArg f h ▸ x a : X (f b)) = x b := by
  subst h; rfl

/-- Reindexing linear isometric equivalence `L1DirectSum 𝕜 (fun k ↦ X (e k)) ≃ₗᵢ[𝕜] L1DirectSum 𝕜 X`
induced by a bijection `e : κ ≃ ι`. -/
def congr {ι κ : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (e : κ ≃ ι) :
    L1DirectSum 𝕜 (fun k ↦ X (e k)) ≃ₗᵢ[𝕜] L1DirectSum 𝕜 X where
  toFun x :=
    mk ⟨fun i ↦ e.apply_symm_apply i ▸ x (e.symm i), by
      have hzero : ∀ {a b : ι} (h : a = b) (v : X a), v = 0 → (h ▸ v : X b) = 0 :=
        fun h v hv ↦ by subst h; exact hv
      refine x.toDirectSum.support'.map fun s ↦ ?_
      refine ⟨s.val.map e, fun i ↦ ?_⟩
      rcases s.property (e.symm i) with hi | hz
      · exact Or.inl (Multiset.mem_map.2 ⟨e.symm i, hi, e.apply_symm_apply i⟩)
      · exact Or.inr (hzero (e.apply_symm_apply i) _ hz)⟩
  invFun y :=
    mk ⟨fun k ↦ y (e k), by
      refine y.toDirectSum.support'.map fun s ↦ ?_
      refine ⟨s.val.map e.symm, fun k ↦ ?_⟩
      rcases s.property (e k) with hk | hz
      · exact Or.inl (Multiset.mem_map.2 ⟨e k, hk, e.symm_apply_apply k⟩)
      · exact Or.inr hz⟩
  left_inv x := by
    ext k
    exact eqRec_congrArg e (e.symm_apply_apply k) x
  right_inv y := by
    ext i
    exact eqRec_apply (e.apply_symm_apply i) y
  map_add' x y := by
    ext i
    exact eqRec_add (e.apply_symm_apply i) (x (e.symm i)) (y (e.symm i))
  map_smul' c x := by
    ext i
    exact eqRec_smul (e.apply_symm_apply i) c (x (e.symm i))
  norm_map' x := by
    classical
    have hzero : ∀ {a b : ι} (h : a = b) (v : X a), v = 0 → (h ▸ v : X b) = 0 :=
      fun h v hv ↦ by subst h; exact hv
    let z : L1DirectSum 𝕜 X :=
      mk ⟨fun i ↦ e.apply_symm_apply i ▸ x (e.symm i), by
        refine x.toDirectSum.support'.map fun s ↦ ?_
        refine ⟨s.val.map e, fun i ↦ ?_⟩
        rcases s.property (e.symm i) with hi | hz
        · exact Or.inl (Multiset.mem_map.2 ⟨e.symm i, hi, e.apply_symm_apply i⟩)
        · exact Or.inr (hzero (e.apply_symm_apply i) _ hz)⟩
    let s : Finset κ := x.finite_support.toFinset
    have hx : ∀ k, x k ≠ 0 → k ∈ s := fun k hk ↦ x.finite_support.mem_toFinset.2 hk
    have hz : ∀ i, z i ≠ 0 → i ∈ s.map e.toEmbedding := fun i hi ↦ by
      refine Finset.mem_map.2 ⟨e.symm i, hx (e.symm i) ?_, e.apply_symm_apply i⟩
      intro h0
      apply hi
      exact hzero (e.apply_symm_apply i) _ h0
    change ‖z‖ = ‖x‖
    rw [norm_eq_sum_of_support_subset z hz, norm_eq_sum_of_support_subset x hx, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖(e.apply_symm_apply (e k) ▸ x (e.symm (e k)) : X (e k))‖ = ‖x k‖
    rw [norm_eqRec]
    have hcon : (congrArg e (e.symm_apply_apply k) ▸ x (e.symm (e k)) : X (e k)) = x k :=
      eqRec_congrArg e (e.symm_apply_apply k) x
    change ‖x (e.symm (e k))‖ = ‖x k‖
    rw [← norm_eqRec (congrArg e (e.symm_apply_apply k)) (x (e.symm (e k))), hcon]

/-- Coordinate evaluation of `(congr e).symm y` at index `k`. -/
@[simp, grind =]
theorem congr_symm_apply {ι κ : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (e : κ ≃ ι)
    (y : L1DirectSum 𝕜 X) (k : κ) :
    (congr (𝕜 := 𝕜) e).symm y k = y (e k) :=
  rfl

/-- Coordinate evaluation of `congr e x` at `e k`. -/
@[simp, grind =]
theorem congr_apply_self {ι κ : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (e : κ ≃ ι)
    (x : L1DirectSum 𝕜 (fun k ↦ X (e k))) (k : κ) :
    congr (𝕜 := 𝕜) e x (e k) = x k :=
  eqRec_congrArg e (e.symm_apply_apply k) x

/-- Finite-index isometric identification `L1DirectSum 𝕜 X ≃ₗᵢ[𝕜] PiLp 1 X` when `[Fintype ι]`.
-/
def fintypeEquivPiLp {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    L1DirectSum 𝕜 X ≃ₗᵢ[𝕜] PiLp 1 X where
  toFun x := WithLp.toLp 1 (fun i ↦ x i)
  invFun v := mk ⟨WithLp.ofLp v, Trunc.mk ⟨Finset.univ.val, fun i ↦ Or.inl (Finset.mem_univ i)⟩⟩
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  norm_map' x := by
    rw [PiLp.norm_eq_of_L1, norm_eq_sum_fintype]
    rfl

/-- Coordinate evaluation of `fintypeEquivPiLp X x` at `i`. -/
@[simp, grind =]
theorem fintypeEquivPiLp_apply {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (x : L1DirectSum 𝕜 X) (i : ι) :
    WithLp.ofLp (fintypeEquivPiLp (𝕜 := 𝕜) X x) i = x i :=
  rfl

/-- Coordinate evaluation of `(fintypeEquivPiLp X).symm v` at `i`. -/
@[simp, grind =]
theorem fintypeEquivPiLp_symm_apply {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (v : PiLp 1 X) (i : ι) :
    (fintypeEquivPiLp (𝕜 := 𝕜) X).symm v i = WithLp.ofLp v i :=
  rfl

/-- Currying equivalence for $\ell^1$-direct sums over a product index `ι₁ × ι₂`:
`(⨁ (i, j), X (i, j))_1 ≃ₗᵢ[𝕜] (⨁ i, (⨁ j, X (i, j))_1)_1`. -/
def curryEquiv {ι₁ ι₂ : Type*} (X : ι₁ × ι₂ → Type*)
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)] :
    L1DirectSum 𝕜 X ≃ₗᵢ[𝕜] L1DirectSum 𝕜 (fun i ↦ L1DirectSum 𝕜 (fun j ↦ X (i, j))) where
  toFun x :=
    mk ⟨fun i ↦ mk ⟨fun j ↦ x (i, j),
      x.toDirectSum.support'.map fun s ↦ ⟨s.val.map Prod.snd, fun j ↦
        (s.property (i, j)).imp_left fun hij ↦ Multiset.mem_map.2 ⟨(i, j), hij, rfl⟩⟩⟩,
      x.toDirectSum.support'.map fun s ↦ ⟨s.val.map Prod.fst, fun i ↦ by
        by_cases hi : i ∈ s.val.map Prod.fst
        · exact Or.inl hi
        · right
          ext j
          rcases s.property (i, j) with hij | hz
          · exact False.elim (hi (Multiset.mem_map.2 ⟨(i, j), hij, rfl⟩))
          · exact hz⟩⟩
  invFun y :=
    mk ⟨fun p ↦ y p.1 p.2, by
      classical
      let s : Finset ι₁ := y.finite_support.toFinset
      let t : Finset (ι₁ × ι₂) := s.biUnion fun i ↦
        (Finset.image (fun j ↦ (i, j)) (y i).finite_support.toFinset)
      refine Trunc.mk ⟨t.val, fun p ↦ ?_⟩
      by_cases hp : p ∈ t
      · exact Or.inl hp
      · right
        by_contra hnz
        have hnz' : y p.1 p.2 ≠ 0 := hnz
        have hy1 : y p.1 ≠ 0 := fun h ↦ hnz' (by rw [h]; rfl)
        have hp1 : p.1 ∈ s := y.finite_support.mem_toFinset.2 hy1
        have hp2 : p.2 ∈ (y p.1).finite_support.toFinset :=
          (y p.1).finite_support.mem_toFinset.2 hnz'
        exact hp (Finset.mem_biUnion.2 ⟨p.1, hp1, Finset.mem_image.2 ⟨p.2, hp2, rfl⟩⟩)⟩
  left_inv x := by ext p; rfl
  right_inv y := by ext i j; rfl
  map_add' x y := by ext i j; rfl
  map_smul' c x := by ext i j; rfl
  norm_map' x := by
    classical
    let y : L1DirectSum 𝕜 (fun i ↦ L1DirectSum 𝕜 (fun j ↦ X (i, j))) :=
      mk ⟨fun i ↦ mk ⟨fun j ↦ x (i, j),
        x.toDirectSum.support'.map fun s ↦ ⟨s.val.map Prod.snd, fun j ↦
          (s.property (i, j)).imp_left fun hij ↦ Multiset.mem_map.2 ⟨(i, j), hij, rfl⟩⟩⟩,
        x.toDirectSum.support'.map fun s ↦ ⟨s.val.map Prod.fst, fun i ↦ by
          by_cases hi : i ∈ s.val.map Prod.fst
          · exact Or.inl hi
          · right
            ext j
            rcases s.property (i, j) with hij | hz
            · exact False.elim (hi (Multiset.mem_map.2 ⟨(i, j), hij, rfl⟩))
            · exact hz⟩⟩
    let s : Finset (ι₁ × ι₂) := x.finite_support.toFinset
    let s₁ : Finset ι₁ := s.image Prod.fst
    let s₂ : Finset ι₂ := s.image Prod.snd
    have hx : ∀ p, x p ≠ 0 → p ∈ s₁ ×ˢ s₂ := fun p hp ↦ by
      have hps : p ∈ s := x.finite_support.mem_toFinset.2 hp
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hps, Finset.mem_image_of_mem _ hps⟩
    have hy : ∀ i, y i ≠ 0 → i ∈ s₁ := fun i hi ↦ by
      by_contra hni
      apply hi
      ext j
      change x (i, j) = 0
      by_contra hnz
      exact hni (Finset.mem_image_of_mem Prod.fst (x.finite_support.mem_toFinset.2 hnz))
    have hyi (i : ι₁) : ∀ j, y i j ≠ 0 → j ∈ s₂ := fun j hj ↦
      Finset.mem_image_of_mem Prod.snd (x.finite_support.mem_toFinset.2 hj)
    change ‖y‖ = ‖x‖
    rw [norm_eq_sum_of_support_subset y hy, norm_eq_sum_of_support_subset x hx]
    simp_rw [norm_eq_sum_of_support_subset (y _) (hyi _)]
    rw [← Finset.sum_product']
    rfl

/-- Coordinate evaluation of `curryEquiv X x i j` equals `x (i, j)`. -/
@[simp, grind =]
theorem curryEquiv_apply {ι₁ ι₂ : Type*} (X : ι₁ × ι₂ → Type*)
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (x : L1DirectSum 𝕜 X) (i : ι₁) (j : ι₂) :
    curryEquiv (𝕜 := 𝕜) X x i j = x (i, j) :=
  rfl

/-- Coordinate evaluation of `(curryEquiv X).symm y p` equals `y p.1 p.2`. -/
@[simp, grind =]
theorem curryEquiv_symm_apply {ι₁ ι₂ : Type*} (X : ι₁ × ι₂ → Type*)
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (y : L1DirectSum 𝕜 (fun i ↦ L1DirectSum 𝕜 (fun j ↦ X (i, j)))) (p : ι₁ × ι₂) :
    (curryEquiv (𝕜 := 𝕜) X).symm y p = y p.1 p.2 :=
  rfl

/-- On `ℕ`, the finite-block projection onto `Finset.range N` maps `L1DirectSum 𝕜 X` onto a block
isometrically equivalent to `PiLp 1 (fun m : Fin N ↦ X m)`. -/
def finPrefixEquiv (X : ℕ → Type*) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (N : ℕ) :
    LinearMap.range (projFinset 𝕜 X (Finset.range N)).toLinearMap ≃ₗᵢ[𝕜]
      PiLp 1 (fun m : Fin N ↦ X m) where
  toFun y := WithLp.toLp 1 (fun m : Fin N ↦ y.val m)
  invFun v :=
    let z : L1DirectSum 𝕜 X := ∑ m : Fin N, single (𝕜 := 𝕜) (m : ℕ) (WithLp.ofLp v m)
    ⟨z, ⟨z, by
      classical
      ext k
      change projFinset 𝕜 X (Finset.range N) z k = z k
      rw [projFinset_apply]
      by_cases hk : k < N
      · simp [Finset.mem_range.2 hk]
      · have hkn : k ∉ Finset.range N := by simpa [Finset.mem_range] using hk
        rw [ite_eq_right hkn]
        symm
        change (∑ m : Fin N, single (𝕜 := 𝕜) (m : ℕ) (WithLp.ofLp v m)) k = 0
        rw [sum_apply, Finset.sum_eq_zero]
        intro m _
        exact single_eq_of_ne (fun heq ↦ hk (by subst heq; exact m.isLt)) _⟩⟩
  left_inv y := by
    obtain ⟨x, hx⟩ := y.property
    ext k
    change (∑ m : Fin N, single (𝕜 := 𝕜) (m : ℕ) (y.val m)) k = y.val k
    rw [sum_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · exact single_eq_same _ _
      · intro m _ hmk
        exact single_eq_of_ne (fun heq ↦ hmk (Fin.ext heq.symm)) _
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hyk : y.val k = 0 := by
        rw [← hx]
        exact projFinset_apply_notMem (by simpa [Finset.mem_range] using hk) x
      rw [hyk, Finset.sum_eq_zero]
      intro m _
      exact single_eq_of_ne (fun heq ↦ hk (by subst heq; exact m.isLt)) _
  right_inv v := by
    ext m
    change (∑ k : Fin N, single (𝕜 := 𝕜) (k : ℕ) (WithLp.ofLp v k)) m = WithLp.ofLp v m
    rw [sum_apply, Finset.sum_eq_single m]
    · exact single_eq_same _ _
    · intro k _ hkm
      exact single_eq_of_ne (fun heq ↦ hkm (Fin.ext heq.symm)) _
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  map_add' _ _ := by ext m; simp
  map_smul' _ _ := by ext m; simp
  norm_map' y := by
    obtain ⟨x, hx⟩ := y.property
    have hsupp : ∀ k : ℕ, y.val k ≠ 0 → k ∈ Finset.range N := fun k hk ↦ by
      by_contra hkn
      apply hk
      rw [← hx]
      exact projFinset_apply_notMem hkn x
    change ‖WithLp.toLp 1 (fun m : Fin N ↦ y.val m)‖ = ‖y.val‖
    rw [PiLp.norm_eq_of_L1, norm_eq_sum_of_support_subset y.val hsupp]
    symm
    exact Finset.sum_range fun k ↦ ‖y.val k‖

/-- Coordinate evaluation of `finPrefixEquiv X N y` at `m : Fin N`. -/
@[simp, grind =]
theorem finPrefixEquiv_apply (X : ℕ → Type*) [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace 𝕜 (X i)] (N : ℕ)
    (y : LinearMap.range (projFinset 𝕜 X (Finset.range N)).toLinearMap) (m : Fin N) :
    WithLp.ofLp (finPrefixEquiv (𝕜 := 𝕜) X N y) m = y.val m :=
  rfl

end Equivs

end L1DirectSum

end NormedSpace

end
