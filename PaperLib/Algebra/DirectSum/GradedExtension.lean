module

public import PaperLib.Algebra.DirectSum.GradedMultilinear
public import PaperLib.Algebra.DirectSum.HomogeneousExtend
public import Mathlib.LinearAlgebra.Multilinear.DirectSum

import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Homogeneous Multilinear Extensions, Graded Twisting, and Extensionality

This module constructs universal homogeneous extensions and scalar degree twists for arbitrary
finite-arity multilinear maps and curried bilinear/trilinear maps out of internally decomposed
modules, together with homogeneous extensionality, vanishing/submonoid criteria, component
convolution formulas, and postcomposition laws:

1. **Multilinear homogeneous extension**: `ColorAlgebra.homogeneousExtendMultilinear`,
   `ColorAlgebra.homogeneousExtendMultilinearEquiv` (over any semiring `R`),
   `ColorAlgebra.homogeneousExtendMultilinearLinearEquiv` (over any commutative semiring `R`,
   bridging `MultilinearMap.fromDirectSumEquiv`), `ColorAlgebra.isEvenLinear_homogeneousExtend_iff`,
   and curried specializations `ColorAlgebra.homogeneousExtend₂`, `ColorAlgebra.homogeneousExtend₃`.
2. **Graded twisting by scalar weights**: `ColorAlgebra.gradedTwistMultilinear` (with `f^1 = f`,
   `(f^c)^d = f^(d*c)`, `Rˣ`-linear equivalence, and degree-`d`/even preservation), plus curried
   `ColorAlgebra.gradedTwist₂` and `ColorAlgebra.gradedTwist₃`.
3. **Homogeneous extensionality, criteria, convolution, and postcomposition**:
   `ColorAlgebra.homogeneous_multilinearMap_ext`, `ColorAlgebra.homogeneous_linearMap_ext`,
   `ColorAlgebra.homogeneous_bilinearMap_ext`, `ColorAlgebra.homogeneous_trilinearMap_ext`,
   `ColorAlgebra.homogeneous_multilinearMap_eq_zero_iff`,
   `ColorAlgebra.homogeneous_multilinearMap_mem_addSubmonoid_iff`,
   `ColorAlgebra.isEvenMultilinear_iff_decompose_apply`,
   `ColorAlgebra.IsEvenBilinear.decompose_apply`, `ColorAlgebra.comp_homogeneousExtendMultilinear`,
   `ColorAlgebra.comp_gradedTwistMultilinear`, and `ColorAlgebra.comp_homogeneousExtend_linear`.
4. **Concrete witnesses on `ℤ × ℤ`**: `ColorAlgebra.exists_homogeneousExtendMultilinear_witness_int`
   and `ColorAlgebra.exists_gradedTwist₂_witness_int`.

## References

* Othmen Ncib, Sergei Silvestrov, *Kupershmidt operators on $3$-BiHom-Poisson color algebras and
  $3$-BiHom-pre-Poisson color algebras structures*, arXiv:2411.01413 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum

namespace ColorAlgebra

/-! ### 1. Multilinear homogeneous extension -/

section HomogeneousExtendMultilinear

variable {R ι : Type*} {I : ι → Type*} {M : ι → Type*} {N : Type*}
  [Semiring R] [∀ k, DecidableEq (I k)]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]
  (ℳ : ∀ k, I k → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]

private lemma sum_piFinset_decompose_eq_of_subset [DecidableEq ι] [Fintype ι]
    [∀ k (j : I k) (y : ℳ k j), Decidable (y ≠ 0)]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N)
    (x : ∀ k, M k) (s : ∀ k, Finset (I k)) (t : Finset (∀ k, I k))
    (ht : ∀ i, i ∈ t ↔ ∀ k, DirectSum.decompose (ℳ k) (x k) (i k) ≠ 0)
    (hs : ∀ k, (DirectSum.decompose (ℳ k) (x k)).support ⊆ s k) :
    ∑ i ∈ Fintype.piFinset s, f i (fun k ↦ DirectSum.decompose (ℳ k) (x k) (i k)) =
      ∑ i ∈ t, f i (fun k ↦ DirectSum.decompose (ℳ k) (x k) (i k)) := by
  symm
  have hsub : t ⊆ Fintype.piFinset s := by
    intro i hi
    rw [Fintype.mem_piFinset]
    intro k
    exact hs k (DFinsupp.mem_support_iff.mpr ((ht i).mp hi k))
  refine Finset.sum_subset hsub fun i _ hi ↦ ?_
  have hnot : ¬ ∀ k, DirectSum.decompose (ℳ k) (x k) (i k) ≠ 0 := by
    intro hall
    exact hi ((ht i).mpr hall)
  push Not at hnot
  obtain ⟨k₀, hk₀⟩ := hnot
  exact (f i).map_coord_zero k₀ hk₀

private lemma decompose_update_add_eq {dec : DecidableEq ι}
    (m : ∀ k, M k) (k : ι) (u₁ u₂ : M k) (i : ∀ j, I j) :
    (fun j ↦ DirectSum.decompose (ℳ j) (@Function.update _ M dec m k (u₁ + u₂) j) (i j)) =
      @Function.update ι (fun j ↦ ℳ j (i j)) dec
        (fun j ↦ DirectSum.decompose (ℳ j) (m j) (i j)) k
        (DirectSum.decompose (ℳ k) u₁ (i k) + DirectSum.decompose (ℳ k) u₂ (i k)) := by
  ext j
  cases dec j k with
  | isFalse hne => simp [Function.update_of_ne hne]
  | isTrue heq => subst heq; simp

private lemma decompose_update_smul_eq {dec : DecidableEq ι}
    (m : ∀ k, M k) (k : ι) (r : R) (u : M k) (i : ∀ j, I j) :
    (fun j ↦ DirectSum.decompose (ℳ j) (@Function.update _ M dec m k (r • u) j) (i j)) =
      @Function.update ι (fun j ↦ ℳ j (i j)) dec
        (fun j ↦ DirectSum.decompose (ℳ j) (m j) (i j)) k
        (r • DirectSum.decompose (ℳ k) u (i k)) := by
  ext j
  cases dec j k with
  | isFalse hne => simp [Function.update_of_ne hne]
  | isTrue heq =>
    subst heq
    simp only [Function.update_self, DirectSum.decompose_smul, DirectSum.smul_apply,
      SetLike.val_smul]

private lemma decompose_update_eq {dec : DecidableEq ι}
    (m : ∀ k, M k) (k : ι) (u : M k) (i : ∀ j, I j) :
    (fun j ↦ DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u j) (i j)) =
      @Function.update ι (fun j ↦ ℳ j (i j)) dec
        (fun j ↦ DirectSum.decompose (ℳ j) (m j) (i j)) k
        (DirectSum.decompose (ℳ k) u (i k)) := by
  ext j
  cases dec j k with
  | isFalse hne => simp [Function.update_of_ne hne]
  | isTrue heq => subst heq; simp

/-- Universal homogeneous extension of a family of multilinear maps
`f i : MultilinearMap R (fun k ↦ ℳ k (i k)) N` on homogeneous pieces to a global multilinear
map `MultilinearMap R M N`. -/
noncomputable def homogeneousExtendMultilinear [Finite ι]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) :
    MultilinearMap (RingHom.id R) M N :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : ∀ k (j : I k) (y : ℳ k j), Decidable (y ≠ 0) :=
    fun _ _ _ ↦ Classical.propDecidable _
  { toFun := fun x ↦
      ∑ i ∈ Fintype.piFinset (fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support),
        f i (fun k ↦ DirectSum.decompose (ℳ k) (x k) (i k))
    map_update_add' := fun {dec} m k u₁ u₂ ↦ by
      dsimp only
      let s : ∀ j, Finset (I j) := fun j ↦
        (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k (u₁ + u₂) j)).support ∪
        ((DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u₁ j)).support ∪
         (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u₂ j)).support)
      have h12 : ∀ j,
          (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k (u₁ + u₂) j)).support ⊆
            s j :=
        fun j ↦ Finset.subset_union_left
      have h1 : ∀ j,
          (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u₁ j)).support ⊆ s j :=
        fun j ↦ Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
      have h2 : ∀ j,
          (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u₂ j)).support ⊆ s j :=
        fun j ↦ Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
      rw [← sum_piFinset_decompose_eq_of_subset ℳ f _ s _
          (fun _ ↦ by simp [Fintype.mem_piFinset]) h12,
        ← sum_piFinset_decompose_eq_of_subset ℳ f _ s _
          (fun _ ↦ by simp [Fintype.mem_piFinset]) h1,
        ← sum_piFinset_decompose_eq_of_subset ℳ f _ s _
          (fun _ ↦ by simp [Fintype.mem_piFinset]) h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [decompose_update_add_eq ℳ m k u₁ u₂ i,
        decompose_update_eq ℳ m k u₁ i, decompose_update_eq ℳ m k u₂ i]
      exact (f i).map_update_add'
        (fun j ↦ DirectSum.decompose (ℳ j) (m j) (i j)) k
        (DirectSum.decompose (ℳ k) u₁ (i k)) (DirectSum.decompose (ℳ k) u₂ (i k))
    map_update_smul' := fun {dec} m k r u ↦ by
      dsimp only
      let s : ∀ j, Finset (I j) := fun j ↦
        (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k (r • u) j)).support ∪
        (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u j)).support
      have hr : ∀ j,
          (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k (r • u) j)).support ⊆ s j :=
        fun j ↦ Finset.subset_union_left
      have hu : ∀ j,
          (DirectSum.decompose (ℳ j) (@Function.update _ M dec m k u j)).support ⊆ s j :=
        fun j ↦ Finset.subset_union_right
      rw [← sum_piFinset_decompose_eq_of_subset ℳ f _ s _
          (fun _ ↦ by simp [Fintype.mem_piFinset]) hr,
        ← sum_piFinset_decompose_eq_of_subset ℳ f _ s _
          (fun _ ↦ by simp [Fintype.mem_piFinset]) hu,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [decompose_update_smul_eq ℳ m k r u i, decompose_update_eq ℳ m k u i]
      exact (f i).map_update_smul'
        (fun j ↦ DirectSum.decompose (ℳ j) (m j) (i j)) k r
        (DirectSum.decompose (ℳ k) u (i k)) }

/-- Explicit finite-support expansion formula for `homogeneousExtendMultilinear`. -/
theorem homogeneousExtendMultilinear_apply [DecidableEq ι] [Fintype ι]
    [∀ k (j : I k) (y : ℳ k j), Decidable (y ≠ 0)]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) (x : ∀ k, M k) :
    homogeneousExtendMultilinear ℳ f x =
      ∑ i ∈ Fintype.piFinset (fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support),
        f i (fun k ↦ DirectSum.decompose (ℳ k) (x k) (i k)) := by
  symm
  refine (sum_piFinset_decompose_eq_of_subset ℳ f x
    (fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support) _ ?_ fun _ _ h ↦ h)
  intro i
  simp [Fintype.mem_piFinset]

/-- Evaluating `homogeneousExtendMultilinear ℳ f` on homogeneous elements `x k ∈ ℳ k (i k)`
recovers `f i (fun k ↦ ⟨x k, hx k⟩)`. -/
theorem homogeneousExtendMultilinear_of_mem [Finite ι]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N)
    {i : ∀ k, I k} {x : ∀ k, M k} (hx : ∀ k, x k ∈ ℳ k (i k)) :
    homogeneousExtendMultilinear ℳ f x = f i fun k ↦ ⟨x k, hx k⟩ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [homogeneousExtendMultilinear_apply]
  have hs : ∀ k, (DirectSum.decompose (ℳ k) (x k)).support ⊆ ({i k} : Finset (I k)) := by
    intro k j hj
    rw [DirectSum.decompose_of_mem (ℳ k) (hx k)] at hj
    by_cases hjk : j = i k
    · exact Finset.mem_singleton.mpr hjk
    · exfalso
      have h0 : (DirectSum.of (fun a ↦ ℳ k a) (i k) ⟨x k, hx k⟩) j = 0 :=
        DirectSum.of_eq_of_ne (i k) j _ hjk
      exact (DFinsupp.mem_support_iff.mp hj) h0
  rw [← sum_piFinset_decompose_eq_of_subset ℳ f x (fun k ↦ {i k}) _
    (fun _ ↦ by simp [Fintype.mem_piFinset]) hs]
  have hpi : Fintype.piFinset (fun k ↦ ({i k} : Finset (I k))) = {i} := by
    ext j
    simp [funext_iff]
  rw [hpi, Finset.sum_singleton]
  refine congrArg (f i) (funext fun k ↦ Subtype.ext ?_)
  simp [DirectSum.decompose_of_mem_same (ℳ k) (hx k)]

/-- Evaluating `homogeneousExtendMultilinear ℳ f` on homogeneous subtypes `x : ∀ k, ℳ k (i k)`
recovers `f i x`. -/
theorem homogeneousExtendMultilinear_coe [Finite ι]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N)
    {i : ∀ k, I k} (x : ∀ k, ℳ k (i k)) :
    homogeneousExtendMultilinear ℳ f (fun k ↦ (x k : M k)) = f i x := by
  have hx : ∀ k, (x k : M k) ∈ ℳ k (i k) := fun k ↦ (x k).property
  simpa using homogeneousExtendMultilinear_of_mem ℳ f hx

/-- Restricting `homogeneousExtendMultilinear ℳ f` along the `i`-th piece inclusions recovers
`f i`. -/
theorem homogeneousExtendMultilinear_compLinearMap [Finite ι]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) (i : ∀ k, I k) :
    (homogeneousExtendMultilinear ℳ f).compLinearMap (fun k ↦ (ℳ k (i k)).subtype) = f i := by
  ext x
  exact homogeneousExtendMultilinear_coe ℳ f x

/-- Expanding any multilinear map `g` over the internal direct-sum decompositions of its inputs.
-/
theorem multilinearMap_eq_sum_decompose [DecidableEq ι] [Fintype ι]
    [∀ k (j : I k) (y : ℳ k j), Decidable (y ≠ 0)]
    (g : MultilinearMap (RingHom.id R) M N) (x : ∀ k, M k) :
    g x =
      ∑ i ∈ Fintype.piFinset (fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support),
        g (fun k ↦ (DirectSum.decompose (ℳ k) (x k) (i k) : M k)) := by
  have hx : x = fun k ↦ ∑ j ∈ (DirectSum.decompose (ℳ k) (x k)).support,
      (DirectSum.decompose (ℳ k) (x k) j : M k) :=
    funext fun k ↦ (DirectSum.sum_support_decompose (ℳ k) (x k)).symm
  conv_lhs => rw [hx, g.map_sum_finset]

/-- Uniqueness of the homogeneous multilinear extension: any multilinear map agreeing with `f i`
on every homogeneous product `∏ k, ℳ k (i k)` equals `homogeneousExtendMultilinear ℳ f`. -/
theorem homogeneousExtendMultilinear_unique [Finite ι]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N)
    (g : MultilinearMap (RingHom.id R) M N)
    (hg : ∀ (i : ∀ k, I k) (x : ∀ k, ℳ k (i k)), g (fun k ↦ (x k : M k)) = f i x) :
    g = homogeneousExtendMultilinear ℳ f := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  ext x
  rw [multilinearMap_eq_sum_decompose ℳ g x, homogeneousExtendMultilinear_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hg i fun k ↦ DirectSum.decompose (ℳ k) (x k) (i k)

/-- Universal bijection between piece-indexed families of multilinear maps and global multilinear
maps out of `∀ k, M k`, valid over any semiring `R`. -/
noncomputable def homogeneousExtendMultilinearEquiv [Finite ι] :
    ((i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) ≃
      MultilinearMap (RingHom.id R) M N where
  toFun := homogeneousExtendMultilinear ℳ
  invFun g i := g.compLinearMap (fun k ↦ (ℳ k (i k)).subtype)
  left_inv f := funext fun i ↦ homogeneousExtendMultilinear_compLinearMap ℳ f i
  right_inv g := (homogeneousExtendMultilinear_unique ℳ _ g fun _ _ ↦ rfl).symm

end HomogeneousExtendMultilinear

section HomogeneousExtendMultilinearComm

variable {R ι : Type*} {I : ι → Type*} {M : ι → Type*} {N : Type*}
  [CommSemiring R] [∀ k, DecidableEq (I k)]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]
  (ℳ : ∀ k, I k → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]

/-- `homogeneousExtendMultilinear` preserves the zero family of piece multilinear maps. -/
@[simp]
theorem homogeneousExtendMultilinear_zero [Finite ι] :
    homogeneousExtendMultilinear ℳ
      (0 : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) = 0 :=
  (homogeneousExtendMultilinear_unique ℳ 0 0 fun _ _ ↦ rfl).symm

/-- `homogeneousExtendMultilinear` is additive in the family of piece multilinear maps. -/
@[simp]
theorem homogeneousExtendMultilinear_add [Finite ι]
    (f g : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) :
    homogeneousExtendMultilinear ℳ (f + g) =
      homogeneousExtendMultilinear ℳ f + homogeneousExtendMultilinear ℳ g :=
  (homogeneousExtendMultilinear_unique ℳ (f + g)
    (homogeneousExtendMultilinear ℳ f + homogeneousExtendMultilinear ℳ g) fun i x ↦ by
      simp [homogeneousExtendMultilinear_coe]).symm

/-- `homogeneousExtendMultilinear` commutes with scalar multiplication by `R`. -/
@[simp]
theorem homogeneousExtendMultilinear_smul [Finite ι] (r : R)
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) :
    homogeneousExtendMultilinear ℳ (r • f) = r • homogeneousExtendMultilinear ℳ f :=
  (homogeneousExtendMultilinear_unique ℳ (r • f)
    (r • homogeneousExtendMultilinear ℳ f) fun i x ↦ by
      simp [homogeneousExtendMultilinear_coe]).symm

/-- `R`-linear universal Hom-equivalence identifying piece-indexed families of multilinear maps
with global multilinear maps out of `∀ k, M k` over a commutative semiring `R`. -/
noncomputable def homogeneousExtendMultilinearLinearEquiv [Finite ι] :
    ((i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) ≃ₗ[R]
      MultilinearMap (RingHom.id R) M N where
  toFun := homogeneousExtendMultilinear ℳ
  invFun g i := g.compLinearMap (fun k ↦ (ℳ k (i k)).subtype)
  map_add' := homogeneousExtendMultilinear_add ℳ
  map_smul' := homogeneousExtendMultilinear_smul ℳ
  left_inv f := funext fun i ↦ homogeneousExtendMultilinear_compLinearMap ℳ f i
  right_inv g := (homogeneousExtendMultilinear_unique ℳ _ g fun _ _ ↦ rfl).symm

/-- Evaluating `homogeneousExtendMultilinearLinearEquiv ℳ f` recovers
`homogeneousExtendMultilinear ℳ f`. -/
@[simp, grind =]
theorem homogeneousExtendMultilinearLinearEquiv_apply [Finite ι]
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) :
    homogeneousExtendMultilinearLinearEquiv ℳ f = homogeneousExtendMultilinear ℳ f :=
  rfl

/-- Bridge identifying `homogeneousExtendMultilinearLinearEquiv` with Mathlib's
`MultilinearMap.fromDirectSumEquiv` transported along `DirectSum.decomposeLinearEquiv`. -/
theorem homogeneousExtendMultilinearLinearEquiv_eq_fromDirectSumEquiv [Finite ι]
    [DecidableEq ι] (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) :
    homogeneousExtendMultilinearLinearEquiv ℳ f =
      LinearEquiv.multilinearMapCongrLeft (fun k ↦ DirectSum.decomposeLinearEquiv (ℳ k))
        (MultilinearMap.fromDirectSumEquiv f) := by
  refine (homogeneousExtendMultilinear_unique ℳ f _ fun i x ↦ ?_).symm
  simp only [LinearEquiv.multilinearMapCongrLeft_apply, MultilinearMap.compLinearMap_apply,
    LinearEquiv.coe_toLinearMap]
  have hdec : (fun k ↦ DirectSum.decomposeLinearEquiv (ℳ k) (x k : M k)) =
      fun k ↦ DirectSum.lof R (I k) (fun j ↦ ℳ k j) (i k) (x k) :=
    funext fun k ↦ DirectSum.decomposeLinearEquiv_apply_coe (ℳ k) (i k) (x k)
  rw [hdec, MultilinearMap.fromDirectSumEquiv_lof]

end HomogeneousExtendMultilinearComm

section HomogeneousExtendEven

variable {R Γ ι : Type*} {M : ι → Type*} {N : Type*}
  [Semiring R] [AddCommMonoid Γ] [DecidableEq Γ]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]
  (ℳ : ∀ k, Γ → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]

/-- A homogeneous multilinear extension `homogeneousExtendMultilinear ℳ f` is homogeneous of
degree `d` if and only if each piece map `f γ` takes values in `𝒩 ((∑ k, γ k) + d)`. -/
theorem isHomogeneous_homogeneousExtendMultilinear_iff [Fintype ι]
    (𝒩 : Γ → Submodule R N) (d : Γ)
    (f : (γ : ι → Γ) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (γ k)) N) :
    MultilinearMap.IsHomogeneous (homogeneousExtendMultilinear ℳ f) ℳ 𝒩 d ↔
      ∀ (γ : ι → Γ) (x : ∀ k, ℳ k (γ k)), f γ x ∈ 𝒩 ((∑ k, γ k) + d) := by
  rw [MultilinearMap.isHomogeneous_def]
  constructor
  · intro h γ x
    have hx : ∀ k, (x k : M k) ∈ ℳ k (γ k) := fun k ↦ (x k).property
    simpa only [homogeneousExtendMultilinear_coe] using h γ (fun k ↦ (x k : M k)) hx
  · intro h γ x hx
    rw [homogeneousExtendMultilinear_of_mem ℳ f hx]
    exact h γ fun k ↦ ⟨x k, hx k⟩

/-- A homogeneous multilinear extension `homogeneousExtendMultilinear ℳ f` is even if and only if
each piece map `f γ` takes values in `𝒩 (∑ k, γ k)`. -/
theorem isEvenMultilinear_homogeneousExtendMultilinear_iff [Fintype ι]
    (𝒩 : Γ → Submodule R N)
    (f : (γ : ι → Γ) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (γ k)) N) :
    IsEvenMultilinear ℳ 𝒩 (homogeneousExtendMultilinear ℳ f) ↔
      ∀ (γ : ι → Γ) (x : ∀ k, ℳ k (γ k)), f γ x ∈ 𝒩 (∑ k, γ k) := by
  rw [isEvenMultilinear_iff_isHomogeneous_zero,
    isHomogeneous_homogeneousExtendMultilinear_iff ℳ 𝒩 0 f]
  simp only [add_zero]

/-- Forward direction: if each piece map `f γ` lands in `𝒩 ((∑ k, γ k) + d)`, then
`homogeneousExtendMultilinear ℳ f` is homogeneous of degree `d`. -/
theorem isHomogeneous_homogeneousExtendMultilinear [Fintype ι]
    (𝒩 : Γ → Submodule R N) (d : Γ)
    (f : (γ : ι → Γ) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (γ k)) N)
    (hf : ∀ (γ : ι → Γ) (x : ∀ k, ℳ k (γ k)), f γ x ∈ 𝒩 ((∑ k, γ k) + d)) :
    MultilinearMap.IsHomogeneous (homogeneousExtendMultilinear ℳ f) ℳ 𝒩 d :=
  (isHomogeneous_homogeneousExtendMultilinear_iff ℳ 𝒩 d f).mpr hf

/-- Forward direction: if each piece map `f γ` lands in `𝒩 (∑ k, γ k)`, then
`homogeneousExtendMultilinear ℳ f` is even. -/
theorem IsEvenMultilinear.homogeneousExtendMultilinear [Fintype ι]
    (𝒩 : Γ → Submodule R N)
    (f : (γ : ι → Γ) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (γ k)) N)
    (hf : ∀ (γ : ι → Γ) (x : ∀ k, ℳ k (γ k)), f γ x ∈ 𝒩 (∑ k, γ k)) :
    IsEvenMultilinear ℳ 𝒩 (homogeneousExtendMultilinear ℳ f) :=
  (isEvenMultilinear_homogeneousExtendMultilinear_iff ℳ 𝒩 f).mpr hf

end HomogeneousExtendEven

section HomogeneousExtendLinearEven

/-- A linear extension `DirectSum.homogeneousExtend 𝒰 f` over a semiring is even if and only if
every piece map `f i : 𝒰 i →ₗ[R] N` lands in `𝒩 i`. -/
theorem isEvenLinear_homogeneousExtend_iff {R I U N : Type*} [Semiring R] [DecidableEq I]
    [AddCommMonoid U] [Module R U] [AddCommMonoid N] [Module R N]
    (𝒰 : I → Submodule R U) [DirectSum.Decomposition 𝒰] (𝒩 : I → Submodule R N)
    (f : ∀ i : I, 𝒰 i →ₗ[R] N) :
    IsEvenLinear 𝒰 𝒩 (DirectSum.homogeneousExtend 𝒰 f) ↔
      ∀ (i : I) (x : 𝒰 i), f i x ∈ 𝒩 i := by
  constructor
  · intro hf i x
    simpa only [DirectSum.homogeneousExtend_coe] using hf x.property
  · intro hf i x hx
    simpa only [DirectSum.homogeneousExtend_of_mem 𝒰 f hx] using hf i ⟨x, hx⟩

/-- Over a commutative semiring, `DirectSum.homogeneousExtendLinearEquiv R 𝒰 f` is even if and
only if every piece map `f i : 𝒰 i →ₗ[R] N` lands in `𝒩 i`. -/
theorem isEvenLinear_homogeneousExtendLinearEquiv_iff {R I U N : Type*} [CommSemiring R]
    [DecidableEq I] [AddCommMonoid U] [Module R U] [AddCommMonoid N] [Module R N]
    (𝒰 : I → Submodule R U) [DirectSum.Decomposition 𝒰] (𝒩 : I → Submodule R N)
    (f : ∀ i : I, 𝒰 i →ₗ[R] N) :
    IsEvenLinear 𝒰 𝒩 (DirectSum.homogeneousExtendLinearEquiv R 𝒰 f) ↔
      ∀ (i : I) (x : 𝒰 i), f i x ∈ 𝒩 i := by
  simp only [DirectSum.homogeneousExtendLinearEquiv_def]
  exact isEvenLinear_homogeneousExtend_iff 𝒰 𝒩 f

end HomogeneousExtendLinearEven

section HomogeneousExtendCurried

variable {R I₁ I₂ I₃ M N P M₁ M₂ M₃ : Type*}
  [CommSemiring R] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- Extend a family of bilinear maps `f a b : ℳ a →ₗ[R] 𝒩 b →ₗ[R] P` defined on homogeneous pieces
to a global bilinear map `M →ₗ[R] N →ₗ[R] P` via `DirectSum.homogeneousExtend`. -/
noncomputable def homogeneousExtend₂ (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : ∀ (a : I₁) (b : I₂), ℳ a →ₗ[R] 𝒩 b →ₗ[R] P) : M →ₗ[R] N →ₗ[R] P :=
  DirectSum.homogeneousExtend ℳ fun a ↦
    (DirectSum.homogeneousExtend 𝒩 fun b ↦ (f a b).flip).flip

/-- Evaluating `homogeneousExtend₂ ℳ 𝒩 f` on homogeneous elements `x ∈ ℳ a` and `y ∈ 𝒩 b`
recovers `f a b ⟨x, hx⟩ ⟨y, hy⟩`. -/
theorem homogeneousExtend₂_of_mem (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : ∀ (a : I₁) (b : I₂), ℳ a →ₗ[R] 𝒩 b →ₗ[R] P)
    {a : I₁} {b : I₂} {x : M} {y : N} (hx : x ∈ ℳ a) (hy : y ∈ 𝒩 b) :
    homogeneousExtend₂ ℳ 𝒩 f x y = f a b ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [homogeneousExtend₂, DirectSum.homogeneousExtend_of_mem ℳ _ hx,
    LinearMap.flip_apply, DirectSum.homogeneousExtend_of_mem 𝒩 _ hy, LinearMap.flip_apply]

/-- Evaluating `homogeneousExtend₂ ℳ 𝒩 f` on homogeneous subtypes `x : ℳ a` and `y : 𝒩 b`
recovers `f a b x y`. -/
@[simp, grind =]
theorem homogeneousExtend₂_coe (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : ∀ (a : I₁) (b : I₂), ℳ a →ₗ[R] 𝒩 b →ₗ[R] P) {a : I₁} {b : I₂} (x : ℳ a) (y : 𝒩 b) :
    homogeneousExtend₂ ℳ 𝒩 f x y = f a b x y :=
  homogeneousExtend₂_of_mem ℳ 𝒩 f x.property y.property

/-- If each homogeneous piece map `f a b` takes values in `𝒬 (a + b)`, then
`homogeneousExtend₂ ℳ 𝒩 f` is an even bilinear map. -/
theorem homogeneousExtend₂_isEvenBilinear {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ]
    (ℳ : Γ → Submodule R M) (𝒩 : Γ → Submodule R N) (𝒬 : Γ → Submodule R P)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (f : ∀ a b : Γ, ℳ a →ₗ[R] 𝒩 b →ₗ[R] P)
    (hf : ∀ a b (x : ℳ a) (y : 𝒩 b), f a b x y ∈ 𝒬 (a + b)) :
    IsEvenBilinear ℳ 𝒩 𝒬 (homogeneousExtend₂ ℳ 𝒩 f) := by
  intro a b x y hx hy
  rw [homogeneousExtend₂_of_mem ℳ 𝒩 f hx hy]
  exact hf a b ⟨x, hx⟩ ⟨y, hy⟩

/-- Extend a family of trilinear maps `f a b c : ℳ₁ a →ₗ[R] ℳ₂ b →ₗ[R] ℳ₃ c →ₗ[R] P` defined on
homogeneous pieces to a global trilinear map `M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P`. -/
noncomputable def homogeneousExtend₃ (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (f : ∀ (a : I₁) (b : I₂) (c : I₃), ℳ₁ a →ₗ[R] ℳ₂ b →ₗ[R] ℳ₃ c →ₗ[R] P) :
    M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P :=
  DirectSum.homogeneousExtend ℳ₁ fun a ↦
    { toFun := fun x ↦ homogeneousExtend₂ ℳ₂ ℳ₃ fun b c ↦ f a b c x
      map_add' := fun x₁ x₂ ↦ by
        ext y z
        induction y using DirectSum.Decomposition.inductionOn ℳ₂ with
        | zero => simp
        | @homogeneous b m₂ =>
          induction z using DirectSum.Decomposition.inductionOn ℳ₃ with
          | zero => simp
          | @homogeneous c m₃ =>
            simp only [homogeneousExtend₂_of_mem ℳ₂ ℳ₃ _ m₂.property m₃.property,
              LinearMap.add_apply, map_add]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [map_add, LinearMap.add_apply] at hz₁ hz₂ ⊢
            rw [hz₁, hz₂]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [map_add, LinearMap.add_apply] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
      map_smul' := fun r x ↦ by
        ext y z
        induction y using DirectSum.Decomposition.inductionOn ℳ₂ with
        | zero => simp
        | @homogeneous b m₂ =>
          induction z using DirectSum.Decomposition.inductionOn ℳ₃ with
          | zero => simp
          | @homogeneous c m₃ =>
            simp only [homogeneousExtend₂_of_mem ℳ₂ ℳ₃ _ m₂.property m₃.property, RingHom.id_apply,
              LinearMap.smul_apply, map_smul]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [RingHom.id_apply, LinearMap.smul_apply, map_add] at hz₁ hz₂ ⊢
            rw [hz₁, hz₂]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [RingHom.id_apply, LinearMap.smul_apply, map_add,
            LinearMap.add_apply] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂] }

/-- Evaluating `homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ f` on homogeneous elements `x ∈ ℳ₁ a`, `y ∈ ℳ₂ b`,
and `z ∈ ℳ₃ c` recovers `f a b c ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩`. -/
theorem homogeneousExtend₃_of_mem (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (f : ∀ (a : I₁) (b : I₂) (c : I₃), ℳ₁ a →ₗ[R] ℳ₂ b →ₗ[R] ℳ₃ c →ₗ[R] P)
    {a : I₁} {b : I₂} {c : I₃} {x : M₁} {y : M₂} {z : M₃}
    (hx : x ∈ ℳ₁ a) (hy : y ∈ ℳ₂ b) (hz : z ∈ ℳ₃ c) :
    homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ f x y z = f a b c ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ := by
  rw [homogeneousExtend₃, DirectSum.homogeneousExtend_of_mem ℳ₁ _ hx]
  exact homogeneousExtend₂_of_mem ℳ₂ ℳ₃ _ hy hz

/-- Evaluating `homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ f` on homogeneous subtypes `x : ℳ₁ a`, `y : ℳ₂ b`,
and `z : ℳ₃ c` recovers `f a b c x y z`. -/
@[simp, grind =]
theorem homogeneousExtend₃_coe (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (f : ∀ (a : I₁) (b : I₂) (c : I₃), ℳ₁ a →ₗ[R] ℳ₂ b →ₗ[R] ℳ₃ c →ₗ[R] P)
    {a : I₁} {b : I₂} {c : I₃} (x : ℳ₁ a) (y : ℳ₂ b) (z : ℳ₃ c) :
    homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ f x y z = f a b c x y z :=
  homogeneousExtend₃_of_mem ℳ₁ ℳ₂ ℳ₃ f x.property y.property z.property

/-- If each homogeneous piece map `f a b c` takes values in `𝒬 (a + b + c)`, then
`homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ f` is an even trilinear map. -/
theorem homogeneousExtend₃_isEvenTrilinear {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ]
    (ℳ₁ : Γ → Submodule R M₁) (ℳ₂ : Γ → Submodule R M₂) (ℳ₃ : Γ → Submodule R M₃)
    (𝒬 : Γ → Submodule R P) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (f : ∀ a b c : Γ, ℳ₁ a →ₗ[R] ℳ₂ b →ₗ[R] ℳ₃ c →ₗ[R] P)
    (hf : ∀ a b c (x : ℳ₁ a) (y : ℳ₂ b) (z : ℳ₃ c), f a b c x y z ∈ 𝒬 (a + b + c)) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ f) := by
  intro a b c x y z hx hy hz
  rw [homogeneousExtend₃_of_mem ℳ₁ ℳ₂ ℳ₃ f hx hy hz]
  exact hf a b c ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

end HomogeneousExtendCurried

/-! ### 2. Graded twisting by scalar weights -/

section GradedTwistMultilinear

variable {R ι : Type*} {I : ι → Type*} {M : ι → Type*} {N : Type*}
  [CommSemiring R] [∀ k, DecidableEq (I k)]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]
  (ℳ : ∀ k, I k → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]

/-- Graded scalar twist `f^c` of a multilinear map `f : MultilinearMap R M N` by a weight
`c : (∀ k, I k) → R`, acting on `x k ∈ ℳ k (i k)` as `c i • f x`. -/
noncomputable def gradedTwistMultilinear [Finite ι]
    (c : (∀ k, I k) → R) (f : MultilinearMap (RingHom.id R) M N) :
    MultilinearMap (RingHom.id R) M N :=
  homogeneousExtendMultilinear ℳ fun i ↦
    c i • f.compLinearMap (fun k ↦ (ℳ k (i k)).subtype)

/-- Evaluating `gradedTwistMultilinear ℳ c f` on homogeneous elements `x k ∈ ℳ k (i k)` yields
`c i • f x`. -/
theorem gradedTwistMultilinear_of_mem [Finite ι]
    (c : (∀ k, I k) → R) (f : MultilinearMap (RingHom.id R) M N)
    {i : ∀ k, I k} {x : ∀ k, M k} (hx : ∀ k, x k ∈ ℳ k (i k)) :
    gradedTwistMultilinear ℳ c f x = c i • f x := by
  rw [gradedTwistMultilinear, homogeneousExtendMultilinear_of_mem ℳ _ hx]
  rfl

/-- Evaluating `gradedTwistMultilinear ℳ c f` on homogeneous subtypes `x : ∀ k, ℳ k (i k)` yields
`c i • f (fun k ↦ (x k : M k))`. -/
theorem gradedTwistMultilinear_coe [Finite ι]
    (c : (∀ k, I k) → R) (f : MultilinearMap (RingHom.id R) M N)
    {i : ∀ k, I k} (x : ∀ k, ℳ k (i k)) :
    gradedTwistMultilinear ℳ c f (fun k ↦ (x k : M k)) = c i • f (fun k ↦ (x k : M k)) :=
  gradedTwistMultilinear_of_mem ℳ c f fun k ↦ (x k).property

/-- Twisting by the constant unit weight `1` is the identity on multilinear maps. -/
@[simp]
theorem gradedTwistMultilinear_one [Finite ι] (f : MultilinearMap (RingHom.id R) M N) :
    gradedTwistMultilinear ℳ (1 : (∀ k, I k) → R) f = f :=
  (homogeneousExtendMultilinear_unique ℳ _ f fun _ _ ↦ by simp).symm

/-- Composition of two graded twists multiplies their scalar weights. -/
theorem gradedTwistMultilinear_mul [Finite ι]
    (d c : (∀ k, I k) → R) (f : MultilinearMap (RingHom.id R) M N) :
    gradedTwistMultilinear ℳ d (gradedTwistMultilinear ℳ c f) =
      gradedTwistMultilinear ℳ (d * c) f :=
  (homogeneousExtendMultilinear_unique ℳ _ _ fun i x ↦ by
    simp only [smul_apply, MultilinearMap.compLinearMap_apply, Submodule.coe_subtype,
      gradedTwistMultilinear_coe, smul_smul]
    rfl).symm

/-- Graded twisting sends `0` to `0`. -/
@[simp]
theorem gradedTwistMultilinear_zero [Finite ι] (c : (∀ k, I k) → R) :
    gradedTwistMultilinear ℳ c (0 : MultilinearMap (RingHom.id R) M N) = 0 :=
  (homogeneousExtendMultilinear_unique ℳ _ 0 fun _ _ ↦ by simp).symm

/-- Graded twisting is additive in the multilinear map. -/
@[simp]
theorem gradedTwistMultilinear_add [Finite ι]
    (c : (∀ k, I k) → R) (f g : MultilinearMap (RingHom.id R) M N) :
    gradedTwistMultilinear ℳ c (f + g) =
      gradedTwistMultilinear ℳ c f + gradedTwistMultilinear ℳ c g :=
  (homogeneousExtendMultilinear_unique ℳ _
    (gradedTwistMultilinear ℳ c f + gradedTwistMultilinear ℳ c g) fun i x ↦ by
      simp [gradedTwistMultilinear_coe]).symm

/-- Graded twisting commutes with `R`-scalar multiplication. -/
@[simp]
theorem gradedTwistMultilinear_smul [Finite ι]
    (c : (∀ k, I k) → R) (r : R) (f : MultilinearMap (RingHom.id R) M N) :
    gradedTwistMultilinear ℳ c (r • f) = r • gradedTwistMultilinear ℳ c f :=
  (homogeneousExtendMultilinear_unique ℳ _
    (r • gradedTwistMultilinear ℳ c f) fun i x ↦ by
      simp only [smul_apply, MultilinearMap.compLinearMap_apply, Submodule.coe_subtype,
        gradedTwistMultilinear_coe]
      exact smul_comm _ _ _).symm

/-- Twisting by a unit-valued weight `w : (∀ k, I k) → Rˣ` defines an `R`-linear automorphism
of `MultilinearMap R M N`. -/
noncomputable def gradedTwistMultilinearLinearEquiv [Finite ι]
    (w : (∀ k, I k) → Rˣ) :
    MultilinearMap (RingHom.id R) M N ≃ₗ[R] MultilinearMap (RingHom.id R) M N where
  toFun := gradedTwistMultilinear ℳ fun i ↦ ((w i : Rˣ) : R)
  invFun := gradedTwistMultilinear ℳ fun i ↦ (((w i)⁻¹ : Rˣ) : R)
  map_add' := gradedTwistMultilinear_add ℳ _
  map_smul' := gradedTwistMultilinear_smul ℳ _
  left_inv f := by
    rw [gradedTwistMultilinear_mul]
    have hmul : (fun i ↦ (((w i)⁻¹ : Rˣ) : R)) * (fun i ↦ ((w i : Rˣ) : R)) = 1 := by
      funext i
      change ((w i)⁻¹ : Rˣ).val * (w i : Rˣ).val = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hmul, gradedTwistMultilinear_one]
  right_inv f := by
    rw [gradedTwistMultilinear_mul]
    have hmul : (fun i ↦ ((w i : Rˣ) : R)) * (fun i ↦ (((w i)⁻¹ : Rˣ) : R)) = 1 := by
      funext i
      change (w i : Rˣ).val * ((w i)⁻¹ : Rˣ).val = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, gradedTwistMultilinear_one]

/-- Evaluating `gradedTwistMultilinearLinearEquiv ℳ w f` applies `gradedTwistMultilinear`. -/
@[simp, grind =]
theorem gradedTwistMultilinearLinearEquiv_apply [Finite ι]
    (w : (∀ k, I k) → Rˣ) (f : MultilinearMap (RingHom.id R) M N) :
    gradedTwistMultilinearLinearEquiv ℳ w f =
      gradedTwistMultilinear ℳ (fun i ↦ ((w i : Rˣ) : R)) f :=
  rfl

/-- Evaluating the inverse of `gradedTwistMultilinearLinearEquiv ℳ w` twists by `w⁻¹`. -/
@[simp, grind =]
theorem gradedTwistMultilinearLinearEquiv_symm_apply [Finite ι]
    (w : (∀ k, I k) → Rˣ) (f : MultilinearMap (RingHom.id R) M N) :
    (gradedTwistMultilinearLinearEquiv ℳ w).symm f =
      gradedTwistMultilinear ℳ (fun i ↦ (((w i)⁻¹ : Rˣ) : R)) f :=
  rfl

end GradedTwistMultilinear

section GradedTwistEven

variable {R Γ ι : Type*} {M : ι → Type*} {N : Type*}
  [CommSemiring R] [AddCommMonoid Γ] [DecidableEq Γ] [Fintype ι]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]
  {ℳ : ∀ k, Γ → Submodule R (M k)} {𝒩 : Γ → Submodule R N}
  [∀ k, DirectSum.Decomposition (ℳ k)]

/-- Graded twisting preserves homogeneity of any degree `d : Γ`. -/
theorem isHomogeneous_gradedTwistMultilinear
    {d : Γ} {f : MultilinearMap (RingHom.id R) M N} (hf : MultilinearMap.IsHomogeneous f ℳ 𝒩 d)
    (c : (ι → Γ) → R) :
    MultilinearMap.IsHomogeneous (gradedTwistMultilinear ℳ c f) ℳ 𝒩 d := by
  refine isHomogeneous_homogeneousExtendMultilinear ℳ 𝒩 d _ fun γ x ↦ ?_
  simpa [smul_apply] using Submodule.smul_mem _ (c γ)
    (hf.map_mem γ (fun k ↦ (x k : M k)) fun k ↦ (x k).property)

/-- Graded twisting preserves evenness of multilinear maps. -/
theorem IsEvenMultilinear.gradedTwistMultilinear
    {f : MultilinearMap (RingHom.id R) M N} (hf : IsEvenMultilinear ℳ 𝒩 f) (c : (ι → Γ) → R) :
    IsEvenMultilinear ℳ 𝒩 (gradedTwistMultilinear ℳ c f) :=
  isHomogeneous_gradedTwistMultilinear hf c

end GradedTwistEven

section GradedTwistCurried

variable {R I₁ I₂ I₃ M N P M₁ M₂ M₃ : Type*}
  [CommSemiring R] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- Graded scalar twist of a bilinear map `B : M →ₗ[R] N →ₗ[R] P` by a degree weight
`w : I₁ → I₂ → R`, acting on `x ∈ ℳ a` and `y ∈ 𝒩 b` as `w a b • B x y`. -/
noncomputable def gradedTwist₂ (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (w : I₁ → I₂ → R) (B : M →ₗ[R] N →ₗ[R] P) : M →ₗ[R] N →ₗ[R] P :=
  homogeneousExtend₂ ℳ 𝒩 fun a b ↦
    w a b • ((B.comp (ℳ a).subtype).compl₂ (𝒩 b).subtype)

/-- Evaluating `gradedTwist₂ ℳ 𝒩 w B` on homogeneous elements `x ∈ ℳ a` and `y ∈ 𝒩 b` yields
`w a b • B x y`. -/
theorem gradedTwist₂_of_mem (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (w : I₁ → I₂ → R) (B : M →ₗ[R] N →ₗ[R] P)
    {a : I₁} {b : I₂} {x : M} {y : N} (hx : x ∈ ℳ a) (hy : y ∈ 𝒩 b) :
    gradedTwist₂ ℳ 𝒩 w B x y = w a b • B x y := by
  rw [gradedTwist₂, homogeneousExtend₂_of_mem ℳ 𝒩 _ hx hy]
  rfl

/-- Evaluating `gradedTwist₂ ℳ 𝒩 w B` on homogeneous subtypes `x : ℳ a` and `y : 𝒩 b` yields
`w a b • B x y`. -/
@[simp, grind =]
theorem gradedTwist₂_coe (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    (w : I₁ → I₂ → R) (B : M →ₗ[R] N →ₗ[R] P) {a : I₁} {b : I₂} (x : ℳ a) (y : 𝒩 b) :
    gradedTwist₂ ℳ 𝒩 w B x y = w a b • B x y :=
  gradedTwist₂_of_mem ℳ 𝒩 w B x.property y.property

/-- Twisting an even bilinear map preserves evenness. -/
theorem IsEvenBilinear.gradedTwist₂ {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ]
    {ℳ : Γ → Submodule R M} {𝒩 : Γ → Submodule R N} {𝒬 : Γ → Submodule R P}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    {B : M →ₗ[R] N →ₗ[R] P} (hB : IsEvenBilinear ℳ 𝒩 𝒬 B) (w : Γ → Γ → R) :
    IsEvenBilinear ℳ 𝒩 𝒬 (gradedTwist₂ ℳ 𝒩 w B) := by
  refine homogeneousExtend₂_isEvenBilinear ℳ 𝒩 𝒬 _ fun a b x y ↦ ?_
  simpa only [LinearMap.smul_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    Submodule.coe_subtype] using Submodule.smul_mem _ (w a b) (hB x.property y.property)

/-- Graded scalar twist of a trilinear map `T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P` by a degree
weight `w : I₁ → I₂ → I₃ → R`, acting on `x ∈ ℳ₁ a`, `y ∈ ℳ₂ b`, `z ∈ ℳ₃ c` as
`w a b c • T x y z`. -/
noncomputable def gradedTwist₃ (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (w : I₁ → I₂ → I₃ → R) (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P) :
    M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P :=
  homogeneousExtend₃ ℳ₁ ℳ₂ ℳ₃ fun a b c ↦
    w a b c •
      LinearMap.mk₂ R (fun (x : ℳ₁ a) (y : ℳ₂ b) ↦ (T x y).comp (ℳ₃ c).subtype)
        (fun x₁ x₂ y ↦ by ext z; simp)
        (fun r x y ↦ by ext z; simp)
        (fun x y₁ y₂ ↦ by ext z; simp)
        (fun r x y ↦ by ext z; simp)

/-- Evaluating `gradedTwist₃ ℳ₁ ℳ₂ ℳ₃ w T` on homogeneous elements `x ∈ ℳ₁ a`, `y ∈ ℳ₂ b`, and
`z ∈ ℳ₃ c` yields `w a b c • T x y z`. -/
theorem gradedTwist₃_of_mem (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (w : I₁ → I₂ → I₃ → R) (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P)
    {a : I₁} {b : I₂} {c : I₃} {x : M₁} {y : M₂} {z : M₃}
    (hx : x ∈ ℳ₁ a) (hy : y ∈ ℳ₂ b) (hz : z ∈ ℳ₃ c) :
    gradedTwist₃ ℳ₁ ℳ₂ ℳ₃ w T x y z = w a b c • T x y z := by
  rw [gradedTwist₃, homogeneousExtend₃_of_mem ℳ₁ ℳ₂ ℳ₃ _ hx hy hz]
  rfl

/-- Evaluating `gradedTwist₃ ℳ₁ ℳ₂ ℳ₃ w T` on homogeneous subtypes `x : ℳ₁ a`, `y : ℳ₂ b`, and
`z : ℳ₃ c` yields `w a b c • T x y z`. -/
@[simp, grind =]
theorem gradedTwist₃_coe (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃]
    (w : I₁ → I₂ → I₃ → R) (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P)
    {a : I₁} {b : I₂} {c : I₃} (x : ℳ₁ a) (y : ℳ₂ b) (z : ℳ₃ c) :
    gradedTwist₃ ℳ₁ ℳ₂ ℳ₃ w T x y z = w a b c • T x y z :=
  gradedTwist₃_of_mem ℳ₁ ℳ₂ ℳ₃ w T x.property y.property z.property

/-- Twisting an even trilinear map preserves evenness. -/
theorem IsEvenTrilinear.gradedTwist₃ {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ]
    {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂}
    {ℳ₃ : Γ → Submodule R M₃} {𝒬 : Γ → Submodule R P}
    [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition ℳ₃]
    {T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P} (hT : IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 T)
    (w : Γ → Γ → Γ → R) :
    IsEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 (gradedTwist₃ ℳ₁ ℳ₂ ℳ₃ w T) := by
  refine homogeneousExtend₃_isEvenTrilinear ℳ₁ ℳ₂ ℳ₃ 𝒬 _ fun a b c x y z ↦ ?_
  simpa only [LinearMap.smul_apply, LinearMap.mk₂_apply, LinearMap.comp_apply,
    Submodule.coe_subtype] using
    Submodule.smul_mem _ (w a b c) (hT x.property y.property z.property)

end GradedTwistCurried

/-! ### 3. Extensionality, vanishing/submonoid criteria, convolution, and postcomposition -/

section MultilinearExtAndCriteria

variable {R ι : Type*} {I : ι → Type*} {M : ι → Type*} {N L : Type*}
  [Semiring R] [∀ k, DecidableEq (I k)]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N] [AddCommMonoid L] [Module R L]
  (ℳ : ∀ k, I k → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]

/-- Multilinear homogeneous extensionality: two `R`-multilinear maps out of internally decomposed
modules agree if and only if they agree on all homogeneous input tuples. -/
theorem homogeneous_multilinearMap_ext [Finite ι] {f g : MultilinearMap (RingHom.id R) M N} :
    f = g ↔
      ∀ (i : ∀ k, I k) (x : ∀ k, M k), (∀ k, x k ∈ ℳ k (i k)) → f x = g x := by
  refine ⟨fun h _ _ _ ↦ by rw [h], fun h ↦ ?_⟩
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  ext x
  rw [multilinearMap_eq_sum_decompose ℳ f x, multilinearMap_eq_sum_decompose ℳ g x]
  exact Finset.sum_congr rfl fun i _ ↦ h i _ fun k ↦
    (DirectSum.decompose (ℳ k) (x k) (i k)).property

/-- Vanishing criterion: a multilinear map vanishes globally iff it vanishes on every homogeneous
tuple. -/
theorem homogeneous_multilinearMap_eq_zero_iff [Finite ι] {f : MultilinearMap (RingHom.id R) M N} :
    f = 0 ↔
      ∀ (i : ∀ k, I k) (x : ∀ k, M k), (∀ k, x k ∈ ℳ k (i k)) → f x = 0 := by
  simpa only [zero_apply] using homogeneous_multilinearMap_ext ℳ (f := f) (g := 0)

/-- Submonoid-image criterion: `f x ∈ U` for all `x` iff `f x ∈ U` on all homogeneous tuples. -/
theorem homogeneous_multilinearMap_mem_addSubmonoid_iff [Finite ι]
    (f : MultilinearMap (RingHom.id R) M N) (U : AddSubmonoid N) :
    (∀ x : ∀ k, M k, f x ∈ U) ↔
      ∀ (i : ∀ k, I k) (x : ∀ k, M k), (∀ k, x k ∈ ℳ k (i k)) → f x ∈ U := by
  refine ⟨fun h _ _ _ ↦ h _, fun h x ↦ ?_⟩
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [multilinearMap_eq_sum_decompose ℳ f x]
  exact AddSubmonoid.sum_mem U fun i _ ↦ h i _ fun k ↦
    (DirectSum.decompose (ℳ k) (x k) (i k)).property

/-- Postcomposing `homogeneousExtendMultilinear ℳ f` with a linear map `h : N →ₗ[R] L` yields the
homogeneous extension of `fun i ↦ h.compMultilinearMap (f i)`. -/
theorem comp_homogeneousExtendMultilinear [Finite ι]
    (h : N →ₗ[R] L)
    (f : (i : ∀ k, I k) → MultilinearMap (RingHom.id R) (fun k ↦ ℳ k (i k)) N) :
    h.compMultilinearMap (homogeneousExtendMultilinear ℳ f) =
      homogeneousExtendMultilinear ℳ fun i ↦ h.compMultilinearMap (f i) :=
  homogeneousExtendMultilinear_unique ℳ _ _ fun i x ↦ by
    simp [homogeneousExtendMultilinear_coe]

end MultilinearExtAndCriteria

section PostcomposeLinearAndTwist

/-- Postcomposing `DirectSum.homogeneousExtend 𝒰 f` with a linear map `h : N →ₗ[R] L` commutes
with componentwise postcomposition. -/
theorem comp_homogeneousExtend_linear {R I₁ U N L : Type*} [Semiring R] [DecidableEq I₁]
    [AddCommMonoid U] [Module R U] [AddCommMonoid N] [Module R N]
    [AddCommMonoid L] [Module R L]
    (𝒰 : I₁ → Submodule R U) [DirectSum.Decomposition 𝒰]
    (h : N →ₗ[R] L) (f : ∀ i : I₁, 𝒰 i →ₗ[R] N) :
    h.comp (DirectSum.homogeneousExtend 𝒰 f) =
      DirectSum.homogeneousExtend 𝒰 (fun i ↦ h.comp (f i)) :=
  DirectSum.comp_homogeneousExtend 𝒰 h f

/-- Postcomposing `DirectSum.homogeneousExtendLinearEquiv R 𝒰 f` over a commutative semiring with
a linear map `h : N →ₗ[R] L` commutes with componentwise postcomposition. -/
theorem comp_homogeneousExtendLinearEquiv {R I₁ U N L : Type*} [CommSemiring R] [DecidableEq I₁]
    [AddCommMonoid U] [Module R U] [AddCommMonoid N] [Module R N]
    [AddCommMonoid L] [Module R L]
    (𝒰 : I₁ → Submodule R U) [DirectSum.Decomposition 𝒰]
    (h : N →ₗ[R] L) (f : ∀ i : I₁, 𝒰 i →ₗ[R] N) :
    h.comp (DirectSum.homogeneousExtendLinearEquiv R 𝒰 f) =
      DirectSum.homogeneousExtendLinearEquiv R 𝒰 (fun i ↦ h.comp (f i)) := by
  simp only [DirectSum.homogeneousExtendLinearEquiv_def]
  exact DirectSum.comp_homogeneousExtend 𝒰 h f

end PostcomposeLinearAndTwist

section PostcomposeTwist

variable {R ι : Type*} {I : ι → Type*} {M : ι → Type*} {N L : Type*}
  [CommSemiring R] [∀ k, DecidableEq (I k)]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N] [AddCommMonoid L] [Module R L]
  (ℳ : ∀ k, I k → Submodule R (M k)) [∀ k, DirectSum.Decomposition (ℳ k)]

/-- Postcomposing a graded twist `f^c` with an `R`-linear map commutes with twisting:
`h.compMultilinearMap (gradedTwistMultilinear ℳ c f) =
  gradedTwistMultilinear ℳ c (h.compMultilinearMap f)`. -/
theorem comp_gradedTwistMultilinear [Finite ι]
    (h : N →ₗ[R] L) (c : (∀ k, I k) → R) (f : MultilinearMap (RingHom.id R) M N) :
    h.compMultilinearMap (gradedTwistMultilinear ℳ c f) =
      gradedTwistMultilinear ℳ c (h.compMultilinearMap f) :=
  homogeneousExtendMultilinear_unique ℳ _ _ fun i x ↦ by
    simp [gradedTwistMultilinear_coe, map_smul]

end PostcomposeTwist

section CurriedExtensionality

variable {R I₁ I₂ I₃ M N P M₁ M₂ M₃ : Type*}
  [CommSemiring R] [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]

/-- Two `R`-linear maps out of an internally decomposed module `M` are equal if and only if they
agree on all homogeneous elements `x ∈ ℳ a`. -/
theorem homogeneous_linearMap_ext (ℳ : I₁ → Submodule R M) [DirectSum.Decomposition ℳ]
    {f g : M →ₗ[R] N} :
    f = g ↔ ∀ (a : I₁) (x : M), x ∈ ℳ a → f x = g x := by
  refine ⟨fun h _ _ _ ↦ by rw [h], fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  induction x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous a m => exact h a m m.property
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- Two `R`-bilinear maps out of internally decomposed modules `M` and `N` are equal if and only if
they agree on all homogeneous pairs `x ∈ ℳ a` and `y ∈ 𝒩 b`. -/
theorem homogeneous_bilinearMap_ext (ℳ : I₁ → Submodule R M) (𝒩 : I₂ → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    {B₁ B₂ : M →ₗ[R] N →ₗ[R] P} :
    B₁ = B₂ ↔
      ∀ (a : I₁) (b : I₂) (x : M) (y : N), x ∈ ℳ a → y ∈ 𝒩 b → B₁ x y = B₂ x y := by
  refine ⟨fun h _ _ _ _ _ _ ↦ by rw [h], fun h ↦ ?_⟩
  rw [LinearMap.ext_iff₂]
  intro x y
  induction x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous a m =>
    induction y using DirectSum.Decomposition.inductionOn 𝒩 with
    | zero => simp
    | @homogeneous b n => exact h a b m n m.property n.property
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- Two `R`-trilinear maps out of internally decomposed modules `M₁`, `M₂`, and `M₃` are equal if
and only if they agree on all homogeneous triples `x ∈ ℳ₁ a`, `y ∈ ℳ₂ b`, and `z ∈ ℳ₃ c`. -/
theorem homogeneous_trilinearMap_ext (ℳ₁ : I₁ → Submodule R M₁) (ℳ₂ : I₂ → Submodule R M₂)
    (ℳ₃ : I₃ → Submodule R M₃) [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂]
    [DirectSum.Decomposition ℳ₃] {T₁ T₂ : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P} :
    T₁ = T₂ ↔
      ∀ (a : I₁) (b : I₂) (c : I₃) (x : M₁) (y : M₂) (z : M₃),
        x ∈ ℳ₁ a → y ∈ ℳ₂ b → z ∈ ℳ₃ c → T₁ x y z = T₂ x y z := by
  refine ⟨fun h _ _ _ _ _ _ _ _ _ ↦ by rw [h], fun h ↦ ?_⟩
  ext x y z
  induction x using DirectSum.Decomposition.inductionOn ℳ₁ with
  | zero => simp
  | @homogeneous a m₁ =>
    induction y using DirectSum.Decomposition.inductionOn ℳ₂ with
    | zero => simp
    | @homogeneous b m₂ =>
      induction z using DirectSum.Decomposition.inductionOn ℳ₃ with
      | zero => simp
      | @homogeneous c m₃ => exact h a b c m₁ m₂ m₃ m₁.property m₂.property m₃.property
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

end CurriedExtensionality

section ConvolutionFormula

variable {R Γ ι : Type*} {M : ι → Type*} {N : Type*}
  [Semiring R] [AddCommMonoid Γ] [DecidableEq Γ] [DecidableEq ι] [Fintype ι]
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]
  [AddCommMonoid N] [Module R N]
  (ℳ : ∀ k, Γ → Submodule R (M k)) (𝒩 : Γ → Submodule R N)
  [∀ k, DirectSum.Decomposition (ℳ k)] [DirectSum.Decomposition 𝒩]

/-- Convolution formula characterizing even multilinear maps via homogeneous component projections.
-/
theorem isEvenMultilinear_iff_decompose_apply
    [∀ k (j : Γ) (y : ℳ k j), Decidable (y ≠ 0)]
    (f : MultilinearMap (RingHom.id R) M N) :
    IsEvenMultilinear ℳ 𝒩 f ↔
      ∀ (x : ∀ k, M k) (δ : Γ),
        (DirectSum.decompose 𝒩 (f x) δ : N) =
          ∑ γ ∈ (Fintype.piFinset fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support).filter
              (fun γ ↦ ∑ k, γ k = δ),
            f (fun k ↦ (DirectSum.decompose (ℳ k) (x k) (γ k) : M k)) := by
  rw [isEvenMultilinear_iff]
  constructor
  · intro hf x δ
    rw [multilinearMap_eq_sum_decompose ℳ f x]
    have hadd :
        (DirectSum.decompose 𝒩
          (∑ γ ∈ Fintype.piFinset fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support,
            f (fun k ↦ (DirectSum.decompose (ℳ k) (x k) (γ k) : M k))) δ : N) =
          ∑ γ ∈ Fintype.piFinset fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support,
            (DirectSum.decompose 𝒩
              (f (fun k ↦ (DirectSum.decompose (ℳ k) (x k) (γ k) : M k))) δ : N) := by
      rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
    rw [hadd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hmem : f (fun k ↦ (DirectSum.decompose (ℳ k) (x k) (γ k) : M k)) ∈ 𝒩 (∑ k, γ k) :=
      hf γ _ fun k ↦ (DirectSum.decompose (ℳ k) (x k) (γ k)).property
    split_ifs with hsum
    · rw [← hsum, DirectSum.decompose_of_mem_same 𝒩 hmem]
    · exact DirectSum.decompose_of_mem_ne 𝒩 hmem hsum
  · intro h γ x hx
    classical
    by_cases hzero : ∃ k₀, x k₀ = 0
    · obtain ⟨k₀, hk₀⟩ := hzero
      have hupd : x = Function.update x k₀ 0 := by
        ext k
        by_cases hk : k = k₀
        · subst hk; simp [hk₀]
        · simp [Function.update_of_ne hk]
      have hfx : f x = 0 := by
        rw [hupd]
        exact f.map_update_zero x k₀
      rw [hfx]
      exact (𝒩 _).zero_mem
    · push Not at hzero
      have hsupp : ∀ k, (DirectSum.decompose (ℳ k) (x k)).support = {γ k} := by
        intro k
        rw [DirectSum.decompose_of_mem (ℳ k) (hx k)]
        ext j
        simp only [DFinsupp.mem_support_iff, Finset.mem_singleton]
        by_cases hj : j = γ k
        · subst hj
          simp [DirectSum.of_eq_same, Subtype.ext_iff, hzero k]
        · simp [DirectSum.of_eq_of_ne (γ k) j _ hj, hj]
      have hconv := h x (∑ k, γ k)
      have hpi :
          Fintype.piFinset (fun k ↦ (DirectSum.decompose (ℳ k) (x k)).support) = {γ} := by
        ext α
        simp [hsupp, funext_iff]
      simp only [hpi, Finset.filter_singleton, ↓reduceIte, Finset.sum_singleton] at hconv
      have hterm :
          f (fun k ↦ (DirectSum.decompose (ℳ k) (x k) (γ k) : M k)) = f x := by
        refine congrArg f (funext fun k ↦ ?_)
        simp [DirectSum.decompose_of_mem_same (ℳ k) (hx k)]
      rw [hterm] at hconv
      rw [← hconv]
      exact (DirectSum.decompose 𝒩 (f x) (∑ k, γ k)).property

end ConvolutionFormula

section BilinearConvolution

variable {R Γ M₁ M₂ N : Type*}
  [CommSemiring R] [AddCommMonoid Γ] [DecidableEq Γ]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid N] [Module R N]
  {ℳ₁ : Γ → Submodule R M₁} {ℳ₂ : Γ → Submodule R M₂} {𝒩 : Γ → Submodule R N}
  [DirectSum.Decomposition ℳ₁] [DirectSum.Decomposition ℳ₂] [DirectSum.Decomposition 𝒩]

/-- Convolution formula for an even bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] N`. -/
theorem IsEvenBilinear.decompose_apply
    [∀ (a : Γ) (y : ℳ₁ a), Decidable (y ≠ 0)]
    [∀ (b : Γ) (z : ℳ₂ b), Decidable (z ≠ 0)]
    {B : M₁ →ₗ[R] M₂ →ₗ[R] N} (hB : IsEvenBilinear ℳ₁ ℳ₂ 𝒩 B)
    (x : M₁) (y : M₂) (δ : Γ) :
    (DirectSum.decompose 𝒩 (B x y) δ : N) =
      ∑ a ∈ (DirectSum.decompose ℳ₁ x).support,
        ∑ b ∈ (DirectSum.decompose ℳ₂ y).support,
          if a + b = δ then B (DirectSum.decompose ℳ₁ x a : M₁) (DirectSum.decompose ℳ₂ y b : M₂)
          else 0 := by
  have hx : x = ∑ a ∈ (DirectSum.decompose ℳ₁ x).support, (DirectSum.decompose ℳ₁ x a : M₁) :=
    (DirectSum.sum_support_decompose ℳ₁ x).symm
  have hy : y = ∑ b ∈ (DirectSum.decompose ℳ₂ y).support, (DirectSum.decompose ℳ₂ y b : M₂) :=
    (DirectSum.sum_support_decompose ℳ₂ y).symm
  have hBxy :
      B x y =
        ∑ a ∈ (DirectSum.decompose ℳ₁ x).support,
          ∑ b ∈ (DirectSum.decompose ℳ₂ y).support,
            B (DirectSum.decompose ℳ₁ x a : M₁) (DirectSum.decompose ℳ₂ y b : M₂) := by
    conv_lhs => rw [hx, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => rw [hy, map_sum]
  rw [hBxy, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hmem : B (DirectSum.decompose ℳ₁ x a : M₁) (DirectSum.decompose ℳ₂ y b : M₂) ∈
      𝒩 (a + b) :=
    hB (DirectSum.decompose ℳ₁ x a).property (DirectSum.decompose ℳ₂ y b).property
  split_ifs with hab
  · rw [← hab, DirectSum.decompose_of_mem_same 𝒩 hmem]
  · exact DirectSum.decompose_of_mem_ne 𝒩 hmem hab

end BilinearConvolution

/-! ### 4. Concrete witnesses on `ℤ × ℤ` -/

section Witnesses

private def extIntAxisGrading (a : ℤ) : Submodule ℤ (ℤ × ℤ) :=
  if a = 0 then LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  else if a = 1 then LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
  else ⊥

private lemma mem_extIntAxisGrading_zero {x : ℤ × ℤ} :
    x ∈ extIntAxisGrading 0 ↔ x.2 = 0 := by
  simp only [extIntAxisGrading, ↓reduceIte, LinearMap.mem_range, LinearMap.inl_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk], fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩⟩

private lemma mem_extIntAxisGrading_one {x : ℤ × ℤ} :
    x ∈ extIntAxisGrading 1 ↔ x.1 = 0 := by
  simp only [extIntAxisGrading, one_ne_zero, ↓reduceIte, LinearMap.mem_range, LinearMap.inr_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk], fun h ↦ ⟨x.2, Prod.ext h.symm rfl⟩⟩

@[instance_reducible]
private noncomputable def decompositionExtIntAxisGrading :
    DirectSum.Decomposition extIntAxisGrading :=
  let p0 : (ℤ × ℤ) →ₗ[ℤ] extIntAxisGrading 0 :=
    ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict (extIntAxisGrading 0)
      fun _ ↦ mem_extIntAxisGrading_zero.mpr rfl
  let p1 : (ℤ × ℤ) →ₗ[ℤ] extIntAxisGrading 1 :=
    ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)).codRestrict (extIntAxisGrading 1)
      fun _ ↦ mem_extIntAxisGrading_one.mpr rfl
  let decomp : (ℤ × ℤ) →ₗ[ℤ] ⨁ a : ℤ, extIntAxisGrading a :=
    (DirectSum.lof ℤ ℤ (fun a ↦ extIntAxisGrading a) 0).comp p0 +
      (DirectSum.lof ℤ ℤ (fun a ↦ extIntAxisGrading a) 1).comp p1
  DirectSum.Decomposition.ofLinearMap extIntAxisGrading decomp
    (LinearMap.ext fun x ↦ by
      simp only [decomp, p0, p1, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.inl_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, LinearMap.snd_apply, LinearMap.id_apply]
      ext <;> simp)
    (DirectSum.linearMap_ext ℤ fun a ↦ LinearMap.ext fun y ↦ by
      simp only [decomp, p0, p1, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.add_apply, LinearMap.id_apply]
      by_cases ha0 : a = 0
      · subst ha0
        have hy2 : (y : ℤ × ℤ).2 = 0 := mem_extIntAxisGrading_zero.mp y.property
        have h0 : ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict
            (extIntAxisGrading 0) (fun _ ↦ mem_extIntAxisGrading_zero.mpr rfl) (y : ℤ × ℤ) = y :=
          Subtype.ext (Prod.ext rfl hy2.symm)
        have h1 : ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)).codRestrict
            (extIntAxisGrading 1) (fun _ ↦ mem_extIntAxisGrading_one.mpr rfl) (y : ℤ × ℤ) = 0 :=
          Subtype.ext (Prod.ext rfl hy2)
        rw [h0, h1, map_zero, add_zero]
      · by_cases ha1 : a = 1
        · subst ha1
          have hy1 : (y : ℤ × ℤ).1 = 0 := mem_extIntAxisGrading_one.mp y.property
          have h0 : ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)).codRestrict
              (extIntAxisGrading 0) (fun _ ↦ mem_extIntAxisGrading_zero.mpr rfl) (y : ℤ × ℤ) = 0 :=
            Subtype.ext (Prod.ext hy1 rfl)
          have h1 : ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)).codRestrict
              (extIntAxisGrading 1) (fun _ ↦ mem_extIntAxisGrading_one.mpr rfl) (y : ℤ × ℤ) = y :=
            Subtype.ext (Prod.ext hy1.symm rfl)
          rw [h0, h1, map_zero, zero_add]
        · have hybot : extIntAxisGrading a = ⊥ := by simp [extIntAxisGrading, ha0, ha1]
          have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot ℤ).mp (hybot ▸ y.property))
          subst hy0
          simp)

/-- Non-vacuity witness for `homogeneousExtendMultilinear` over `ℤ`: extending a family of
piecewise bilinear forms on `ℤ × ℤ` gives an even multilinear map with nontrivial degree-`0`
and degree-`1` action. -/
theorem exists_homogeneousExtendMultilinear_witness_int :
    ∃ (𝒢 : ℤ → Submodule ℤ (ℤ × ℤ)) (_ : DirectSum.Decomposition 𝒢)
      (f : (γ : Bool → ℤ) →
        MultilinearMap (RingHom.id ℤ) (fun k : Bool ↦ 𝒢 (γ k)) (ℤ × ℤ))
      (F : MultilinearMap (RingHom.id ℤ) (fun _ : Bool ↦ ℤ × ℤ) (ℤ × ℤ)),
      F = homogeneousExtendMultilinear (fun _ : Bool ↦ 𝒢) f ∧
        F (fun b ↦ match b with | false => (1, 0) | true => (0, 1)) = (0, 2) ∧
        F (fun b ↦ match b with | false => (1, 0) | true => (1, 0)) = (1, 0) ∧
        IsEvenMultilinear (fun _ : Bool ↦ 𝒢) 𝒢 F := by
  let _ : DirectSum.Decomposition extIntAxisGrading := decompositionExtIntAxisGrading
  let baseMul : MultilinearMap (RingHom.id ℤ) (fun _ : Bool ↦ ℤ × ℤ) (ℤ × ℤ) :=
    { toFun := fun p ↦
        ((p false).1 * (p true).1, (p false).1 * (p true).2 + (p false).2 * (p true).1)
      map_update_add' := fun p k x₁ x₂ ↦ by cases k <;> ext <;> simp <;> ring
      map_update_smul' := fun p k r x ↦ by cases k <;> ext <;> simp <;> ring }
  let piece (γ : Bool → ℤ) :
      MultilinearMap (RingHom.id ℤ) (fun k : Bool ↦ extIntAxisGrading (γ k)) (ℤ × ℤ) :=
    if h : γ false = 0 ∧ γ true = 1 then
      (2 : ℤ) • baseMul.compLinearMap (fun k ↦ (extIntAxisGrading (γ k)).subtype)
    else baseMul.compLinearMap (fun k ↦ (extIntAxisGrading (γ k)).subtype)
  let F := homogeneousExtendMultilinear (fun _ : Bool ↦ extIntAxisGrading) piece
  have hbase_even :
      IsEvenMultilinear (fun _ : Bool ↦ extIntAxisGrading) extIntAxisGrading baseMul := by
    rw [isEvenMultilinear_iff]
    intro γ x hx
    have hsum : (∑ k : Bool, γ k) = γ false + γ true := by simp [add_comm]
    rw [hsum]
    by_cases h00 : γ false = 0 ∧ γ true = 0
    · rw [h00.1, h00.2, zero_add]
      have h1 := mem_extIntAxisGrading_zero.mp (h00.1 ▸ hx false)
      have h2 := mem_extIntAxisGrading_zero.mp (h00.2 ▸ hx true)
      exact mem_extIntAxisGrading_zero.mpr (by simp [baseMul, h1, h2])
    · by_cases h01 : γ false = 0 ∧ γ true = 1
      · rw [h01.1, h01.2, zero_add]
        have h1 := mem_extIntAxisGrading_zero.mp (h01.1 ▸ hx false)
        have h2 := mem_extIntAxisGrading_one.mp (h01.2 ▸ hx true)
        exact mem_extIntAxisGrading_one.mpr (by simp [baseMul, h1, h2])
      · by_cases h10 : γ false = 1 ∧ γ true = 0
        · rw [h10.1, h10.2, add_zero]
          have h1 := mem_extIntAxisGrading_one.mp (h10.1 ▸ hx false)
          have h2 := mem_extIntAxisGrading_zero.mp (h10.2 ▸ hx true)
          exact mem_extIntAxisGrading_one.mpr (by simp [baseMul, h1, h2])
        · by_cases hf0 : γ false = 0
          · by_cases ht0 : γ true = 0
            · exact absurd ⟨hf0, ht0⟩ h00
            · by_cases ht1 : γ true = 1
              · exact absurd ⟨hf0, ht1⟩ h01
              · have hbot : extIntAxisGrading (γ true) = ⊥ := by
                  simp [extIntAxisGrading, ht0, ht1]
                have htmem : x true = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ hx true)
                have hfx0 : baseMul x = 0 := by simp [baseMul, htmem]
                rw [hfx0]
                exact (extIntAxisGrading _).zero_mem
          · by_cases hf1 : γ false = 1
            · by_cases ht0 : γ true = 0
              · exact absurd ⟨hf1, ht0⟩ h10
              · by_cases ht1 : γ true = 1
                · have hf' := mem_extIntAxisGrading_one.mp (hf1 ▸ hx false)
                  have ht' := mem_extIntAxisGrading_one.mp (ht1 ▸ hx true)
                  have hx11 : baseMul x = 0 := by simp [baseMul, hf', ht']
                  rw [hx11]
                  exact (extIntAxisGrading _).zero_mem
                · have hbot : extIntAxisGrading (γ true) = ⊥ := by
                    simp [extIntAxisGrading, ht0, ht1]
                  have htmem : x true = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ hx true)
                  have hfx0 : baseMul x = 0 := by simp [baseMul, htmem]
                  rw [hfx0]
                  exact (extIntAxisGrading _).zero_mem
            · have hbot : extIntAxisGrading (γ false) = ⊥ := by
                simp [extIntAxisGrading, hf0, hf1]
              have hfmem : x false = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ hx false)
              have hfx0 : baseMul x = 0 := by simp [baseMul, hfmem]
              rw [hfx0]
              exact (extIntAxisGrading _).zero_mem
  refine ⟨extIntAxisGrading, decompositionExtIntAxisGrading, piece, F, rfl, ?_, ?_, ?_⟩
  · have hx : ∀ k : Bool,
        (match k with | false => ((1, 0) : ℤ × ℤ) | true => (0, 1)) ∈
          extIntAxisGrading (match k with | false => (0 : ℤ) | true => 1) := fun k ↦ by
      cases k <;> simp [mem_extIntAxisGrading_zero, mem_extIntAxisGrading_one]
    rw [homogeneousExtendMultilinear_of_mem _ _ hx]
    simp [piece, baseMul]
  · have hx : ∀ k : Bool,
        (match k with | false => ((1, 0) : ℤ × ℤ) | true => (1, 0)) ∈
          extIntAxisGrading (0 : ℤ) := fun k ↦ by
      cases k <;> exact mem_extIntAxisGrading_zero.mpr rfl
    rw [homogeneousExtendMultilinear_of_mem (i := fun _ ↦ 0) _ _ hx]
    simp [piece, baseMul]
  · refine IsEvenMultilinear.homogeneousExtendMultilinear _ _ _ fun γ x ↦ ?_
    have hm := hbase_even.map_mem fun k ↦ (x k).property
    dsimp [piece]
    split_ifs with h
    · exact Submodule.smul_mem _ 2 hm
    · exact hm

/-- Non-vacuity witness for `gradedTwist₂`: twisting a nontrivial even bilinear multiplication on
`ℤ × ℤ` preserves evenness while changing its values on nonzero-degree inputs. -/
theorem exists_gradedTwist₂_witness_int :
    ∃ (𝒢 : ℤ → Submodule ℤ (ℤ × ℤ)) (_ : DirectSum.Decomposition 𝒢)
      (B : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)),
      IsEvenBilinear 𝒢 𝒢 𝒢 B ∧
      IsEvenBilinear 𝒢 𝒢 𝒢 (gradedTwist₂ 𝒢 𝒢 (fun a b ↦ 2 * a + 3 * b + 1) B) ∧
      B (1, 0) (0, 1) = (0, 1) ∧
      gradedTwist₂ 𝒢 𝒢 (fun a b ↦ 2 * a + 3 * b + 1) B (1, 0) (0, 1) = (0, 4) := by
  let _ : DirectSum.Decomposition extIntAxisGrading := decompositionExtIntAxisGrading
  let B : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    LinearMap.mk₂ ℤ
      (fun x y ↦ (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
      (fun x₁ x₂ y ↦ by ext <;> simp <;> ring)
      (fun r x y ↦ by ext <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext <;> simp <;> ring)
      (fun r x y ↦ by ext <;> simp <;> ring)
  have hB : IsEvenBilinear extIntAxisGrading extIntAxisGrading extIntAxisGrading B := by
    intro a b x y hx hy
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · subst ha0 hb0
      have hx' := mem_extIntAxisGrading_zero.mp hx
      have hy' := mem_extIntAxisGrading_zero.mp hy
      rw [zero_add]
      exact mem_extIntAxisGrading_zero.mpr (by simp [B, hx', hy'])
    · by_cases hb1 : b = 1
      · subst ha0 hb1
        have hx' := mem_extIntAxisGrading_zero.mp hx
        have hy' := mem_extIntAxisGrading_one.mp hy
        rw [zero_add]
        exact mem_extIntAxisGrading_one.mpr (by simp [B, hx', hy'])
      · have hybot : extIntAxisGrading b = ⊥ := by simp [extIntAxisGrading, hb0, hb1]
        have hy0 : y = 0 := (Submodule.mem_bot ℤ).mp (hybot ▸ hy)
        subst hy0; simp
    · by_cases ha1 : a = 1
      · subst ha1 hb0
        have hx' := mem_extIntAxisGrading_one.mp hx
        have hy' := mem_extIntAxisGrading_zero.mp hy
        rw [add_zero]
        exact mem_extIntAxisGrading_one.mpr (by simp [B, hx', hy'])
      · have hxbot : extIntAxisGrading a = ⊥ := by simp [extIntAxisGrading, ha0, ha1]
        have hx0 : x = 0 := (Submodule.mem_bot ℤ).mp (hxbot ▸ hx)
        subst hx0; simp
    · by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1
      · subst ha1 hb1
        have hx' := mem_extIntAxisGrading_one.mp hx
        have hy' := mem_extIntAxisGrading_one.mp hy
        have hB0 : B x y = 0 := by ext <;> simp [B, hx', hy']
        rw [hB0]
        exact (extIntAxisGrading _).zero_mem
      · have hybot : extIntAxisGrading b = ⊥ := by simp [extIntAxisGrading, hb0, hb1]
        have hy0 : y = 0 := (Submodule.mem_bot ℤ).mp (hybot ▸ hy)
        subst hy0; simp
      · have hxbot : extIntAxisGrading a = ⊥ := by simp [extIntAxisGrading, ha0, ha1]
        have hx0 : x = 0 := (Submodule.mem_bot ℤ).mp (hxbot ▸ hx)
        subst hx0; simp
      · have hxbot : extIntAxisGrading a = ⊥ := by simp [extIntAxisGrading, ha0, ha1]
        have hx0 : x = 0 := (Submodule.mem_bot ℤ).mp (hxbot ▸ hx)
        subst hx0; simp
  refine ⟨extIntAxisGrading, decompositionExtIntAxisGrading, B, hB,
    hB.gradedTwist₂ (fun a b ↦ 2 * a + 3 * b + 1), by simp [B], ?_⟩
  rw [gradedTwist₂_of_mem _ _ _ _
    (mem_extIntAxisGrading_zero.mpr rfl) (mem_extIntAxisGrading_one.mpr rfl)]
  ext <;> simp [B]

end Witnesses

end ColorAlgebra
