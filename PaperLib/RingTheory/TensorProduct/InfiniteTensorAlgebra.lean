module

public import PaperLib.RingTheory.TensorProduct.PiTensorProduct
public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.LinearAlgebra.Matrix.TensorProduct

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Infinite Tensor Products of Algebras and Local Matrix Algebras

Given a commutative semiring $F$, an arbitrary index type $I$, and a family of associative unital
$F$-algebras $(A_i)_{i \in I}$, this module constructs the infinite tensor product algebra
$\bigotimes_{i \in I} A_i$ as the algebraic direct limit of the finite-subset tensor products
$\bigotimes_{i \in J} A_i$ ($J \subseteq_{\mathrm{fin}} I$) along the canonical unital transition
homomorphisms inserting $1 \in A_j$ on complementary indices $j \in J_2 \setminus J_1$, under
standard Lean axioms:

1. **Finite-subset transition maps**: `PaperLib.PiTensorProduct.finsetTransition` for
   $J_1 \subseteq J_2$, functoriality (`PaperLib.PiTensorProduct.finsetTransition_refl`,
   `PaperLib.PiTensorProduct.finsetTransition_comp`), the resulting `DirectedSystem` structure over
   `Finset I`, and injectivity (`PaperLib.PiTensorProduct.finsetTransition_injective`) over a
   field $F$ whenever every $A_i$ is nontrivial.
2. **Infinite tensor product algebra**: `PaperLib.InfiniteTensorAlgebra F A`, together with its
   canonical finite-subset embeddings `PaperLib.InfiniteTensorAlgebra.ofFinset`, single-factor
   embeddings `PaperLib.InfiniteTensorAlgebra.single`, injectivity
   (`PaperLib.InfiniteTensorAlgebra.ofFinset_injective`,
   `PaperLib.InfiniteTensorAlgebra.single_injective`), local finiteness
   (`PaperLib.InfiniteTensorAlgebra.exists_mem_range_ofFinset`), induction principle, and universal
   lifting property (`PaperLib.InfiniteTensorAlgebra.lift`).
3. **Finite matrix tensor products and local matrix subalgebras**:
   `PaperLib.Matrix.piTensorAlgEquiv` identifying
   $\bigotimes_{j \in J} M_{n_j}(F) \simeq_{\mathrm{Alg}} M_{\prod_j n_j}(F)$ via Kronecker
   products, and `PaperLib.InfiniteTensorAlgebra.exists_matrixSubalgebra_of_finset` showing that
   every finite subset of $\bigotimes_{i \in I} M_{n_i}(F)$ ($n_i \in \mathbb{N}_+$) lies inside
   a unital subalgebra isomorphic to $M_{\prod_{i \in J} n_i}(F)$.

## Main definitions

- `PaperLib.PiTensorProduct.finsetTransition`: unital $F$-algebra homomorphism
  `(⨂[F] i : J₁, A i) →ₐ[F] (⨂[F] i : J₂, A i)` for `h : J₁ ⊆ J₂`.
- `PaperLib.PiTensorProduct.instDirectedSystemFinsetTransition`: directed system structure on
  finite-subset tensor products along `PaperLib.PiTensorProduct.finsetTransition`.
- `PaperLib.InfiniteTensorAlgebra`, `PaperLib.InfiniteTensorAlgebra.ofFinset`,
  `PaperLib.InfiniteTensorAlgebra.single`, `PaperLib.InfiniteTensorAlgebra.lift`: the infinite
  tensor product $F$-algebra, finite-subset and single-factor embeddings, and universal property.
- `PaperLib.Matrix.piTensorAlgEquiv`: $F$-algebra equivalence
  `(⨂[F] j : J, Matrix (Fin (n j)) (Fin (n j)) F) ≃ₐ[F]
    Matrix (Fin (∏ j : J, n j)) (Fin (∏ j : J, n j)) F`.

## Main results

- `PaperLib.PiTensorProduct.finsetTransition_refl`,
  `PaperLib.PiTensorProduct.finsetTransition_comp`,
  `PaperLib.PiTensorProduct.finsetTransition_injective`: functoriality and injectivity of
  finite-subset tensor transitions.
- `PaperLib.InfiniteTensorAlgebra.ofFinset_injective`,
  `PaperLib.InfiniteTensorAlgebra.single_injective`,
  `PaperLib.InfiniteTensorAlgebra.exists_mem_range_ofFinset`,
  `PaperLib.InfiniteTensorAlgebra.commute_single`: injectivity, local finiteness, and
  disjoint-factor commutativity.
- `PaperLib.InfiniteTensorAlgebra.exists_matrixSubalgebra_prod_finset`,
  `PaperLib.InfiniteTensorAlgebra.exists_matrixSubalgebra_of_finset`,
  `PaperLib.InfiniteTensorAlgebra.exists_noncommutative_subalgebra_of_two_by_two`: local
  matrix-algebra structure of infinite tensor products of matrix algebras and noncommutativity
  witness.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [C. Kassel, *Quantum groups*][kassel-1995] (1995), Springer-Verlag, New York,
  doi:10.1007/978-1-4612-0783-2.
* [B. E. Blackadar, *Infinite tensor products of $C^*$-algebras*][blackadar-1977], Pacific J. Math.
  72 (1977), 313–334, doi:10.2140/pjm.1977.72.313.
* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).

## Tags

infinite tensor product, direct limit, matrix algebra, Kronecker product
-/

public section

open scoped TensorProduct

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

section FinsetTransition

variable (F : Type*) {I : Type*} (A : I → Type*) [CommSemiring F]
  [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)]

private theorem extend_update_eq {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂)
    [∀ j : J₂, Decidable ((j : I) ∈ J₁)] [DecidableEq ↥J₁] [DecidableEq ↥J₂]
    (m : ∀ i : J₁, A i) (i : J₁) (u : A i) :
    (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then Function.update m i u ⟨j, hj⟩ else 1) =
      Function.update (β := fun j : J₂ ↦ A j.val)
        (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then m ⟨j, hj⟩ else 1)
        ⟨i.val, h i.property⟩ u := by
  ext j
  by_cases hji : j = ⟨i.val, h i.property⟩
  · subst hji
    simp only [i.property, ↓reduceDIte]
    rw [Function.update_self, Function.update_self]
  · by_cases hj : (j : I) ∈ J₁
    · have hne : (⟨j, hj⟩ : J₁) ≠ i := fun h' ↦
        hji (Subtype.ext (congrArg (Subtype.val : J₁ → I) h'))
      simp [hj, Function.update_of_ne hne, Function.update_of_ne hji]
    · simp [hj, Function.update_of_ne hji]

/-- Canonical unital $F$-algebra transition homomorphism
`(⨂[F] i : J₁, A i) →ₐ[F] (⨂[F] j : J₂, A j)` for an inclusion `h : J₁ ⊆ J₂` of finite
subsets of $I$, inserting $1 \in A_j$ on indices $j \in J_2 \setminus J_1$. -/
@[expose] noncomputable def finsetTransition {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂) :
    (⨂[F] i : J₁, A i) →ₐ[F] (⨂[F] j : J₂, A j) := by
  classical
  exact liftAlgHom
    { toFun := fun x ↦ tprod F (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then x ⟨j, hj⟩ else 1)
      map_update_add' := fun m i u v ↦ by
        rw [extend_update_eq A h m i (u + v), extend_update_eq A h m i u,
          extend_update_eq A h m i v]
        exact MultilinearMap.map_update_add (tprod F (s := fun j : J₂ ↦ A j.val))
          (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then m ⟨j, hj⟩ else 1) ⟨i.val, h i.property⟩ u v
      map_update_smul' := fun m i c u ↦ by
        rw [extend_update_eq A h m i (c • u), extend_update_eq A h m i u]
        exact MultilinearMap.map_update_smul (tprod F (s := fun j : J₂ ↦ A j.val))
          (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then m ⟨j, hj⟩ else 1) ⟨i.val, h i.property⟩ c u }
    (by
      change tprod F (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then (1 : A j) else 1) = 1
      have hone : (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then (1 : A j) else 1) = 1 := by
        ext j
        split_ifs <;> rfl
      rw [hone, _root_.PiTensorProduct.one_def])
    (fun x y ↦ by
      change
        tprod F (s := fun j : J₂ ↦ A j.val)
          (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then (x * y) ⟨j, hj⟩ else 1) =
        tprod F (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then x ⟨j, hj⟩ else 1) *
          tprod F (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then y ⟨j, hj⟩ else 1)
      rw [tprod_mul_tprod]
      congr 1
      ext j
      by_cases hj : (j : I) ∈ J₁ <;> simp [hj])

/-- Evaluating `PaperLib.PiTensorProduct.finsetTransition` on a pure tensor `tprod F x` inserts `1`
at every coordinate outside `J₁`. -/
@[simp, grind =]
theorem finsetTransition_tprod {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂)
    [∀ j : J₂, Decidable ((j : I) ∈ J₁)] (x : ∀ i : J₁, A i) :
    finsetTransition F A h (tprod F x) =
      tprod F (fun j : J₂ ↦ if hj : (j : I) ∈ J₁ then x ⟨j, hj⟩ else 1) := by
  dsimp only [finsetTransition]
  rw [liftAlgHom_apply, lift.tprod]
  refine congrArg (tprod F (s := fun j : J₂ ↦ A j.val)) ?_
  ext j
  by_cases hj : (j : I) ∈ J₁ <;> simp [hj]

/-- Compatibility of `PaperLib.PiTensorProduct.finsetTransition` with `PiTensorProduct.singleAlgHom`
on elements. -/
@[simp↓, grind =]
theorem finsetTransition_singleAlgHom [DecidableEq I] {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂)
    (i : J₁) (a : A i) :
    finsetTransition F A h (singleAlgHom i a) = singleAlgHom ⟨i.val, h i.property⟩ a := by
  rw [singleAlgHom_apply, singleAlgHom_apply, finsetTransition_tprod]
  congr 1
  ext j
  by_cases hji : j = ⟨i.val, h i.property⟩
  · subst hji
    simp [i.property]
  · by_cases hj : (j : I) ∈ J₁
    · have hne : (⟨j, hj⟩ : J₁) ≠ i := fun h' ↦
        hji (Subtype.ext (congrArg (Subtype.val : J₁ → I) h'))
      simp [hj, Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hji]
    · simp [hj, Pi.mulSingle_eq_of_ne hji]

/-- Composing `PaperLib.PiTensorProduct.finsetTransition` with `PiTensorProduct.singleAlgHom`
intertwines the inclusion `J₁ ↪ J₂`. -/
@[simp, grind =]
theorem finsetTransition_comp_singleAlgHom [DecidableEq I] {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂)
    (i : J₁) :
    (finsetTransition F A h).comp (singleAlgHom i) =
      singleAlgHom (R := F) (A := fun j : J₂ ↦ A j.val) ⟨i.val, h i.property⟩ :=
  AlgHom.ext (finsetTransition_singleAlgHom F A h i)

/-- The finite-subset transition map for `J ⊆ J` is the identity $F$-algebra homomorphism. -/
@[simp, grind =]
theorem finsetTransition_refl (J : Finset I) (h : J ⊆ J) :
    finsetTransition F A h = AlgHom.id F (⨂[F] i : J, A i) := by
  classical
  apply algHom_ext
  intro i
  ext a
  simp

/-- Pointwise evaluation of `PaperLib.PiTensorProduct.finsetTransition` on `J ⊆ J` acts as the
identity. -/
theorem finsetTransition_refl_apply (J : Finset I) (h : J ⊆ J) (x : ⨂[F] i : J, A i) :
    finsetTransition F A h x = x :=
  DFunLike.congr_fun (finsetTransition_refl F A J h) x

/-- Composition of two `PaperLib.PiTensorProduct.finsetTransition` morphisms equals the transition
morphism for the transitive subset inclusion. -/
@[simp, grind =]
theorem finsetTransition_comp {J₁ J₂ J₃ : Finset I} (h₁₂ : J₁ ⊆ J₂) (h₂₃ : J₂ ⊆ J₃)
    (h₁₃ : J₁ ⊆ J₃) :
    (finsetTransition F A h₂₃).comp (finsetTransition F A h₁₂) = finsetTransition F A h₁₃ := by
  classical
  apply algHom_ext
  intro i
  ext a
  have h1 : (finsetTransition F A h₁₂) (singleAlgHom i a) =
      singleAlgHom ⟨i.val, h₁₂ i.property⟩ a :=
    finsetTransition_singleAlgHom F A h₁₂ i a
  have h2 :
      (finsetTransition F A h₂₃) (singleAlgHom ⟨i.val, h₁₂ i.property⟩ a) =
        singleAlgHom ⟨i.val, h₁₃ i.property⟩ a :=
    finsetTransition_singleAlgHom F A h₂₃ ⟨i.val, h₁₂ i.property⟩ a
  have h3 : (finsetTransition F A h₁₃) (singleAlgHom i a) =
      singleAlgHom ⟨i.val, h₁₃ i.property⟩ a :=
    finsetTransition_singleAlgHom F A h₁₃ i a
  simp only [AlgHom.comp_apply, h1, h2, h3]

/-- Pointwise evaluation of the composite of two `PaperLib.PiTensorProduct.finsetTransition`
morphisms. -/
theorem finsetTransition_comp_apply {J₁ J₂ J₃ : Finset I} (h₁₂ : J₁ ⊆ J₂) (h₂₃ : J₂ ⊆ J₃)
    (h₁₃ : J₁ ⊆ J₃) (x : ⨂[F] i : J₁, A i) :
    finsetTransition F A h₂₃ (finsetTransition F A h₁₂ x) = finsetTransition F A h₁₃ x :=
  DFunLike.congr_fun (finsetTransition_comp F A h₁₂ h₂₃ h₁₃) x

/-- Directed system instance on `fun J : Finset I ↦ ⨂[F] i : J, A i` along
`PaperLib.PiTensorProduct.finsetTransition`. -/
instance instDirectedSystemFinsetTransition :
    DirectedSystem (fun J : Finset I ↦ ⨂[F] i : J, A i)
      (fun _ _ h ↦ finsetTransition F A h) where
  map_self J x := finsetTransition_refl_apply F A J le_rfl x
  map_map _ _ _ h₁₂ h₂₃ x := finsetTransition_comp_apply F A h₁₂ h₂₃ (h₁₂.trans h₂₃) x

end FinsetTransition

section Injectivity

private theorem linearIndepOn_singleton_one (F V : Type*) [Field F] [Ring V] [Algebra F V]
    [Nontrivial V] :
    LinearIndepOn F id ({(1 : V)} : Set V) := by
  rw [linearIndepOn_iff]
  intro l hl hzero
  have hsupp : l.support ⊆ {(1 : V)} :=
    fun x hx ↦ Finset.mem_singleton.mpr
      (Set.mem_singleton_iff.mp ((Finsupp.mem_supported F l).mp hl (Finset.mem_coe.mpr hx)))
  have h1 : l (1 : V) • (1 : V) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_subset hsupp (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]),
      Finset.sum_singleton] at hzero
    simpa using hzero
  ext x
  rcases eq_or_ne x 1 with rfl | hx
  · exact (smul_eq_zero.mp h1).resolve_right one_ne_zero
  · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hx (Finset.mem_singleton.mp (hsupp hmem))

/-- Over a field $F$, if every factor algebra $A_i$ is nontrivial, then every finite-subset
transition homomorphism `PaperLib.PiTensorProduct.finsetTransition F A h` is injective. -/
theorem finsetTransition_injective (F : Type*) {I : Type*} (A : I → Type*) [Field F]
    [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] [∀ i, Nontrivial (A i)]
    {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂) :
    Function.Injective (finsetTransition F A h) := by
  classical
  let h1 : ∀ i : I, LinearIndepOn F id ({(1 : A i)} : Set (A i)) :=
    fun i ↦ linearIndepOn_singleton_one F (A i)
  let κ : I → Type _ := fun i ↦ (h1 i).extend (Set.subset_univ _)
  let b : ∀ i : I, Module.Basis (κ i) F (A i) := fun i ↦ Module.Basis.extend (h1 i)
  let e₀ : ∀ i : I, κ i :=
    fun i ↦ ⟨1, (h1 i).subset_extend (Set.subset_univ _) (Set.mem_singleton 1)⟩
  have hb0 : ∀ i : I, b i (e₀ i) = 1 :=
    fun i ↦ Module.Basis.extend_apply_self (h1 i) (e₀ i)
  let B₁ : Module.Basis (∀ i : J₁, κ i.val) F (⨂[F] i : J₁, A i) :=
    _root_.Basis.piTensorProduct (fun i : J₁ ↦ b i.val)
  let B₂ : Module.Basis (∀ j : J₂, κ j.val) F (⨂[F] j : J₂, A j) :=
    _root_.Basis.piTensorProduct (fun j : J₂ ↦ b j.val)
  let emb : (∀ i : J₁, κ i.val) → (∀ j : J₂, κ j.val) :=
    fun p j ↦ if hj : (j : I) ∈ J₁ then p ⟨j, hj⟩ else e₀ j.val
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    ext i
    have hval := congrFun hpq ⟨i.val, h i.property⟩
    simp only [emb, i.property, ↓reduceDIte] at hval
    exact congrArg Subtype.val hval
  have hmap : (finsetTransition F A h).toLinearMap ∘ B₁ = B₂ ∘ emb := by
    ext p
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, B₁, B₂,
      _root_.Basis.piTensorProduct_apply, finsetTransition_tprod]
    congr 1
    ext j
    by_cases hj : (j : I) ∈ J₁ <;> simp [emb, hj, hb0]
  have hli : LinearIndependent F ((finsetTransition F A h).toLinearMap ∘ B₁) := by
    rw [hmap]
    exact B₂.linearIndependent.comp emb hemb_inj
  rw [← AlgHom.coe_toLinearMap, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hcomb : Finsupp.linearCombination F ((finsetTransition F A h).toLinearMap ∘ B₁)
      (B₁.repr x) = 0 := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
      ← map_smul, ← map_sum]
    change (finsetTransition F A h).toLinearMap (Finsupp.linearCombination F B₁ (B₁.repr x)) = 0
    rw [B₁.linearCombination_repr, hx]
  have hrepr : B₁.repr x = 0 := (_root_.linearIndependent_iff.mp hli) (B₁.repr x) hcomb
  exact B₁.repr.injective (hrepr.trans (map_zero B₁.repr).symm)

end Injectivity

end PaperLib.PiTensorProduct

namespace PaperLib

section InfiniteTensorAlgebra

/-- The infinite tensor product $\bigotimes_{i \in I} A_i$ of a family of associative unital
$F$-algebras $(A_i)_{i \in I}$, defined as the direct limit of the finite-subset tensor
products $\bigotimes_{i \in J} A_i$ ($J \subseteq_{\mathrm{fin}} I$) along
`PaperLib.PiTensorProduct.finsetTransition`. -/
@[expose] noncomputable def InfiniteTensorAlgebra (F : Type*) {I : Type*} (A : I → Type*)
    [CommSemiring F] [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)] : Type _ :=
  _root_.DirectLimit (fun J : Finset I ↦ ⨂[F] i : J, A i)
    (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h)

end InfiniteTensorAlgebra

end PaperLib

namespace PaperLib.InfiniteTensorAlgebra

section Basic

variable (F : Type*) {I : Type*} (A : I → Type*)

/-- Semiring structure on `PaperLib.InfiniteTensorAlgebra F A` inherited from the algebraic direct
limit. -/
noncomputable instance instSemiring [CommSemiring F] [∀ i, Semiring (A i)]
    [∀ i, Algebra F (A i)] : Semiring (InfiniteTensorAlgebra F A) :=
  inferInstanceAs
    (Semiring
      (_root_.DirectLimit (fun J : Finset I ↦ ⨂[F] i : J, A i)
        (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h)))

/-- Ring structure on `PaperLib.InfiniteTensorAlgebra F A` when `F` is a commutative ring and
every factor `A i` is a ring. -/
noncomputable instance instRing [CommRing F] [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] :
    Ring (InfiniteTensorAlgebra F A) :=
  inferInstanceAs
    (Ring
      (_root_.DirectLimit (fun J : Finset I ↦ ⨂[F] i : J, A i)
        (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h)))

/-- Canonical $F$-algebra structure on `PaperLib.InfiniteTensorAlgebra F A`. -/
noncomputable instance instAlgebra [CommSemiring F] [∀ i, Semiring (A i)]
    [∀ i, Algebra F (A i)] : Algebra F (InfiniteTensorAlgebra F A) :=
  inferInstanceAs
    (Algebra F
      (_root_.DirectLimit (fun J : Finset I ↦ ⨂[F] i : J, A i)
        (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h)))

variable [CommSemiring F] [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)]

/-- Canonical unital $F$-algebra homomorphism
`(⨂[F] i : J, A i) →ₐ[F] PaperLib.InfiniteTensorAlgebra F A` from a finite-subset tensor product
into the infinite tensor product. -/
@[expose] noncomputable def ofFinset (J : Finset I) :
    (⨂[F] i : J, A i) →ₐ[F] InfiniteTensorAlgebra F A :=
  _root_.DirectLimit.Algebra.of (fun K : Finset I ↦ ⨂[F] i : K, A i)
    (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h) J

/-- Defining formula for `PaperLib.InfiniteTensorAlgebra.ofFinset`. -/
theorem ofFinset_def (J : Finset I) :
    ofFinset F A J =
      _root_.DirectLimit.Algebra.of (fun K : Finset I ↦ ⨂[F] i : K, A i)
        (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h) J :=
  rfl

/-- Compatibility of `PaperLib.InfiniteTensorAlgebra.ofFinset` with
`PaperLib.PiTensorProduct.finsetTransition`. -/
@[simp, grind =]
theorem ofFinset_comp_finsetTransition {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂) :
    (ofFinset F A J₂).comp (PaperLib.PiTensorProduct.finsetTransition F A h) = ofFinset F A J₁ :=
  AlgHom.ext fun x ↦
    _root_.DirectLimit.Algebra.of_f
      (G := fun K : Finset I ↦ ⨂[F] i : K, A i)
      (f := fun _ _ h' ↦ PaperLib.PiTensorProduct.finsetTransition F A h') h x

/-- Pointwise compatibility of `PaperLib.InfiniteTensorAlgebra.ofFinset` with
`PaperLib.PiTensorProduct.finsetTransition`. -/
@[simp, grind =]
theorem ofFinset_finsetTransition_apply {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂)
    (x : ⨂[F] i : J₁, A i) :
    ofFinset F A J₂ (PaperLib.PiTensorProduct.finsetTransition F A h x) = ofFinset F A J₁ x :=
  DFunLike.congr_fun (ofFinset_comp_finsetTransition F A h) x

/-- Every element of `PaperLib.InfiniteTensorAlgebra F A` lies in the image of `ofFinset F A J`
for some finite subset `J : Finset I`. -/
theorem exists_ofFinset (z : InfiniteTensorAlgebra F A) :
    ∃ (J : Finset I) (x : ⨂[F] i : J, A i), ofFinset F A J x = z := by
  dsimp only [InfiniteTensorAlgebra] at z
  obtain ⟨J, x, hx⟩ := _root_.DirectLimit.exists_eq_mk _ z
  exact ⟨J, x, hx.symm⟩

/-- Local finiteness: every finite subset `S` of `PaperLib.InfiniteTensorAlgebra F A` is contained
in the range of `ofFinset F A J` for a single finite subset `J : Finset I`. -/
theorem exists_mem_range_ofFinset (S : Finset (InfiniteTensorAlgebra F A)) :
    ∃ J : Finset I, ∀ x ∈ S, x ∈ (ofFinset F A J).range := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp⟩
  | @insert z S' _ ih =>
    obtain ⟨J₁, hJ₁⟩ := ih
    obtain ⟨J₂, y, rfl⟩ := exists_ofFinset F A z
    refine ⟨J₁ ∪ J₂, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · refine ⟨PaperLib.PiTensorProduct.finsetTransition F A Finset.subset_union_right y, ?_⟩
      exact ofFinset_finsetTransition_apply F A Finset.subset_union_right y
    · obtain ⟨u, hu⟩ := hJ₁ w hw'
      refine ⟨PaperLib.PiTensorProduct.finsetTransition F A Finset.subset_union_left u, ?_⟩
      change ofFinset F A (J₁ ∪ J₂) (PaperLib.PiTensorProduct.finsetTransition F A _ u) = w
      rw [ofFinset_finsetTransition_apply]
      exact hu

/-- Induction principle for `PaperLib.InfiniteTensorAlgebra F A` along finite-subset tensor
products. -/
theorem induction_on {C : InfiniteTensorAlgebra F A → Prop}
    (z : InfiniteTensorAlgebra F A)
    (ih : ∀ (J : Finset I) (x : ⨂[F] i : J, A i), C (ofFinset F A J x)) :
    C z := by
  obtain ⟨J, x, rfl⟩ := exists_ofFinset F A z
  exact ih J x

/-- Universal lifting property of `PaperLib.InfiniteTensorAlgebra F A`: any compatible family of
$F$-algebra homomorphisms `(⨂[F] i : J, A i) →ₐ[F] P` out of finite-subset tensor products
descends uniquely to `PaperLib.InfiniteTensorAlgebra F A →ₐ[F] P`. -/
@[expose] noncomputable def lift {P : Type*} [Semiring P] [Algebra F P]
    (g : ∀ J : Finset I, (⨂[F] i : J, A i) →ₐ[F] P)
    (hg : ∀ {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂),
      (g J₂).comp (PaperLib.PiTensorProduct.finsetTransition F A h) = g J₁) :
    InfiniteTensorAlgebra F A →ₐ[F] P :=
  _root_.DirectLimit.Algebra.lift (fun K : Finset I ↦ ⨂[F] i : K, A i)
    (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h) P g
    (fun _ _ h x ↦ DFunLike.congr_fun (hg h) x)

/-- Defining formula for `PaperLib.InfiniteTensorAlgebra.lift`. -/
theorem lift_def {P : Type*} [Semiring P] [Algebra F P]
    (g : ∀ J : Finset I, (⨂[F] i : J, A i) →ₐ[F] P)
    (hg : ∀ {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂),
      (g J₂).comp (PaperLib.PiTensorProduct.finsetTransition F A h) = g J₁) :
    lift F A g hg =
      _root_.DirectLimit.Algebra.lift (fun K : Finset I ↦ ⨂[F] i : K, A i)
        (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h) P g
        (fun _ _ h x ↦ DFunLike.congr_fun (hg h) x) :=
  rfl

/-- Evaluating `PaperLib.InfiniteTensorAlgebra.lift` on `ofFinset F A J x` recovers `g J x`. -/
@[simp, grind =]
theorem lift_ofFinset {P : Type*} [Semiring P] [Algebra F P]
    (g : ∀ J : Finset I, (⨂[F] i : J, A i) →ₐ[F] P)
    (hg : ∀ {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂),
      (g J₂).comp (PaperLib.PiTensorProduct.finsetTransition F A h) = g J₁)
    (J : Finset I) (x : ⨂[F] i : J, A i) :
    lift F A g hg (ofFinset F A J x) = g J x := by
  rw [lift_def, ofFinset_def]
  rfl

/-- Precomposing `PaperLib.InfiniteTensorAlgebra.lift` with `ofFinset F A J` yields `g J`. -/
@[simp, grind =]
theorem lift_comp_ofFinset {P : Type*} [Semiring P] [Algebra F P]
    (g : ∀ J : Finset I, (⨂[F] i : J, A i) →ₐ[F] P)
    (hg : ∀ {J₁ J₂ : Finset I} (h : J₁ ⊆ J₂),
      (g J₂).comp (PaperLib.PiTensorProduct.finsetTransition F A h) = g J₁)
    (J : Finset I) :
    (lift F A g hg).comp (ofFinset F A J) = g J :=
  AlgHom.ext (lift_ofFinset F A g hg J)

/-- Extensionality for $F$-algebra homomorphisms out of `PaperLib.InfiniteTensorAlgebra F A` on
finite-subset embeddings. -/
@[ext]
theorem hom_ext {P : Type*} [Semiring P] [Algebra F P]
    {g₁ g₂ : InfiniteTensorAlgebra F A →ₐ[F] P}
    (h : ∀ J : Finset I, g₁.comp (ofFinset F A J) = g₂.comp (ofFinset F A J)) :
    g₁ = g₂ := by
  ext z
  exact induction_on (C := fun z ↦ g₁ z = g₂ z) F A z fun J x ↦ DFunLike.congr_fun (h J) x

/-- Canonical single-factor unital $F$-algebra homomorphism
`A i →ₐ[F] PaperLib.InfiniteTensorAlgebra F A`, embedding `A i` at the singleton subset `{i}`. -/
@[expose] noncomputable def single (i : I) : A i →ₐ[F] InfiniteTensorAlgebra F A :=
  let _ : Unique ({i} : Finset I) :=
    { default := ⟨i, Finset.mem_singleton_self i⟩
      uniq := fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.property) }
  (ofFinset F A {i}).comp
    (PaperLib.PiTensorProduct.uniqueAlgEquiv F (fun j : ({i} : Finset I) ↦ A j.val)).symm.toAlgHom

/-- Defining formula for `PaperLib.InfiniteTensorAlgebra.single`. -/
theorem single_def (i : I) :
    single F A i =
      let _ : Unique ({i} : Finset I) :=
        { default := ⟨i, Finset.mem_singleton_self i⟩
          uniq := fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.property) }
      (ofFinset F A {i}).comp
        (PaperLib.PiTensorProduct.uniqueAlgEquiv F
          (fun j : ({i} : Finset I) ↦ A j.val)).symm.toAlgHom :=
  rfl

/-- Pushing `PiTensorProduct.singleAlgHom` at `⟨i, hi⟩` forward along `ofFinset F A J` yields
`single F A i`. -/
theorem ofFinset_singleAlgHom [DecidableEq I] {J : Finset I} {i : I} (hi : i ∈ J) (a : A i) :
    ofFinset F A J (_root_.PiTensorProduct.singleAlgHom ⟨i, hi⟩ a) = single F A i a := by
  let _ : Unique ({i} : Finset I) :=
    { default := ⟨i, Finset.mem_singleton_self i⟩
      uniq := fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.property) }
  have hsub : ({i} : Finset I) ⊆ J := Finset.singleton_subset_iff.mpr hi
  have htrans :
      PaperLib.PiTensorProduct.finsetTransition F A hsub
          ((PaperLib.PiTensorProduct.uniqueAlgEquiv F
            (fun j : ({i} : Finset I) ↦ A j.val)).symm a) =
        _root_.PiTensorProduct.singleAlgHom ⟨i, hi⟩ a := by
    rw [PaperLib.PiTensorProduct.uniqueAlgEquiv_symm_apply,
      PaperLib.PiTensorProduct.finsetTransition_tprod, _root_.PiTensorProduct.singleAlgHom_apply]
    congr 1
    ext j
    by_cases hji : j = ⟨i, hi⟩
    · subst hji
      have hmem : (⟨i, hi⟩ : J).val ∈ ({i} : Finset I) := Finset.mem_singleton_self i
      simp [hmem, Pi.mulSingle_eq_same, eqRec_eq_cast]
    · have hj : (j : I) ∉ ({i} : Finset I) :=
        fun h' ↦ hji (Subtype.ext (Finset.mem_singleton.mp h'))
      simp [hj, Pi.mulSingle_eq_of_ne hji]
  rw [← htrans, ofFinset_finsetTransition_apply, single_def]
  rfl

/-- Composition of `ofFinset F A J` with `PiTensorProduct.singleAlgHom ⟨i, hi⟩` equals
`single F A i`. -/
@[simp, grind =]
theorem ofFinset_comp_singleAlgHom [DecidableEq I] {J : Finset I} {i : I} (hi : i ∈ J) :
    (ofFinset F A J).comp (_root_.PiTensorProduct.singleAlgHom ⟨i, hi⟩) = single F A i :=
  AlgHom.ext (ofFinset_singleAlgHom F A hi)

/-- Elements embedded from distinct factor indices `i ≠ j` commute in
`PaperLib.InfiniteTensorAlgebra F A`. -/
theorem commute_single {i j : I} (hij : i ≠ j) (a : A i) (b : A j) :
    Commute (single F A i a) (single F A j b) := by
  classical
  let J : Finset I := {i, j}
  have hi : i ∈ J := Finset.mem_insert_self i {j}
  have hj : j ∈ J := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  rw [← ofFinset_singleAlgHom F A hi a, ← ofFinset_singleAlgHom F A hj b]
  refine Commute.map ?_ (ofFinset F A J)
  rw [_root_.PiTensorProduct.singleAlgHom_apply, _root_.PiTensorProduct.singleAlgHom_apply]
  refine Commute.tprod ?_
  ext k
  by_cases hki : k = ⟨i, hi⟩
  · subst hki
    have hne : (⟨i, hi⟩ : J) ≠ ⟨j, hj⟩ := fun h' ↦ hij (congrArg Subtype.val h')
    simp [Pi.mulSingle_eq_of_ne hne]
  · by_cases hkj : k = ⟨j, hj⟩
    · subst hkj
      simp [Pi.mulSingle_eq_of_ne hki]
    · simp [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]

end Basic

section Injectivity

variable (F : Type*) {I : Type*} (A : I → Type*) [Field F]
  [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] [∀ i, Nontrivial (A i)]

/-- Over a field $F$, if every factor algebra $A_i$ is nontrivial, then each finite-subset
embedding `PaperLib.InfiniteTensorAlgebra.ofFinset F A J` is injective. -/
theorem ofFinset_injective (J : Finset I) :
    Function.Injective (ofFinset F A J) :=
  _root_.DirectLimit.mk_injective (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition F A h)
    (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition_injective F A h) J

/-- Over a field $F$, if every factor algebra $A_i$ is nontrivial, then each single-factor
embedding `PaperLib.InfiniteTensorAlgebra.single F A i` is injective. -/
theorem single_injective (i : I) :
    Function.Injective (single F A i) := by
  let _ : Unique ({i} : Finset I) :=
    { default := ⟨i, Finset.mem_singleton_self i⟩
      uniq := fun j ↦ Subtype.ext (Finset.mem_singleton.mp j.property) }
  rw [single_def]
  exact (ofFinset_injective F A {i}).comp
    (PaperLib.PiTensorProduct.uniqueAlgEquiv F
      (fun j : ({i} : Finset I) ↦ A j.val)).symm.injective

end Injectivity

end PaperLib.InfiniteTensorAlgebra

section MatrixPiTensor

namespace PaperLib.Matrix

open _root_.Matrix

private noncomputable def piTensorAlgEquivIsEmpty (R : Type*) {J : Type*} [Fintype J]
    [IsEmpty J] [CommSemiring R] (n : J → ℕ) :
    (⨂[R] j : J, Matrix (Fin (n j)) (Fin (n j)) R) ≃ₐ[R]
      Matrix (Fin (∏ j : J, n j)) (Fin (∏ j : J, n j)) R :=
  ((_root_.PiTensorProduct.isEmptyAlgEquiv J
    (fun j : J ↦ Matrix (Fin (n j)) (Fin (n j)) R)).trans
    (_root_.Matrix.finOneAlgEquiv R R)).trans
    (_root_.Matrix.reindexAlgEquiv R R (finCongr (Fintype.prod_empty (f := n)).symm))

private noncomputable def piTensorAlgEquivOption (R : Type*) {J' : Type*} [Fintype J']
    [CommSemiring R]
    (ih : ∀ m : J' → ℕ,
      (⨂[R] j : J', Matrix (Fin (m j)) (Fin (m j)) R) ≃ₐ[R]
        Matrix (Fin (∏ j : J', m j)) (Fin (∏ j : J', m j)) R)
    (n : Option J' → ℕ) :
    (⨂[R] j : Option J', Matrix (Fin (n j)) (Fin (n j)) R) ≃ₐ[R]
      Matrix (Fin (∏ j : Option J', n j)) (Fin (∏ j : Option J', n j)) R :=
  (((_root_.PiTensorProduct.optionAlgEquiv
    (fun j : Option J' ↦ Matrix (Fin (n j)) (Fin (n j)) R)).trans
    (Algebra.TensorProduct.congr (ih (fun j ↦ n (some j))) AlgEquiv.refl)).trans
    (_root_.Matrix.kroneckerFinAlgEquiv (∏ j : J', n (some j)) (n none) R)).trans
    (_root_.Matrix.reindexAlgEquiv R R
      (finCongr ((Nat.mul_comm _ _).trans (Fintype.prod_option n).symm)))

private noncomputable def piTensorAlgEquivOfEquiv (R : Type*) {J₁ J₂ : Type*} [Fintype J₁]
    [Fintype J₂] [CommSemiring R] (e : J₁ ≃ J₂)
    (ih : ∀ m : J₁ → ℕ,
      (⨂[R] j : J₁, Matrix (Fin (m j)) (Fin (m j)) R) ≃ₐ[R]
        Matrix (Fin (∏ j : J₁, m j)) (Fin (∏ j : J₁, m j)) R)
    (n : J₂ → ℕ) :
    (⨂[R] j : J₂, Matrix (Fin (n j)) (Fin (n j)) R) ≃ₐ[R]
      Matrix (Fin (∏ j : J₂, n j)) (Fin (∏ j : J₂, n j)) R :=
  let eFactors :
      (⨂[R] j : J₁, Matrix (Fin (n (e j))) (Fin (n (e j))) R) ≃ₐ[R]
        (⨂[R] j : J₂, Matrix (Fin (n j)) (Fin (n j)) R) :=
    (_root_.PiTensorProduct.reindexAlgEquiv
      (fun j : J₁ ↦ Matrix (Fin (n (e j))) (Fin (n (e j))) R) e).trans
      (_root_.PiTensorProduct.congrAlgEquiv fun j : J₂ ↦
        _root_.Matrix.reindexAlgEquiv R R (finCongr (congrArg n (e.apply_symm_apply j))))
  (eFactors.symm.trans (ih (fun j ↦ n (e j)))).trans
    (_root_.Matrix.reindexAlgEquiv R R
      (finCongr (Fintype.prod_equiv e (fun j ↦ n (e j)) n fun _ ↦ rfl)))

private noncomputable def piTensorAlgEquivFin (R : Type*) [CommSemiring R] :
    ∀ (k : ℕ) (m : Fin k → ℕ),
      (⨂[R] j : Fin k, Matrix (Fin (m j)) (Fin (m j)) R) ≃ₐ[R]
        Matrix (Fin (∏ j : Fin k, m j)) (Fin (∏ j : Fin k, m j)) R
  | 0, m => piTensorAlgEquivIsEmpty R m
  | k + 1, m =>
    piTensorAlgEquivOfEquiv R finSuccEquivLast.symm
      (piTensorAlgEquivOption R (piTensorAlgEquivFin R k)) m

/-- Canonical $F$-algebra equivalence identifying a finite indexed tensor product of matrix
algebras $\bigotimes_{j \in J} M_{n_j}(F)$ with $M_{\prod_{j \in J} n_j}(F)$ via iterated
Kronecker products. -/
noncomputable def piTensorAlgEquiv (F : Type*) {J : Type*} [Fintype J]
    [CommSemiring F] (n : J → ℕ) :
    (⨂[F] j : J, Matrix (Fin (n j)) (Fin (n j)) F) ≃ₐ[F]
      Matrix (Fin (∏ j : J, n j)) (Fin (∏ j : J, n j)) F :=
  piTensorAlgEquivOfEquiv F (Fintype.equivFin J).symm
    (piTensorAlgEquivFin F (Fintype.card J)) n

end PaperLib.Matrix

end MatrixPiTensor

section LocalMatrixProperty

namespace PaperLib.InfiniteTensorAlgebra

private instance instNontrivialMatrixPNat (F : Type*) [Field F] (k : ℕ+) :
    Nontrivial (Matrix (Fin k) (Fin k) F) := by
  have : Nonempty (Fin k) := ⟨⟨0, k.pos⟩⟩
  infer_instance

/-- For any finite subset `J : Finset I` and positive matrix sizes `n : I → ℕ+`, the image of
`ofFinset F _ J` in `PaperLib.InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F)`
is a unital $F$-subalgebra isomorphic to $M_{\prod_{i \in J} n_i}(F)$. -/
theorem exists_matrixSubalgebra_prod_finset (F : Type*) [Field F] {I : Type*} (n : I → ℕ+)
    (J : Finset I) :
    ∃ B : Subalgebra F (InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F)),
      Nonempty (B ≃ₐ[F] Matrix (Fin (∏ i ∈ J, (n i : ℕ))) (Fin (∏ i ∈ J, (n i : ℕ))) F) := by
  classical
  let M : I → Type _ := fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F
  have : ∀ i : I, Nontrivial (M i) := fun i ↦ instNontrivialMatrixPNat F (n i)
  let φ := ofFinset F M J
  have hφ_inj : Function.Injective φ := ofFinset_injective F M J
  let eRange : (⨂[F] j : J, M j.val) ≃ₐ[F] φ.range :=
    AlgEquiv.ofInjective φ hφ_inj
  let eMat : (⨂[F] j : J, M j.val) ≃ₐ[F]
      Matrix (Fin (∏ i ∈ J, (n i : ℕ))) (Fin (∏ i ∈ J, (n i : ℕ))) F :=
    (PaperLib.Matrix.piTensorAlgEquiv F (fun j : J ↦ (n j.val : ℕ))).trans
      (_root_.Matrix.reindexAlgEquiv F F
        (finCongr (Finset.prod_coe_sort J (fun i ↦ (n i : ℕ)))))
  exact ⟨φ.range, ⟨eRange.symm.trans eMat⟩⟩

/-- Local matrix-algebra property: every finite subset `S` of
`PaperLib.InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F)`
($n_i \in \mathbb{N}_+$) is contained in a unital $F$-subalgebra isomorphic to
$M_{\prod_{i \in J} n_i}(F)$ for some finite subset `J : Finset I`. -/
theorem exists_matrixSubalgebra_of_finset (F : Type*) [Field F] {I : Type*} (n : I → ℕ+)
    (S : Finset (InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F))) :
    ∃ (J : Finset I)
      (B : Subalgebra F (InfiniteTensorAlgebra F (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F))),
      (∀ x ∈ S, x ∈ B) ∧
        Nonempty (B ≃ₐ[F] Matrix (Fin (∏ i ∈ J, (n i : ℕ))) (Fin (∏ i ∈ J, (n i : ℕ))) F) := by
  classical
  let M : I → Type _ := fun i ↦ Matrix (Fin (n i)) (Fin (n i)) F
  have : ∀ i : I, Nontrivial (M i) := fun i ↦ instNontrivialMatrixPNat F (n i)
  obtain ⟨J, hJ⟩ := exists_mem_range_ofFinset F M S
  let φ := ofFinset F M J
  have hφ_inj : Function.Injective φ := ofFinset_injective F M J
  let eRange : (⨂[F] j : J, M j.val) ≃ₐ[F] φ.range :=
    AlgEquiv.ofInjective φ hφ_inj
  let eMat : (⨂[F] j : J, M j.val) ≃ₐ[F]
      Matrix (Fin (∏ i ∈ J, (n i : ℕ))) (Fin (∏ i ∈ J, (n i : ℕ))) F :=
    (PaperLib.Matrix.piTensorAlgEquiv F (fun j : J ↦ (n j.val : ℕ))).trans
      (_root_.Matrix.reindexAlgEquiv F F
        (finCongr (Finset.prod_coe_sort J (fun i ↦ (n i : ℕ)))))
  exact ⟨J, φ.range, hJ, ⟨eRange.symm.trans eMat⟩⟩

/-- Non-vacuity witness: the infinite tensor product $\bigotimes_{k \in \mathbb{N}} M_2(F)$
is noncommutative over any field $F$. -/
theorem exists_noncommutative_subalgebra_of_two_by_two (F : Type*) [Field F] :
    ∃ x y : InfiniteTensorAlgebra F (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) F), x * y ≠ y * x := by
  let M := fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) F
  have : ∀ k : ℕ, Nontrivial (M k) := fun _ ↦ inferInstance
  let e01 : Matrix (Fin 2) (Fin 2) F := _root_.Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) F := _root_.Matrix.single 1 0 1
  refine ⟨single F M 0 e01, single F M 0 e10, fun h ↦ ?_⟩
  rw [← map_mul, ← map_mul] at h
  have hm : e01 * e10 = e10 * e01 := single_injective F M 0 h
  have h00 := congrFun (congrFun hm 0) 0
  simp [e01, e10, _root_.Matrix.mul_apply] at h00

end PaperLib.InfiniteTensorAlgebra

end LocalMatrixProperty
