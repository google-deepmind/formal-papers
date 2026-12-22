module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Symmetric-Tensor Primitive Embeddings in Bialgebras over Characteristic Zero

This module develops the primitive submodule and counit-kernel projection of a bialgebra, pure
iterated tensors and iterated dual functionals on `InfinitesimalBialgebra.IteratedTensor`, the
iterated reduced coproduct and its tensor-shuffle formula on products of primitive elements, the
symmetrization linear map `Bialgebra.symmPrimMap` (and algebra homomorphism
`Bialgebra.symmPrimAlgHom` for pairwise commuting generators), unconditional injectivity of
`symmPrimMap` and surjectivity of its dual map for linearly independent primitive families over
fields of characteristic zero, together with positive and sharpness witnesses.

## Main declarations

- `Bialgebra.primitiveSubmodule`, `Bialgebra.counitKerProj`: primitive submodule
  $\mathrm{Prim}(H)$ and counit-kernel idempotent projection $\pi = \mathrm{id}_H - \eta \circ
  \varepsilon$.
- `Bialgebra.pureIteratedTensor`, `Bialgebra.iteratedTensorFunctional`,
  `Bialgebra.reducedIteratedComul`: pure $(r+1)$-fold tensors, evaluation of tuples of linear
  functionals, and iterated reduced coproduct $\bar{\Delta}^{(r)} = \pi^{\otimes (r+1)} \circ
  \Delta^{(r)}$.
- `Bialgebra.iteratedComul_listOfFn_prod`,
  `Bialgebra.reducedIteratedComul_listOfFn_prod_eq_zero`,
  `Bialgebra.reducedIteratedComul_listOfFn_prod_eq_sum_perm`: slot-partition formula, vanishing
  below degree $r + 1$, and permutation shuffle sum in degree $r + 1$.
- `Bialgebra.symmListProd`, `Bialgebra.symmMultisetProd`, `Bialgebra.symmPrimMap`,
  `Bialgebra.symmPrimAlgHom`: symmetrized monomial map $K[X_i : i \in \iota] \to_K H$ and its
  algebra-homomorphism refinement for pairwise commuting families.
- `Bialgebra.injective_symmPrimMap`, `Bialgebra.surjective_dual_symmPrimMap`,
  `Bialgebra.injective_symmPrimAlgHom`, `Bialgebra.injective_aeval_of_isPrimitiveElem`:
  unconditional injectivity and dual surjectivity over fields of characteristic zero.
-/

@[expose] public section

open scoped TensorProduct

namespace Bialgebra

/-! ### 1. Primitive Submodule and Counit Kernel Projection -/

section PrimitiveSubmodule

variable (K H : Type*) [CommSemiring K] [Semiring H] [Bialgebra K H]

/-- The $K$-submodule $\mathrm{Prim}(H)$ of primitive elements of a $K$-bialgebra $H$, realized as
the $(1, 1)$-skew-primitive submodule `Coalgebra.skewPrimitive K 1 1`. -/
def primitiveSubmodule : Submodule K H := Coalgebra.skewPrimitive K (1 : H) (1 : H)

/-- Definitional unfolding of `Bialgebra.primitiveSubmodule`. -/
theorem primitiveSubmodule_def :
    primitiveSubmodule K H = Coalgebra.skewPrimitive K (1 : H) (1 : H) := rfl

variable {K H}

/-- Membership in `Bialgebra.primitiveSubmodule` is equivalent to `Bialgebra.IsPrimitiveElem`. -/
@[simp, grind =] theorem mem_primitiveSubmodule_iff (x : H) :
    x ∈ primitiveSubmodule K H ↔ IsPrimitiveElem K x := Iff.rfl

end PrimitiveSubmodule

section CounitKerProj

variable {K H : Type*} [CommRing K] [Ring H] [Bialgebra K H]

variable (K H) in
/-- The counit-kernel projection $\pi = \mathrm{id}_H - \eta \circ \varepsilon : H \to_K H$
of a $K$-bialgebra $H$. -/
def counitKerProj : H →ₗ[K] H := LinearMap.id - Algebra.linearMap K H ∘ₗ Coalgebra.counit

variable (K H) in
/-- Definitional unfolding of `Bialgebra.counitKerProj`. -/
theorem counitKerProj_def :
    counitKerProj K H = LinearMap.id - Algebra.linearMap K H ∘ₗ Coalgebra.counit := rfl

/-- Pointwise evaluation of `Bialgebra.counitKerProj`. -/
@[grind =] theorem counitKerProj_apply (x : H) :
    counitKerProj K H x = x - algebraMap K H (Coalgebra.counit (R := K) x) := rfl

/-- The counit-kernel projection annihilates $1_H$. -/
@[simp, grind =] theorem counitKerProj_one : counitKerProj K H 1 = 0 := by
  simp [counitKerProj_apply]

@[simp] theorem counitKerProj_algebraMap (c : K) :
    counitKerProj K H (algebraMap K H c) = 0 := by simp [counitKerProj_apply]

/-- Any element in the counit kernel is fixed by `Bialgebra.counitKerProj`. -/
theorem counitKerProj_of_counit_eq_zero {x : H} (hx : Coalgebra.counit (R := K) x = 0) :
    counitKerProj K H x = x := by simp [counitKerProj_apply, hx]

/-- Every primitive element is fixed by `Bialgebra.counitKerProj`. -/
theorem IsPrimitiveElem.counitKerProj_eq {v : H} (hv : IsPrimitiveElem K v) :
    counitKerProj K H v = v := counitKerProj_of_counit_eq_zero hv.counit_eq_zero

/-- The image of `Bialgebra.counitKerProj` lies in $\ker(\varepsilon)$. -/
@[simp] theorem counit_counitKerProj (x : H) :
    Coalgebra.counit (R := K) (counitKerProj K H x) = 0 := by simp [counitKerProj_apply]

/-- `Bialgebra.counitKerProj` is an idempotent $K$-linear endomorphism of $H$. -/
theorem counitKerProj_comp_counitKerProj :
    counitKerProj K H ∘ₗ counitKerProj K H = counitKerProj K H :=
  LinearMap.ext fun _ ↦ by simp [counitKerProj_apply]

@[simp] theorem counitKerProj_idem (x : H) :
    counitKerProj K H (counitKerProj K H x) = counitKerProj K H x := by
  simp [counitKerProj_apply]

end CounitKerProj

/-! ### 2. Pure Iterated Tensors, Functionals, and Reduced Iterated Coproduct -/

section PureIteratedTensor

variable {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

variable (K M) in
/-- Left-associated pure $(r+1)$-fold tensor $f(0) \otimes \cdots \otimes f(r)$ in
`InfinitesimalBialgebra.IteratedTensor K M r`. -/
def pureIteratedTensor : ∀ r : ℕ, (Fin (r + 1) → M) → InfinitesimalBialgebra.IteratedTensor K M r
  | 0, f => f 0
  | r + 1, f => pureIteratedTensor r (fun k ↦ f k.castSucc) ⊗ₜ[K] f (Fin.last (r + 1))

@[simp, grind =] theorem pureIteratedTensor_zero (f : Fin 1 → M) :
    pureIteratedTensor K M 0 f = f 0 := rfl

@[simp, grind =] theorem pureIteratedTensor_succ (r : ℕ) (f : Fin (r + 2) → M) :
    pureIteratedTensor K M (r + 1) f =
      pureIteratedTensor K M r (fun k ↦ f k.castSucc) ⊗ₜ[K] f (Fin.last (r + 1)) := rfl

/-- If any factor of a pure iterated tensor vanishes, then the pure iterated tensor is zero. -/
theorem pureIteratedTensor_eq_zero_of_exists :
    ∀ {r : ℕ} {f : Fin (r + 1) → M}, (∃ j : Fin (r + 1), f j = 0) →
      pureIteratedTensor K M r f = 0
  | 0, _, ⟨j, hj⟩ => by rw [Fin.eq_zero j] at hj; exact hj
  | r + 1, _, ⟨j, hj⟩ => Fin.lastCases
      (fun hlast ↦ by rw [pureIteratedTensor_succ, hlast, TensorProduct.tmul_zero])
      (fun k hk ↦ by
        rw [pureIteratedTensor_succ, pureIteratedTensor_eq_zero_of_exists (r := r) ⟨k, hk⟩,
          TensorProduct.zero_tmul]) j hj

@[simp] theorem iteratedTensorMap_pureIteratedTensor (g : M →ₗ[K] N) :
    ∀ (r : ℕ) (f : Fin (r + 1) → M),
      InfinitesimalBialgebra.iteratedTensorMap g r (pureIteratedTensor K M r f) =
        pureIteratedTensor K N r (fun k ↦ g (f k))
  | 0, _ => rfl
  | r + 1, f => by
    rw [InfinitesimalBialgebra.iteratedTensorMap_succ, pureIteratedTensor_succ,
      TensorProduct.map_tmul, iteratedTensorMap_pureIteratedTensor g r, pureIteratedTensor_succ]

variable (K M) in
/-- Given an $(r+1)$-tuple of $K$-linear functionals $\varphi_0, \dots, \varphi_r : M \to_K K$, the
induced $K$-linear functional $\varphi_0 \otimes \cdots \otimes \varphi_r$ on
`InfinitesimalBialgebra.IteratedTensor K M r`. -/
def iteratedTensorFunctional :
    ∀ r : ℕ, (Fin (r + 1) → M →ₗ[K] K) → InfinitesimalBialgebra.IteratedTensor K M r →ₗ[K] K
  | 0, φ => φ 0
  | r + 1, φ =>
    LinearMap.mul' K K ∘ₗ
      TensorProduct.map (iteratedTensorFunctional r (fun k ↦ φ k.castSucc)) (φ (Fin.last (r + 1)))

@[simp, grind =] theorem iteratedTensorFunctional_zero (φ : Fin 1 → M →ₗ[K] K) :
    iteratedTensorFunctional K M 0 φ = φ 0 := rfl

@[simp, grind =] theorem iteratedTensorFunctional_succ (r : ℕ) (φ : Fin (r + 2) → M →ₗ[K] K) :
    iteratedTensorFunctional K M (r + 1) φ =
      LinearMap.mul' K K ∘ₗ
        TensorProduct.map (iteratedTensorFunctional K M r (fun k ↦ φ k.castSucc))
          (φ (Fin.last (r + 1))) := rfl

@[simp] theorem iteratedTensorFunctional_pureIteratedTensor :
    ∀ (r : ℕ) (φ : Fin (r + 1) → M →ₗ[K] K) (f : Fin (r + 1) → M),
      iteratedTensorFunctional K M r φ (pureIteratedTensor K M r f) =
        ∏ k : Fin (r + 1), φ k (f k)
  | 0, _, _ => by simp
  | r + 1, φ, f => by
    rw [iteratedTensorFunctional_succ, LinearMap.comp_apply, pureIteratedTensor_succ,
      TensorProduct.map_tmul, LinearMap.mul'_apply, iteratedTensorFunctional_pureIteratedTensor r]
    exact (Fin.prod_univ_castSucc (fun k : Fin (r + 2) ↦ φ k (f k))).symm

end PureIteratedTensor

section ReducedIteratedComul

variable {K H : Type*} [CommRing K] [Ring H] [Bialgebra K H]

variable (K H) in
private def mulLeftSlot :
    ∀ r : ℕ, Fin (r + 1) → H →
      InfinitesimalBialgebra.IteratedTensor K H r →ₗ[K] InfinitesimalBialgebra.IteratedTensor K H r
  | 0, _, v => LinearMap.mulLeft K v
  | r + 1, j, v =>
    Fin.lastCases ((LinearMap.mulLeft K v).lTensor (InfinitesimalBialgebra.IteratedTensor K H r))
      (fun k ↦ (mulLeftSlot r k v).rTensor H) j

private lemma mulLeftSlot_pureIteratedTensor :
    ∀ (r : ℕ) (j : Fin (r + 1)) (v : H) (f : Fin (r + 1) → H),
      mulLeftSlot K H r j v (pureIteratedTensor K H r f) =
        pureIteratedTensor K H r (Function.update f j (v * f j))
  | 0, j, v, f => by obtain rfl : j = 0 := Fin.eq_zero j; simp [mulLeftSlot]
  | r + 1, j, v, f => Fin.lastCases (by
      dsimp only [mulLeftSlot]
      rw [Fin.lastCases_last, pureIteratedTensor_succ, pureIteratedTensor_succ,
        LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Function.update_self]
      congr 1; exact congrArg (pureIteratedTensor K H r)
        (funext fun k ↦ (Function.update_of_ne (Fin.castSucc_ne_last k) _ _).symm))
    (fun k ↦ by
      dsimp only [mulLeftSlot]
      rw [Fin.lastCases_castSucc, pureIteratedTensor_succ, pureIteratedTensor_succ,
        LinearMap.rTensor_tmul, mulLeftSlot_pureIteratedTensor r k v,
        Function.update_of_ne (Fin.castSucc_ne_last k).symm]
      congr 1; refine congrArg (pureIteratedTensor K H r) (funext fun i ↦ ?_)
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik,
          Function.update_of_ne (fun h ↦ hik (Fin.castSucc_injective _ h))]) j

private lemma comul_mul_of_isPrimitiveElem {v : H} (hv : IsPrimitiveElem K v) (x : H) :
    Coalgebra.comul (R := K) (v * x) =
      (LinearMap.mulLeft K v).lTensor H (Coalgebra.comul (R := K) x) +
        (LinearMap.mulLeft K v).rTensor H (Coalgebra.comul (R := K) x) := by
  rw [Bialgebra.comul_mul, hv.comul_eq_tmul_add_tmul, add_mul]
  congr 1 <;> refine TensorProduct.inductionOn (Coalgebra.comul (R := K) x)
    (fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
    (fun _ _ hu hw ↦ by rw [mul_add, map_add, hu, hw])

private lemma rTensor_sum {ι' M : Type*} [AddCommGroup M] [Module K M] (s : Finset ι')
    (f : ι' → H →ₗ[K] M) :
    (∑ k ∈ s, f k).rTensor H = ∑ k ∈ s, (f k).rTensor H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, LinearMap.rTensor_add, ih, Finset.sum_insert ha]

private lemma iteratedComul_mul_of_isPrimitiveElem {v : H} (hv : IsPrimitiveElem K v) :
    ∀ (r : ℕ) (x : H),
      InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r (v * x) =
        ∑ j : Fin (r + 1),
          mulLeftSlot K H r j v
            (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r x)
  | 0, _ => by simp [mulLeftSlot]
  | r + 1, x => by
    rw [InfinitesimalBialgebra.iteratedComul_succ, LinearMap.comp_apply,
      comul_mul_of_isPrimitiveElem hv x, map_add]
    have hswap :
        (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r).rTensor H ∘ₗ
            (LinearMap.mulLeft K v).lTensor H =
          (LinearMap.mulLeft K v).lTensor (InfinitesimalBialgebra.IteratedTensor K H r) ∘ₗ
            (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r).rTensor
              H := TensorProduct.ext' fun _ _ ↦ rfl
    have hL :
        (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r).rTensor H
            ((LinearMap.mulLeft K v).lTensor H (Coalgebra.comul (R := K) x)) =
          mulLeftSlot K H (r + 1) (Fin.last (r + 1)) v
            (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) (r + 1) x) :=
      by
      dsimp only [mulLeftSlot]
      rw [Fin.lastCases_last, InfinitesimalBialgebra.iteratedComul_succ, LinearMap.comp_apply]
      exact LinearMap.congr_fun hswap (Coalgebra.comul (R := K) x)
    have hRcomp :
        InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r ∘ₗ
            LinearMap.mulLeft K v =
          ∑ k : Fin (r + 1),
            mulLeftSlot K H r k v ∘ₗ
              InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r := by
      ext y; simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply]
      exact iteratedComul_mul_of_isPrimitiveElem hv r y
    have hR :
        (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r).rTensor H
            ((LinearMap.mulLeft K v).rTensor H (Coalgebra.comul (R := K) x)) =
          ∑ k : Fin (r + 1),
            mulLeftSlot K H (r + 1) k.castSucc v
              (InfinitesimalBialgebra.iteratedComul
                (Coalgebra.comul (R := K) (A := H)) (r + 1) x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hRcomp, rTensor_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mulLeftSlot, LinearMap.rTensor_comp]
    rw [hL, hR]
    exact (add_comm _ _).trans (Fin.sum_univ_castSucc (fun j : Fin (r + 2) ↦
      mulLeftSlot K H (r + 1) j v
        (InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) (r + 1) x))).symm

/-- The iterated coproduct of $1_H$ is the pure iterated tensor $1 \otimes \cdots \otimes 1$. -/
theorem iteratedComul_one :
    ∀ r : ℕ,
      InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r 1 =
        pureIteratedTensor K H r (fun _ ↦ 1)
  | 0 => rfl
  | r + 1 => by
    rw [InfinitesimalBialgebra.iteratedComul_succ, LinearMap.comp_apply, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, iteratedComul_one r,
      pureIteratedTensor_succ]

private lemma filter_finRange_succ_eq_map {m r : ℕ} (j₀ j : Fin (r + 1))
    (c' : Fin m → Fin (r + 1)) (u : Fin (m + 1) → H) :
    (((List.finRange (m + 1)).filter
        (fun i ↦ decide (Fin.cons (α := fun _ ↦ Fin (r + 1)) j₀ c' i = j))).map u).prod =
      Function.update
        (fun l : Fin (r + 1) ↦
          (((List.finRange m).filter (fun i ↦ decide (c' i = l))).map (u ∘ Fin.succ)).prod)
        j₀
        (u 0 * (((List.finRange m).filter (fun i ↦ decide (c' i = j₀))).map (u ∘ Fin.succ)).prod)
        j := by
  rw [List.finRange_succ, List.filter_cons, Fin.cons_zero]
  have htail :
      ((List.map Fin.succ (List.finRange m)).filter
          (fun i ↦ decide (Fin.cons (α := fun _ ↦ Fin (r + 1)) j₀ c' i = j))).map u =
        ((List.finRange m).filter (fun i ↦ decide (c' i = j))).map (u ∘ Fin.succ) := by
    rw [List.filter_map, List.map_map]; congr 1
  by_cases hj : j = j₀
  · subst hj; simp [htail]
  · simp [show j₀ ≠ j from fun h ↦ hj h.symm, hj, htail]

/-- Exact slot-partition expansion of the iterated coproduct on a product of $m$ primitive
elements in a $K$-bialgebra $H$. -/
theorem iteratedComul_listOfFn_prod :
    ∀ {m : ℕ} (r : ℕ) {u : Fin m → H}, (∀ i, IsPrimitiveElem K (u i)) →
      InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r
          (List.ofFn u).prod =
        ∑ c : Fin m → Fin (r + 1),
          pureIteratedTensor K H r
            (fun j ↦ (((List.finRange m).filter (fun i ↦ decide (c i = j))).map u).prod)
  | 0, r, _, _ => by simp [iteratedComul_one]
  | m + 1, r, u, hu => by
    rw [List.ofFn_succ, List.prod_cons, iteratedComul_mul_of_isPrimitiveElem (hu 0) r,
      iteratedComul_listOfFn_prod r (fun i ↦ hu i.succ)]
    simp_rw [map_sum, mulLeftSlot_pureIteratedTensor]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin (r + 1))) _ _ fun p ↦ ?_
    rcases p with ⟨j₀, c'⟩
    exact congrArg (pureIteratedTensor K H r)
      (funext fun j ↦ (filter_finRange_succ_eq_map j₀ j c' u).symm)

variable (K H) in
/-- The iterated reduced coproduct
$\bar{\Delta}^{(r)} = \pi^{\otimes (r+1)} \circ \Delta^{(r)} : H \to_K H^{\otimes (r+1)}$ of a
$K$-bialgebra $H$, where $\pi = \mathrm{id}_H - \eta \circ \varepsilon$. -/
def reducedIteratedComul (r : ℕ) : H →ₗ[K] InfinitesimalBialgebra.IteratedTensor K H r :=
  InfinitesimalBialgebra.iteratedTensorMap (counitKerProj K H) r ∘ₗ
    InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r

variable (K H) in
/-- Definitional unfolding of `Bialgebra.reducedIteratedComul`. -/
theorem reducedIteratedComul_def (r : ℕ) :
    reducedIteratedComul K H r =
      InfinitesimalBialgebra.iteratedTensorMap (counitKerProj K H) r ∘ₗ
        InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := K) (A := H)) r := rfl

@[simp] theorem reducedIteratedComul_zero : reducedIteratedComul K H 0 = counitKerProj K H := rfl

@[simp] theorem reducedIteratedComul_one (r : ℕ) : reducedIteratedComul K H r 1 = 0 := by
  rw [reducedIteratedComul_def, LinearMap.comp_apply, iteratedComul_one,
    iteratedTensorMap_pureIteratedTensor]
  exact pureIteratedTensor_eq_zero_of_exists ⟨0, by simp⟩

private lemma pureIteratedTensor_filter_eq_zero_of_not_surj {m r : ℕ} {u : Fin m → H}
    {c : Fin m → Fin (r + 1)} (hns : ¬ Function.Surjective c) :
    pureIteratedTensor K H r (fun j ↦ counitKerProj K H
      ((((List.finRange m).filter (fun i ↦ decide (c i = j))).map u).prod)) = 0 := by
  unfold Function.Surjective at hns; push Not at hns
  rcases hns with ⟨j, hj⟩
  refine pureIteratedTensor_eq_zero_of_exists ⟨j, ?_⟩
  have hnil : (List.finRange m).filter (fun i ↦ decide (c i = j)) = [] :=
    List.filter_eq_nil_iff.2 fun i _ ↦ by simp [hj i]
  rw [hnil, List.map_nil, List.prod_nil, counitKerProj_one]

private lemma filter_finRange_perm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (List.finRange n).filter (fun i ↦ decide (σ.symm i = j)) = [σ j] := by
  have hnd := (List.nodup_finRange n).filter (fun i ↦ decide (σ.symm i = j))
  have hmem : ∀ i : Fin n,
      i ∈ (List.finRange n).filter (fun i ↦ decide (σ.symm i = j)) ↔ i = σ j := fun i ↦ by
    simp [Equiv.symm_apply_eq]
  cases hl : (List.finRange n).filter (fun i ↦ decide (σ.symm i = j)) with
  | nil => exact (List.not_mem_nil (hl ▸ (hmem (σ j)).2 rfl)).elim
  | cons a t =>
    obtain rfl : a = σ j := (hmem a).1 (by simp [hl])
    cases t with
    | nil => rfl
    | cons b _ =>
      obtain rfl : b = σ j := (hmem b).1 (by simp [hl])
      exact ((List.nodup_cons.1 (hl ▸ hnd)).1 (by simp)).elim

/-- **Vanishing below degree $r + 1$**: for any $m < r + 1$ primitive elements $u_0, \dots, u_{m-1}$
in a $K$-bialgebra $H$, the iterated reduced coproduct $\bar{\Delta}^{(r)}(u_0 \cdots u_{m-1})$
vanishes. -/
theorem reducedIteratedComul_listOfFn_prod_eq_zero {m r : ℕ} {u : Fin m → H}
    (hu : ∀ i, IsPrimitiveElem K (u i)) (hmr : m < r + 1) :
    reducedIteratedComul K H r (List.ofFn u).prod = 0 := by
  rw [reducedIteratedComul_def, LinearMap.comp_apply, iteratedComul_listOfFn_prod r hu, map_sum]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [iteratedTensorMap_pureIteratedTensor]
  exact pureIteratedTensor_filter_eq_zero_of_not_surj fun hsurj ↦ by
    have hle := Fintype.card_le_of_surjective c hsurj
    simp only [Fintype.card_fin] at hle; omega

/-- **Tensor-shuffle formula in degree $r + 1$**: for any $r + 1$ primitive elements
$u_0, \dots, u_r$ in a $K$-bialgebra $H$,
$\bar{\Delta}^{(r)}(u_0 \cdots u_r) = \sum_{\sigma \in S_{r+1}} u_{\sigma(0)} \otimes \cdots
\otimes u_{\sigma(r)}$. -/
theorem reducedIteratedComul_listOfFn_prod_eq_sum_perm {r : ℕ} {u : Fin (r + 1) → H}
    (hu : ∀ i, IsPrimitiveElem K (u i)) :
    reducedIteratedComul K H r (List.ofFn u).prod =
      ∑ σ : Equiv.Perm (Fin (r + 1)), pureIteratedTensor K H r (fun k ↦ u (σ k)) := by
  classical
  rw [reducedIteratedComul_def, LinearMap.comp_apply, iteratedComul_listOfFn_prod r hu, map_sum]
  simp_rw [iteratedTensorMap_pureIteratedTensor]
  let f : (Fin (r + 1) → Fin (r + 1)) → InfinitesimalBialgebra.IteratedTensor K H r :=
    fun c ↦ pureIteratedTensor K H r
      (fun j ↦ counitKerProj K H
        ((((List.finRange (r + 1)).filter (fun i ↦ decide (c i = j))).map u).prod))
  change ∑ c : Fin (r + 1) → Fin (r + 1), f c = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Function.Bijective))]
  · refine Finset.sum_bij (fun c hc ↦ (Equiv.ofBijective c (Finset.mem_filter.1 hc).2).symm)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg DFunLike.coe (Equiv.symm_bijective.injective h))
      (fun σ _ ↦ ⟨⇑σ.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.symm.bijective⟩,
        Equiv.ext fun k ↦ (Equiv.symm_apply_eq _).2 (by simp [Equiv.ofBijective])⟩)
      fun c hc ↦ ?_
    set σ : Equiv.Perm (Fin (r + 1)) := (Equiv.ofBijective c (Finset.mem_filter.1 hc).2).symm
    have hc_eq : c = ⇑σ.symm := by ext i; simp [σ]
    refine congrArg (pureIteratedTensor K H r) (funext fun j ↦ ?_)
    rw [hc_eq, filter_finRange_perm_symm σ j, List.map_singleton, List.prod_singleton,
      (hu (σ j)).counitKerProj_eq]
  · intro c _ hnotBij
    exact pureIteratedTensor_filter_eq_zero_of_not_surj fun hsurj ↦
      hnotBij (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finite.injective_iff_surjective.2 hsurj, hsurj⟩)

end ReducedIteratedComul

/-! ### 3. Symmetrization Map, Injectivity, and Dual Surjectivity over Characteristic Zero -/

section SymmPrimMapDefs

variable {K H ι : Type*} [Field K] [Ring H] [Algebra K H]

variable (K) in
/-- Symmetrized noncommutative product
$\frac{1}{n!} \sum_{\sigma \in S_n} v_{l_{\sigma(0)}} \cdots v_{l_{\sigma(n-1)}}$ attached to a
list $l$ of indices. -/
noncomputable def symmListProd (v : ι → H) (l : List ι) : H :=
  ((l.length.factorial : K)⁻¹) •
    ∑ σ : Equiv.Perm (Fin l.length), (List.ofFn (fun k : Fin l.length ↦ v l[σ k])).prod

variable (K) in
/-- Definitional unfolding of `Bialgebra.symmListProd`. -/
theorem symmListProd_def (v : ι → H) (l : List ι) :
    symmListProd K v l = ((l.length.factorial : K)⁻¹) •
      ∑ σ : Equiv.Perm (Fin l.length), (List.ofFn (fun k : Fin l.length ↦ v l[σ k])).prod := rfl

@[simp] theorem symmListProd_nil (v : ι → H) : symmListProd K v [] = 1 := by
  simp [symmListProd_def]

@[simp] theorem symmListProd_singleton (v : ι → H) (i : ι) :
    symmListProd K v [i] = v i := by simp [symmListProd_def]

private lemma exists_equiv_of_list_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ k : Fin l₁.length, l₂[e k] = l₁[k]
  | _, _, List.Perm.nil => ⟨Equiv.refl _, fun k ↦ k.elim0⟩
  | _ :: _, _ :: _, List.Perm.cons _ h => by
    rcases exists_equiv_of_list_perm h with ⟨e, he⟩
    exact ⟨{
      toFun := Fin.cases 0 (fun i ↦ (e i).succ)
      invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
      left_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k
      right_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k },
      fun k ↦ Fin.cases (by simp) (fun i ↦ by simpa using he i) k⟩
  | _ :: _ :: l, _ :: _ :: _, List.Perm.swap _ _ _ =>
    ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun k ↦
      Fin.cases (by simp) (Fin.cases (by simp) fun i ↦ by
        have h0 : i.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
        have h1 : i.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦
          Fin.succ_ne_zero i (Fin.succ_inj.1 h)
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]) k⟩
  | _, _, List.Perm.trans h₁ h₂ => by
    rcases exists_equiv_of_list_perm h₁ with ⟨e₁, he₁⟩
    rcases exists_equiv_of_list_perm h₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun k ↦ (he₂ (e₁ k)).trans (he₁ k)⟩

/-- `Bialgebra.symmListProd` is invariant under list permutations. -/
theorem symmListProd_of_perm (v : ι → H) {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    symmListProd K v l₁ = symmListProd K v l₂ := by
  rcases exists_equiv_of_list_perm h with ⟨e, he⟩
  have hlen : l₁.length = l₂.length := h.length_eq
  have hfac : (l₁.length.factorial : K)⁻¹ = (l₂.length.factorial : K)⁻¹ := by rw [hlen]
  rw [symmListProd_def, symmListProd_def, hfac]; congr 1
  let c : Fin l₁.length ≃ Fin l₂.length := (Fin.castOrderIso hlen).toEquiv
  let eSum : Equiv.Perm (Fin l₁.length) ≃ Equiv.Perm (Fin l₂.length) :=
    { toFun := fun σ ↦ c.symm.trans (σ.trans e)
      invFun := fun τ ↦ c.trans (τ.trans e.symm)
      left_inv := fun σ ↦ by ext k; simp
      right_inv := fun τ ↦ by ext k; simp }
  refine Fintype.sum_equiv eSum _ _ fun σ ↦
    congrArg List.prod (List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_)
  simp only [List.getElem_ofFn, eSum, Equiv.coe_fn_mk, Equiv.trans_apply, c]
  exact (congrArg v (he (σ ⟨i, by simpa using hi₁⟩))).symm

variable (K) in
/-- Symmetrized noncommutative product attached to a multiset of indices in $\iota$, defined by
lifting `Bialgebra.symmListProd` across list permutations. -/
noncomputable def symmMultisetProd (v : ι → H) (s : Multiset ι) : H :=
  Quotient.liftOn s (symmListProd K v) (fun _ _ h ↦ symmListProd_of_perm v h)

@[simp] theorem symmMultisetProd_coe (v : ι → H) (l : List ι) :
    symmMultisetProd K v (l : Multiset ι) = symmListProd K v l := rfl

@[simp] theorem symmMultisetProd_zero (v : ι → H) : symmMultisetProd K v 0 = 1 :=
  symmListProd_nil v

@[simp] theorem symmMultisetProd_singleton (v : ι → H) (i : ι) :
    symmMultisetProd K v {i} = v i := symmListProd_singleton v i

/-- The symmetrization linear map `Bialgebra.symmPrimMap v : MvPolynomial ι K →ₗ[K] H` sending
each monomial $X^d$ to the symmetrized product `Bialgebra.symmMultisetProd K v d.toMultiset`. -/
noncomputable def symmPrimMap (v : ι → H) : MvPolynomial ι K →ₗ[K] H :=
  (MvPolynomial.basisMonomials ι K).constr K fun d ↦ symmMultisetProd K v d.toMultiset

/-- Definitional unfolding of `Bialgebra.symmPrimMap`. -/
theorem symmPrimMap_def (v : ι → H) :
    symmPrimMap (K := K) v =
      (MvPolynomial.basisMonomials ι K).constr K fun d ↦ symmMultisetProd K v d.toMultiset := rfl

@[simp] theorem symmPrimMap_monomial (v : ι → H) (d : ι →₀ ℕ) (c : K) :
    symmPrimMap (K := K) v (MvPolynomial.monomial d c) = c • symmMultisetProd K v d.toMultiset := by
  have hmon : MvPolynomial.monomial d c = c • MvPolynomial.basisMonomials ι K d := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, symmPrimMap_def, Module.Basis.constr_basis]

/-- Evaluation of `Bialgebra.symmPrimMap` on a constant polynomial `MvPolynomial.C c`. -/
@[simp] theorem symmPrimMap_C (v : ι → H) (c : K) :
    symmPrimMap (K := K) v (MvPolynomial.C c) = algebraMap K H c := by
  rw [← MvPolynomial.monomial_zero', symmPrimMap_monomial, Finsupp.toMultiset_zero,
    symmMultisetProd_zero, Algebra.algebraMap_eq_smul_one]

@[simp] theorem symmPrimMap_one (v : ι → H) : symmPrimMap (K := K) v 1 = 1 := by
  rw [← MvPolynomial.C_1, symmPrimMap_C, map_one]

/-- Evaluation of `Bialgebra.symmPrimMap` on an indeterminate `MvPolynomial.X i`. -/
@[simp] theorem symmPrimMap_X (v : ι → H) (i : ι) :
    symmPrimMap (K := K) v (MvPolynomial.X i) = v i := by
  rw [MvPolynomial.X, symmPrimMap_monomial, Finsupp.toMultiset_single, one_nsmul,
    symmMultisetProd_singleton, one_smul]

end SymmPrimMapDefs

section SymmPrimMapCommute

variable {K H ι : Type*} [Field K] [CharZero K] [Ring H] [Algebra K H]

private lemma list_prod_of_perm_of_commute {M : Type*} [Monoid M] {v : ι → M}
    (hcomm : ∀ i j, Commute (v i) (v j)) :
    ∀ {l₁ l₂ : List ι}, l₁.Perm l₂ → (l₁.map v).prod = (l₂.map v).prod
  | _, _, List.Perm.nil => rfl
  | _, _, List.Perm.cons _ h => by simp [list_prod_of_perm_of_commute hcomm h]
  | a :: b :: _, _, List.Perm.swap _ _ _ => by
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]; rw [(hcomm b a).eq]
  | _, _, List.Perm.trans h₁ h₂ =>
    (list_prod_of_perm_of_commute hcomm h₁).trans (list_prod_of_perm_of_commute hcomm h₂)

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun k : Fin n ↦ f k = a)).card := by
  rw [List.count_eq_length_filter]
  have hl : (List.ofFn f).filter (fun x ↦ x == a) =
      ((List.finRange n).filter (fun k ↦ f k == a)).map f := by
    rw [List.ofFn_eq_map, List.filter_map]; rfl
  rw [hl, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext k; simp

private lemma list_ofFn_getElem_perm {α : Type*} (l : List α) (σ : Equiv.Perm (Fin l.length)) :
    (List.ofFn (fun k : Fin l.length ↦ l[σ k])).Perm l := by
  classical
  rw [List.perm_iff_count]; intro a
  conv_rhs => rw [← List.ofFn_getElem (xs := l)]
  rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
  exact Finset.card_bij (fun k _ ↦ σ k)
    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.1 hk).2⟩, by simp⟩)

/-- When the family `v : ι → H` pairwise commutes, `Bialgebra.symmListProd` collapses to the
ordinary list product `(l.map v).prod`. -/
theorem symmListProd_eq_prod_of_commute (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j))
    (l : List ι) :
    symmListProd K v l = (l.map v).prod := by
  rw [symmListProd_def]
  have hterm : ∀ σ : Equiv.Perm (Fin l.length),
      (List.ofFn (fun k : Fin l.length ↦ v l[σ k])).prod = (l.map v).prod := fun σ ↦ by
    have hmap : List.ofFn (fun k : Fin l.length ↦ v l[σ k]) =
        (List.ofFn (fun k : Fin l.length ↦ l[σ k])).map v := by rw [List.map_ofFn]; rfl
    rw [hmap]
    exact list_prod_of_perm_of_commute hcomm (list_ofFn_getElem_perm l σ)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K]
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

/-- When `v` pairwise commutes, `Bialgebra.symmMultisetProd` converts multiset addition into
multiplication in $H$. -/
theorem symmMultisetProd_add_of_commute (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j))
    (s t : Multiset ι) :
    symmMultisetProd K v (s + t) = symmMultisetProd K v s * symmMultisetProd K v t := by
  induction s using Quotient.inductionOn with | _ l₁ =>
  induction t using Quotient.inductionOn with | _ l₂ =>
  change symmListProd K v (l₁ ++ l₂) = symmListProd K v l₁ * symmListProd K v l₂
  rw [symmListProd_eq_prod_of_commute v hcomm, symmListProd_eq_prod_of_commute v hcomm,
    symmListProd_eq_prod_of_commute v hcomm, List.map_append, List.prod_append]

private lemma symmMultisetProd_nsmul_singleton_of_commute (v : ι → H)
    (hcomm : ∀ i j, Commute (v i) (v j)) (i : ι) :
    ∀ n : ℕ, symmMultisetProd K v (n • ({i} : Multiset ι)) = v i ^ n
  | 0 => by simp
  | n + 1 => by
    rw [add_nsmul, one_nsmul, symmMultisetProd_add_of_commute v hcomm,
      symmMultisetProd_nsmul_singleton_of_commute v hcomm i n, symmMultisetProd_singleton,
      pow_succ]

/-- When `v` pairwise commutes, `Bialgebra.symmPrimMap` evaluates each monomial $c X^d$ as the
noncommutative product $c \cdot \prod_{i \in \mathrm{supp}(d)} v_i^{d_i}$. -/
theorem symmPrimMap_monomial_of_commute (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j))
    (d : ι →₀ ℕ) (c : K) :
    symmPrimMap (K := K) v (MvPolynomial.monomial d c) =
      c • d.support.noncommProd (fun i ↦ v i ^ d i)
        (fun i _ j _ _ ↦ (hcomm i j).pow_pow (d i) (d j)) := by
  classical
  rw [symmPrimMap_monomial]; congr 1
  induction d using Finsupp.induction with
  | zero => simp
  | single_add i n g hi hn ih =>
    rw [Finsupp.toMultiset_add, symmMultisetProd_add_of_commute v hcomm, Finsupp.toMultiset_single,
      symmMultisetProd_nsmul_singleton_of_commute v hcomm i n, ih]
    have hsupp : (Finsupp.single i n + g).support = insert i g.support := by
      ext j; by_cases hji : j = i
      · subst hji; simp [Finsupp.notMem_support_iff.1 hi, hn]
      · simp [hji]
    let f : ι → H := fun j ↦ v j ^ (Finsupp.single i n + g) j
    have hfcomm : Set.Pairwise (↑(insert i g.support)) (Function.onFun Commute f) :=
      fun a _ b _ _ ↦ (hcomm a b).pow_pow _ _
    have hcongr : (Finsupp.single i n + g).support.noncommProd f
        (fun a _ b _ _ ↦ (hcomm a b).pow_pow _ _) = (insert i g.support).noncommProd f hfcomm :=
      Finset.noncommProd_congr hsupp (fun _ _ ↦ rfl) _
    rw [hcongr, Finset.noncommProd_insert_of_notMem g.support i f hfcomm hi]
    have hi_val : f i = v i ^ n := by simp [f, Finsupp.notMem_support_iff.1 hi]
    rw [hi_val]; congr 1
    refine Finset.noncommProd_congr rfl (fun j hj ↦ ?_) _
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [f, hji]

/-- When `v` pairwise commutes, `Bialgebra.symmPrimMap` is multiplicative on `MvPolynomial ι K`. -/
theorem symmPrimMap_mul_of_commute (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j))
    (p q : MvPolynomial ι K) :
    symmPrimMap (K := K) v (p * q) = symmPrimMap (K := K) v p * symmPrimMap (K := K) v q := by
  induction p using MvPolynomial.induction_on' with
  | monomial d₁ c₁ =>
    induction q using MvPolynomial.induction_on' with
    | monomial d₂ c₂ =>
      rw [MvPolynomial.monomial_mul_monomial, symmPrimMap_monomial, symmPrimMap_monomial,
        symmPrimMap_monomial, Finsupp.toMultiset_add, symmMultisetProd_add_of_commute v hcomm,
        smul_mul_smul_comm]
    | add _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
  | add _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]

/-- The $K$-algebra homomorphism `MvPolynomial ι K →ₐ[K] H` sending `MvPolynomial.X i` to `v i`
for a pairwise commuting family `v : ι → H` in a possibly noncommutative $K$-algebra $H$. -/
noncomputable def symmPrimAlgHom (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j)) :
    MvPolynomial ι K →ₐ[K] H :=
  AlgHom.ofLinearMap (symmPrimMap (K := K) v) (symmPrimMap_one v)
    (symmPrimMap_mul_of_commute v hcomm)

/-- Definitional unfolding of `Bialgebra.symmPrimAlgHom`. -/
theorem symmPrimAlgHom_def (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j)) :
    symmPrimAlgHom (K := K) v hcomm =
      AlgHom.ofLinearMap (symmPrimMap (K := K) v) (symmPrimMap_one v)
        (symmPrimMap_mul_of_commute v hcomm) := rfl

@[simp] theorem symmPrimAlgHom_toLinearMap (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j)) :
    (symmPrimAlgHom (K := K) v hcomm).toLinearMap = symmPrimMap (K := K) v := rfl

@[simp, grind =] theorem symmPrimAlgHom_apply (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j))
    (p : MvPolynomial ι K) :
    symmPrimAlgHom (K := K) v hcomm p = symmPrimMap (K := K) v p := rfl

theorem symmPrimAlgHom_X (v : ι → H) (hcomm : ∀ i j, Commute (v i) (v j)) (i : ι) :
    symmPrimAlgHom (K := K) v hcomm (MvPolynomial.X i) = v i := symmPrimMap_X v i

/-- In a commutative $K$-algebra, `Bialgebra.symmPrimAlgHom` coincides with `MvPolynomial.aeval`. -/
theorem symmPrimAlgHom_eq_aeval {A : Type*} [CommRing A] [Algebra K A] (v : ι → A) :
    symmPrimAlgHom (K := K) v (fun _ _ ↦ Commute.all _ _) = MvPolynomial.aeval v := by
  ext i; simp

end SymmPrimMapCommute

section InjectivityHelpers

private lemma exists_dual_coords_of_linearIndependent {K H ι : Type*} [Field K] [AddCommGroup H]
    [Module K H] [DecidableEq ι] {v : ι → H} (hli : LinearIndependent K v) :
    ∃ ψ : ι → H →ₗ[K] K, ∀ i j : ι, ψ i (v j) = if j = i then 1 else 0 := by
  let b := Module.Basis.span hli
  have hex : ∀ i : ι, ∃ φ : H →ₗ[K] K, ∀ j : ι, φ (v j) = if j = i then 1 else 0 := fun i ↦ by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord i)
    refine ⟨φ, fun j ↦ ?_⟩
    have hval := LinearMap.congr_fun hφ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hval
    rw [hval, ← Module.Basis.span_apply hli j]
    simp only [b, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

private lemma eval_pureIteratedTensor_eq_ite {K H ι : Type*} [CommRing K] [AddCommGroup H]
    [Module K H] [DecidableEq ι] {r : ℕ} {v : ι → H}
    {ψ : ι → H →ₗ[K] K} (hψ : ∀ i j : ι, ψ i (v j) = if j = i then 1 else 0)
    (a b : Fin (r + 1) → ι) :
    iteratedTensorFunctional K H r (fun k ↦ ψ (b k))
        (pureIteratedTensor K H r (fun k ↦ v (a k))) =
      if ∀ k : Fin (r + 1), a k = b k then (1 : K) else 0 := by
  rw [iteratedTensorFunctional_pureIteratedTensor]
  by_cases h : ∀ k : Fin (r + 1), a k = b k
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun k _ ↦ by rw [hψ, ite_eq_left (h k)]
  · rw [ite_eq_right h]
    push Not at h; rcases h with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hψ, ite_eq_right hk])

private lemma length_eq_sum_of_toMultiset {α : Type*} {d : α →₀ ℕ} {l : List α}
    (hl : (l : Multiset α) = d.toMultiset) : l.length = d.sum fun _ e ↦ e := by
  have h := congrArg Multiset.card hl; rw [Multiset.coe_card, Finsupp.card_toMultiset] at h; exact h

private lemma eq_C_of_totalDegree_eq_zero {K ι : Type*} [CommSemiring K] {p : MvPolynomial ι K}
    (hdeg0 : p.totalDegree = 0) : p = MvPolynomial.C (p.coeff 0) := by
  classical
  have hsupp : ∀ d ∈ p.support, d = 0 := fun d hd ↦ by
    have hle := MvPolynomial.le_totalDegree hd; rw [hdeg0, Nat.le_zero] at hle
    ext i; by_contra hi
    have hdi : d i ≠ 0 := by simpa using hi
    have hle_i : d i ≤ d.sum fun _ e ↦ e :=
      Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hdi)
    omega
  ext d; by_cases hd0 : d = 0
  · subst hd0; simp
  · have hnot : d ∉ p.support := fun h ↦ hd0 (hsupp d h)
    rw [MvPolynomial.mem_support_iff, not_not] at hnot
    simp [hnot, MvPolynomial.coeff_C, hd0]

/-- For a monomial $d$ of total degree strictly less than $r + 1$, the iterated reduced coproduct
$\bar{\Delta}^{(r)}$ annihilates `Bialgebra.symmPrimMap v (monomial d c)`. -/
theorem reducedIteratedComul_symmPrimMap_monomial_eq_zero {K H ι : Type*} [Field K] [Ring H]
    [Bialgebra K H] {v : ι → H} (hv : ∀ i, IsPrimitiveElem K (v i)) {r : ℕ} {d : ι →₀ ℕ}
    (hd : (d.sum fun _ e ↦ e) < r + 1) (c : K) :
    reducedIteratedComul K H r (symmPrimMap (K := K) v (MvPolynomial.monomial d c)) = 0 := by
  rw [symmPrimMap_monomial, map_smul]
  suffices h0 : reducedIteratedComul K H r (symmMultisetProd K v d.toMultiset) = 0 by
    rw [h0, smul_zero]
  obtain ⟨l, hl⟩ := Quotient.exists_rep d.toMultiset
  change (l : Multiset ι) = d.toMultiset at hl
  have hlen := length_eq_sum_of_toMultiset hl
  rw [← hl, symmMultisetProd_coe, symmListProd_def, map_smul, map_sum]
  rw [Finset.sum_eq_zero fun σ _ ↦
    reducedIteratedComul_listOfFn_prod_eq_zero (fun k ↦ hv l[σ k]) (hlen ▸ hd), smul_zero]

end InjectivityHelpers

section Injectivity

variable {K H ι : Type*} [Field K] [CharZero K] [Ring H] [Bialgebra K H]

/-- On a monomial $d$ represented by a list $l$ of length $r + 1$, the iterated reduced coproduct
$\bar{\Delta}^{(r)}$ maps `Bialgebra.symmPrimMap v (monomial d 1)` to the full permutation
shuffle sum of pure iterated tensors. -/
theorem reducedIteratedComul_symmPrimMap_monomial_eq_sum_perm {v : ι → H}
    (hv : ∀ i, IsPrimitiveElem K (v i)) {r : ℕ} {d : ι →₀ ℕ} {l : List ι}
    (hl : (l : Multiset ι) = d.toMultiset) (hlen : l.length = r + 1) :
    reducedIteratedComul K H r (symmPrimMap (K := K) v (MvPolynomial.monomial d 1)) =
      ∑ ρ : Equiv.Perm (Fin (r + 1)),
        pureIteratedTensor K H r (fun k ↦ v l[Fin.cast hlen.symm (ρ k)]) := by
  rw [symmPrimMap_monomial, one_smul, ← hl, symmMultisetProd_coe, symmListProd_def, map_smul,
    map_sum]
  let e : Fin (r + 1) ≃ Fin l.length := (Fin.castOrderIso hlen.symm).toEquiv
  have hterm : ∀ σ : Equiv.Perm (Fin l.length),
      reducedIteratedComul K H r (List.ofFn (fun k : Fin l.length ↦ v l[σ k])).prod =
        ∑ ρ : Equiv.Perm (Fin (r + 1)),
          pureIteratedTensor K H r (fun k ↦ v l[Fin.cast hlen.symm (ρ k)]) := fun σ ↦ by
    have hlist : List.ofFn (fun k : Fin l.length ↦ v l[σ k]) =
        List.ofFn (fun k : Fin (r + 1) ↦ v l[σ (e k)]) :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by
        simp only [List.getElem_ofFn, e, Fin.castOrderIso]; rfl
    rw [hlist, reducedIteratedComul_listOfFn_prod_eq_sum_perm (fun k ↦ hv l[σ (e k)])]
    let σ' : Equiv.Perm (Fin (r + 1)) := e.trans (σ.trans e.symm)
    refine Fintype.sum_equiv (Equiv.mulLeft σ') _ _ fun τ ↦
      congrArg (pureIteratedTensor K H r) (funext fun k ↦ by simp [σ', e, Fin.castOrderIso])
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K]
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

private lemma eq_of_forall_getElem_perm {r : ℕ} {d d₀ : ι →₀ ℕ} {l l₀ : List ι}
    (hl : (l : Multiset ι) = d.toMultiset) (hl₀ : (l₀ : Multiset ι) = d₀.toMultiset)
    (hlen : l.length = r + 1) (hlen₀ : l₀.length = r + 1) (ρ : Equiv.Perm (Fin (r + 1)))
    (hmatch : ∀ k : Fin (r + 1), l[Fin.cast hlen.symm (ρ k)] = l₀[Fin.cast hlen₀.symm k]) :
    d = d₀ := by
  classical
  ext i
  have hcount : ∀ (xs : List ι),
      xs.count i = (Finset.univ.filter (fun k : Fin xs.length ↦ xs[k] = i)).card := fun xs ↦ by
    conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
    exact count_ofFn_eq_card_filter (fun k : Fin xs.length ↦ xs[k]) i
  rw [← Finsupp.count_toMultiset d i, ← Finsupp.count_toMultiset d₀ i, ← hl, ← hl₀,
    Multiset.coe_count, Multiset.coe_count, hcount l, hcount l₀]
  refine Finset.card_bij
    (fun k _ ↦ Fin.cast hlen₀.symm (ρ.symm (Fin.cast hlen k)))
    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    (fun _ _ _ _ h ↦ Fin.cast_injective _ (ρ.symm.injective (Fin.cast_injective _ h)))
    (fun k hk ↦ ⟨Fin.cast hlen.symm (ρ (Fin.cast hlen₀ k)),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩)
  · have hm := hmatch (ρ.symm (Fin.cast hlen k))
    have hget : l[Fin.cast hlen.symm (ρ (ρ.symm (Fin.cast hlen k)))] = l[k] := by congr 1; simp
    exact hm.symm.trans (hget.trans (Finset.mem_filter.1 hk).2)
  · have hm := hmatch (Fin.cast hlen₀ k)
    have hget : l₀[Fin.cast hlen₀.symm (Fin.cast hlen₀ k)] = l₀[k] := by congr 1
    exact hm.trans (hget.trans (Finset.mem_filter.1 hk).2)

/-- **Unconditional injectivity of the symmetrization map over characteristic zero**: if
$v : \iota \to H$ is a linearly independent family of primitive elements in a bialgebra $H$ over a
field $K$ of characteristic zero, then `Bialgebra.symmPrimMap v : MvPolynomial ι K →ₗ[K] H` is
injective. -/
theorem injective_symmPrimMap {v : ι → H}
    (hv : ∀ i, IsPrimitiveElem K (v i)) (hli : LinearIndependent K v) :
    Function.Injective (symmPrimMap (K := K) v) := by
  classical
  rw [injective_iff_map_eq_zero]; intro p hp; by_contra hp0
  rcases Nat.eq_zero_or_pos p.totalDegree with hdeg0 | hdegPos
  · have hpC := eq_C_of_totalDegree_eq_zero hdeg0
    rw [hpC, symmPrimMap_C] at hp
    have hc0 : p.coeff 0 = 0 := by simpa using congrArg (Coalgebra.counit (R := K)) hp
    rw [hc0, map_zero] at hpC; exact hp0 hpC
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, p.totalDegree = r + 1 := ⟨p.totalDegree - 1, by omega⟩
    obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.2 hp0) (fun d : ι →₀ ℕ ↦ d.sum fun _ e ↦ e)
    have hd₀_deg : (d₀.sum fun _ e ↦ e) = r + 1 := by
      rw [← hr, MvPolynomial.totalDegree, hd₀_max]
    obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep d₀.toMultiset
    change (l₀ : Multiset ι) = d₀.toMultiset at hl₀
    have hlen₀ : l₀.length = r + 1 := (length_eq_sum_of_toMultiset hl₀).trans hd₀_deg
    obtain ⟨ψ, hψ⟩ := exists_dual_coords_of_linearIndependent hli
    let b₀ : Fin (r + 1) → ι := fun k ↦ l₀[Fin.cast hlen₀.symm k]
    let φ : Fin (r + 1) → H →ₗ[K] K := fun k ↦ ψ (b₀ k)
    have hzero :
        iteratedTensorFunctional K H r φ (reducedIteratedComul K H r (symmPrimMap (K := K) v p)) =
          0 := by rw [hp, map_zero, map_zero]
    rw [MvPolynomial.as_sum p, map_sum, map_sum, map_sum] at hzero
    have hmon_eval : ∀ (d : ι →₀ ℕ) (l : List ι) (hl : (l : Multiset ι) = d.toMultiset)
        (hlen : l.length = r + 1),
        iteratedTensorFunctional K H r φ
          (reducedIteratedComul K H r
            (symmPrimMap (K := K) v (MvPolynomial.monomial d (p.coeff d)))) =
          p.coeff d * ∑ ρ : Equiv.Perm (Fin (r + 1)),
            if ∀ k : Fin (r + 1), l[Fin.cast hlen.symm (ρ k)] = b₀ k then (1 : K) else 0 := by
      intro d l hl hlen
      have hmon : MvPolynomial.monomial d (p.coeff d) =
          p.coeff d • MvPolynomial.monomial d (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, map_smul, map_smul,
        reducedIteratedComul_symmPrimMap_monomial_eq_sum_perm hv hl hlen, map_sum, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun ρ _ ↦ eval_pureIteratedTensor_eq_ite hψ _ b₀
    have hterm_zero : ∀ d ∈ p.support, d ≠ d₀ →
        iteratedTensorFunctional K H r φ
          (reducedIteratedComul K H r
            (symmPrimMap (K := K) v (MvPolynomial.monomial d (p.coeff d)))) = 0 := by
      intro d hd hne
      rcases lt_or_eq_of_le (hr ▸ MvPolynomial.le_totalDegree hd) with hlt | heq
      · rw [reducedIteratedComul_symmPrimMap_monomial_eq_zero hv hlt, map_zero]
      · obtain ⟨l, hl⟩ := Quotient.exists_rep d.toMultiset
        change (l : Multiset ι) = d.toMultiset at hl
        have hlen : l.length = r + 1 := (length_eq_sum_of_toMultiset hl).trans heq
        rw [hmon_eval d l hl hlen, Finset.sum_eq_zero fun ρ _ ↦ by
          have hnm : ¬ ∀ k : Fin (r + 1), l[Fin.cast hlen.symm (ρ k)] = b₀ k :=
            fun hm ↦ hne (eq_of_forall_getElem_perm hl hl₀ hlen hlen₀ ρ hm)
          exact ite_eq_right hnm, mul_zero]
    rw [Finset.sum_eq_single d₀ hterm_zero (fun hnot ↦ (hnot hd₀_mem).elim),
      hmon_eval d₀ l₀ hl₀ hlen₀] at hzero
    let S : Finset (Equiv.Perm (Fin (r + 1))) :=
      Finset.univ.filter fun ρ ↦ ∀ k : Fin (r + 1), l₀[Fin.cast hlen₀.symm (ρ k)] = b₀ k
    rw [Finset.sum_boole] at hzero
    have hSpos : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ ↦ by simp [b₀]⟩⟩
    have hcoeff0 := (mul_eq_zero.1 hzero).resolve_right (Nat.cast_ne_zero.2 hSpos.card_pos.ne')
    exact (MvPolynomial.mem_support_iff.1 hd₀_mem) hcoeff0

/-- **Dual surjectivity**: under the hypotheses of `Bialgebra.injective_symmPrimMap`, the dual
linear map `(Bialgebra.symmPrimMap v).dualMap` is surjective. -/
theorem surjective_dual_symmPrimMap {v : ι → H}
    (hv : ∀ i, IsPrimitiveElem K (v i)) (hli : LinearIndependent K v) :
    Function.Surjective (symmPrimMap (K := K) v).dualMap :=
  LinearMap.dualMap_surjective_of_injective (injective_symmPrimMap hv hli)

/-- **Injectivity for pairwise commuting primitive families**: if $v : \iota \to H$ is a pairwise
commuting linearly independent family of primitive elements in a bialgebra $H$ over a field $K$ of
characteristic zero, then `Bialgebra.symmPrimAlgHom v hcomm` is injective. -/
theorem injective_symmPrimAlgHom {v : ι → H} (hcomm : ∀ i j, Commute (v i) (v j))
    (hv : ∀ i, IsPrimitiveElem K (v i)) (hli : LinearIndependent K v) :
    Function.Injective (symmPrimAlgHom (K := K) v hcomm) :=
  injective_symmPrimMap hv hli

/-- **Commutative specialization**: if $v : \iota \to A$ is a linearly independent family of
primitive elements in a commutative bialgebra $A$ over a field $K$ of characteristic zero, then
`MvPolynomial.aeval v : MvPolynomial ι K →ₐ[K] A` is injective. -/
theorem injective_aeval_of_isPrimitiveElem {A : Type*} [CommRing A] [Bialgebra K A] {v : ι → A}
    (hv : ∀ i, IsPrimitiveElem K (v i)) (hli : LinearIndependent K v) :
    Function.Injective (MvPolynomial.aeval (R := K) v) := by
  rw [← symmPrimAlgHom_eq_aeval]
  exact injective_symmPrimAlgHom (fun _ _ ↦ Commute.all _ _) hv hli

end Injectivity

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- In `SymmetricAlgebra ℚ (Fin 2 → ℚ)`, the two canonical basis generators are primitive. -/
theorem isPrimitiveElem_symmetricAlgebra_single (i : Fin 2) :
    IsPrimitiveElem ℚ (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) where
  counit_eq_zero := SymmetricAlgebra.counit_ι ℚ (Fin 2 → ℚ) (Pi.single i 1)
  comul_eq_tmul_add_tmul := by rw [SymmetricAlgebra.comul_ι, add_comm]

/-- In `SymmetricAlgebra ℚ (Fin 2 → ℚ)`, the two canonical basis generators are linearly
independent over `ℚ`. -/
theorem linearIndependent_symmetricAlgebra_single :
    LinearIndependent ℚ (fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) := by
  let b := Pi.basisFun ℚ (Fin 2)
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hcomp : (fun i : Fin 2 ↦ e (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1))) =
      fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i :=
    funext fun i ↦ by
      simpa [b, Pi.basisFun_apply] using SymmetricAlgebra.equivMvPolynomial_ι_apply b i
  have hliX : LinearIndependent ℚ (fun i : Fin 2 ↦ MvPolynomial.X (R := ℚ) i) :=
    MvPolynomial.linearIndependent_X (Fin 2) ℚ
  rw [← hcomp] at hliX
  exact hliX.of_comp e.toLinearMap

/-- Positive witness: on `SymmetricAlgebra ℚ (Fin 2 → ℚ)`, the canonical symmetrization algebra
homomorphism attached to the two basis primitives is bijective. -/
theorem bijective_symmPrimAlgHom_symmetricAlgebra_rat :
    Function.Bijective
      (symmPrimAlgHom (K := ℚ)
        (fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1))
        (fun _ _ ↦ Commute.all _ _)) := by
  let b := Pi.basisFun ℚ (Fin 2)
  have heq :
      symmPrimAlgHom (K := ℚ)
          (fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1))
          (fun _ _ ↦ Commute.all _ _) =
        (SymmetricAlgebra.equivMvPolynomial b).symm.toAlgHom := by
    ext i; simp [b, Pi.basisFun_apply]
  rw [heq]
  exact (SymmetricAlgebra.equivMvPolynomial b).symm.bijective

/-- Negative witness for `Bialgebra.IsPrimitiveElem`: $1$ is not primitive in
`SymmetricAlgebra ℚ ℚ`. -/
theorem not_isPrimitiveElem_one_symmetricAlgebra_rat :
    ¬ IsPrimitiveElem ℚ (1 : SymmetricAlgebra ℚ ℚ) := fun h ↦ h.ne_one rfl

/-- Sharpness witness (linear independence is necessary): repeating the primitive generator
`SymmetricAlgebra.ι ℚ ℚ 1` twice produces a family of primitive elements whose
`Bialgebra.symmPrimMap` is not injective. -/
theorem not_injective_symmPrimMap_const_symmetricAlgebra_rat :
    IsPrimitiveElem ℚ (SymmetricAlgebra.ι ℚ ℚ (1 : ℚ)) ∧
      ¬ Function.Injective
        (symmPrimMap (K := ℚ) (fun _ : Fin 2 ↦ SymmetricAlgebra.ι ℚ ℚ (1 : ℚ))) := by
  refine ⟨⟨SymmetricAlgebra.counit_ι ℚ ℚ 1, by rw [SymmetricAlgebra.comul_ι, add_comm]⟩,
    fun hinj ↦ ?_⟩
  have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - MvPolynomial.X 1 = 0 :=
    hinj (by simp)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) hX
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).1 h)
  simp [MvPolynomial.coeff_X, hne] at hcoeff

/-- Sharpness witness (characteristic zero is necessary): over $\mathbb{F}_2 = \mathrm{ZMod}\,2$,
the symmetric-algebra bialgebra `SymmetricAlgebra (ZMod 2) (ZMod 2)` admits two linearly
independent primitive elements $x = \iota(1)$ and $x^2 = \iota(1)^2$, yet `MvPolynomial.aeval`
fails to be injective since $X_0^2 - X_1$ lies in its kernel. -/
theorem exists_linearIndependent_isPrimitiveElem_not_injective_aeval_zmodTwo :
    ∃ v : Fin 2 → SymmetricAlgebra (ZMod 2) (ZMod 2),
      (∀ i, IsPrimitiveElem (ZMod 2) (v i)) ∧
      LinearIndependent (ZMod 2) v ∧
      ¬ Function.Injective (MvPolynomial.aeval (R := ZMod 2) v) := by
  let x : SymmetricAlgebra (ZMod 2) (ZMod 2) := SymmetricAlgebra.ι (ZMod 2) (ZMod 2) 1
  let v : Fin 2 → SymmetricAlgebra (ZMod 2) (ZMod 2) := ![x, x ^ 2]
  have hx_prim : IsPrimitiveElem (ZMod 2) x :=
    ⟨SymmetricAlgebra.counit_ι (ZMod 2) (ZMod 2) 1, by rw [SymmetricAlgebra.comul_ι, add_comm]⟩
  have hx2_prim : IsPrimitiveElem (ZMod 2) (x ^ 2) := by
    refine ⟨by simp [hx_prim.counit_eq_zero], ?_⟩
    rw [Bialgebra.comul_pow, hx_prim.comul_eq_tmul_add_tmul, sq, add_mul, mul_add, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_one, ← sq, one_pow]
    have htwo : (x ⊗ₜ[ZMod 2] x) + (x ⊗ₜ[ZMod 2] x) = 0 := by
      rw [← two_smul (ZMod 2) (x ⊗ₜ[ZMod 2] x), (by decide : (2 : ZMod 2) = 0), zero_smul]
    calc
      (1 ⊗ₜ[ZMod 2] (x ^ 2) + x ⊗ₜ[ZMod 2] x) + (x ⊗ₜ[ZMod 2] x + (x ^ 2) ⊗ₜ[ZMod 2] 1)
          = 1 ⊗ₜ[ZMod 2] (x ^ 2) + ((x ⊗ₜ[ZMod 2] x) + (x ⊗ₜ[ZMod 2] x)) +
              (x ^ 2) ⊗ₜ[ZMod 2] 1 := by abel
      _ = 1 ⊗ₜ[ZMod 2] (x ^ 2) + (x ^ 2) ⊗ₜ[ZMod 2] 1 := by rw [htwo, add_zero]
  have hli : LinearIndependent (ZMod 2) v := by
    let b : Module.Basis Unit (ZMod 2) (ZMod 2) := Module.Basis.singleton Unit (ZMod 2)
    let e := SymmetricAlgebra.equivMvPolynomial b
    have hex : e x = MvPolynomial.X () := by
      simpa [x, b] using SymmetricAlgebra.equivMvPolynomial_ι_apply b ()
    rw [Fintype.linearIndependent_iff]; intro g hsum
    have he := congrArg e (show g 0 • x + g 1 • x ^ 2 = 0 by simpa [v, Fin.sum_univ_two] using hsum)
    simp only [map_add, map_smul, map_pow, map_zero, hex] at he
    have h12 : Finsupp.single () (1 : ℕ) ≠ Finsupp.single () 2 := fun h ↦ by
      have hval := congrArg (fun f : Unit →₀ ℕ ↦ f ()) h; simp at hval
    have hX2 : (MvPolynomial.X () : MvPolynomial Unit (ZMod 2)) ^ 2 =
        MvPolynomial.monomial (Finsupp.single () 2) 1 := MvPolynomial.X_pow_eq_monomial
    have h0 : g 0 = 0 := by
      have hc := congrArg (fun p : MvPolynomial Unit (ZMod 2) ↦ p.coeff (Finsupp.single () 1)) he
      simpa [MvPolynomial.coeff_X, hX2, MvPolynomial.coeff_monomial, h12] using hc
    have h1 : g 1 = 0 := by
      have hc := congrArg (fun p : MvPolynomial Unit (ZMod 2) ↦ p.coeff (Finsupp.single () 2)) he
      simpa [MvPolynomial.coeff_X, hX2, MvPolynomial.coeff_monomial, h12.symm] using hc
    intro i; fin_cases i
    · exact h0
    · exact h1
  refine ⟨v, fun i ↦ by fin_cases i; exacts [hx_prim, hx2_prim], hli, fun hinj ↦ ?_⟩
  have hpoly : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 -
      MvPolynomial.X 1 = 0 := hinj (by simp [v])
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (Finsupp.single 1 1))
    hpoly
  have hX02 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) 1 := MvPolynomial.X_pow_eq_monomial
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 2 := fun h ↦ by
    have hval := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at hval
  simp [hX02, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X, hne] at hcoeff

end Witnesses

end Bialgebra
