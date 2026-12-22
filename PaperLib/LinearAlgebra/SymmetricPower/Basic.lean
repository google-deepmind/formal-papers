module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.SymmetricPower.Lift

import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# Universal Calculus, Reindexing, Projectivity, and Right-Exactness of Symmetric Tensor Powers

This module develops the universal, equivariant, functorial, and homological calculus of
symmetric tensor powers `Sym[R] ι M` over commutative semirings and commutative rings, building
on `Mathlib.LinearAlgebra.TensorPower.Symmetric`, `TauCeti.LinearAlgebra.SymmetricPower`, and
`PaperLib.Algebra.Group.SymmetricMultilinear`:

1. **Submodule of symmetric multilinear maps and universal equivalence**:
   `MultilinearMap.symmetricSubmodule R ι M N`, non-degenerate positive and negative witnesses
   (`MultilinearMap.dotBilinearFinTwo`, `MultilinearMap.asymBilinearFinTwo`), and the universal
   `R`-linear equivalence `SymmetricPower.liftLinearEquiv`.
2. **Canonical reindexing and bijection independence**:
   `SymmetricPower.reindex R M e : Sym[R] ι M ≃ₗ[R] Sym[R] ι' M`, functoriality and naturality,
   and `SymmetricPower.reindex_eq_reindex` proving that any two bijections `e₁, e₂ : ι ≃ ι'`
   induce the exact same `R`-linear isomorphism.
3. **Equivariant functoriality, freeness & projectivity, spanning, and low-degree equivalences**:
   `LinearEquiv.symmetricPower`, zero/scalar/surjective/split-injective/bijective properties of
   `SymmetricPower.map`, finite-arity freeness and projectivity (`SymmetricPower.free_of_finite`,
   `SymmetricPower.instProjective`, `SymmetricPower.instProjectiveFin`), spanning criteria
   (`SymmetricPower.range_map_eq_span`, `SymmetricPower.span_tprod_of_span_eq_top`), and
   empty/singleton identifications (`SymmetricPower.isEmptyEquiv`, `SymmetricPower.uniqueEquiv`).
4. **Right-exactness and quotient presentation of symmetric tensor powers**:
   Bourbaki's kernel submodule `SymmetricPower.kerMapSpan f ι`, exactness kernel equality
   `SymmetricPower.ker_map_eq_kerMapSpan_of_exact`, quotient isomorphism
   `SymmetricPower.quotientKerMapEquiv`, and the degree-`(k + 1)` tensor presentation
   `SymmetricPower.consMulTensor` with `SymmetricPower.range_consMulTensor_eq_kerMapSpan` and
   `SymmetricPower.exact_consMulTensor_map`.

## Main declarations

* `MultilinearMap.symmetricSubmodule`, `MultilinearMap.dotBilinearFinTwo`: `R`-submodule of
  symmetric multilinear maps and coordinate dot-product bilinear form on `R²`.
* `SymmetricPower.liftLinearEquiv`: universal `R`-linear equivalence between symmetric
  multilinear maps `M^ι → N` and `R`-linear maps `Sym[R] ι M →ₗ[R] N`.
* `SymmetricPower.reindex`, `SymmetricPower.reindex_eq_reindex`,
  `SymmetricPower.reindex_perm_eq_refl`: canonical index reindexing equivalence and bijection
  independence.
* `LinearEquiv.symmetricPower`, `SymmetricPower.free_of_finite`,
  `SymmetricPower.instProjective`, `SymmetricPower.isEmptyEquiv`,
  `SymmetricPower.uniqueEquiv`: functorial equivalences, finite-arity freeness and projectivity,
  and empty/singleton index identifications.
* `SymmetricPower.kerMapSpan`, `SymmetricPower.ker_map_eq_kerMapSpan_of_exact`,
  `SymmetricPower.quotientKerMapEquiv`, `SymmetricPower.consMulTensor`,
  `SymmetricPower.exact_consMulTensor_map`: Bourbaki's right-exact presentation of symmetric
  tensor powers.

## References

* Siarhei Finski, *Geometry at the infinity of the space of positive metrics: test
  configurations, geodesic rays and chordal distances*, arXiv:2305.15300 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Submodule of symmetric multilinear maps and universal equivalence -/

namespace MultilinearMap

section SymmetricSubmodule

variable (R ι M N : Type*) [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- The `R`-submodule of permutation-invariant (`MultilinearMap.IsSymmetric`) multilinear maps
`M^ι → N` inside `MultilinearMap R (fun _ : ι ↦ M) N`. -/
def symmetricSubmodule : Submodule R (MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) where
  carrier := {f | f.IsSymmetric}
  zero_mem' := IsSymmetric.zero
  add_mem' ha hb := ha.add hb
  smul_mem' c _ ha := ha.smul c

/-- Explicit carrier definition of `MultilinearMap.symmetricSubmodule`. -/
theorem symmetricSubmodule_def :
    (symmetricSubmodule R ι M N : Set (MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N)) =
      {f | f.IsSymmetric} := rfl

variable {R ι M N}

/-- A multilinear map belongs to `MultilinearMap.symmetricSubmodule` if and only if it is
symmetric. -/
@[simp, grind =]
theorem mem_symmetricSubmodule {f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} :
    f ∈ symmetricSubmodule R ι M N ↔ f.IsSymmetric := Iff.rfl

/-- Coordinatewise multiplication on `R^ι` over a commutative semiring `R` belongs to
`MultilinearMap.symmetricSubmodule`. -/
theorem mkPiAlgebra_mem_symmetricSubmodule [Fintype ι] :
    MultilinearMap.mkPiAlgebra R ι R ∈ symmetricSubmodule R ι R R :=
  isSymmetric_mkPiAlgebra

variable (R) in
/-- Coordinate dot-product bilinear form `((x₀, x₁), (y₀, y₁)) ↦ x₀ * y₀ + x₁ * y₁` on `R²`
bundled as `MultilinearMap R (fun _ : Fin 2 ↦ Fin 2 → R) R`. -/
def dotBilinearFinTwo : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ Fin 2 → R) R :=
  ∑ j : Fin 2, (MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap (fun _ ↦ LinearMap.proj j)

/-- Explicit sum definition of `MultilinearMap.dotBilinearFinTwo`. -/
theorem dotBilinearFinTwo_def :
    dotBilinearFinTwo R =
      ∑ j : Fin 2,
        (MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap (fun _ ↦ LinearMap.proj j) := rfl

/-- Evaluation of `MultilinearMap.dotBilinearFinTwo R` on a pair of vectors in `Fin 2 → R`. -/
@[simp, grind =]
theorem dotBilinearFinTwo_apply (v : Fin 2 → Fin 2 → R) :
    dotBilinearFinTwo R v = v 0 0 * v 1 0 + v 0 1 * v 1 1 := by
  simp [dotBilinearFinTwo_def, Fin.sum_univ_two, Fin.prod_univ_two]

/-- The coordinate dot-product bilinear form `MultilinearMap.dotBilinearFinTwo R` is symmetric. -/
theorem isSymmetric_dotBilinearFinTwo : (dotBilinearFinTwo R).IsSymmetric := by
  refine IsSymmetric.sum Finset.univ fun j _ ↦ isSymmetric_iff.mpr fun σ v ↦ ?_
  simp only [compLinearMap_apply, LinearMap.proj_apply]
  exact isSymmetric_mkPiAlgebra.apply_comp σ (fun i ↦ v i j)

/-- `MultilinearMap.dotBilinearFinTwo R` lies in `symmetricSubmodule R (Fin 2) (Fin 2 → R) R`. -/
theorem dotBilinearFinTwo_mem_symmetricSubmodule :
    dotBilinearFinTwo R ∈ symmetricSubmodule R (Fin 2) (Fin 2 → R) R :=
  isSymmetric_dotBilinearFinTwo

/-- Over any nontrivial commutative semiring `R`, `MultilinearMap.dotBilinearFinTwo R ≠ 0`. -/
theorem dotBilinearFinTwo_ne_zero [Nontrivial R] : dotBilinearFinTwo R ≠ 0 := fun h ↦ by
  have hval := DFunLike.congr_fun h (fun _ j ↦ if j = 0 then (1 : R) else 0)
  simp at hval

/-- Over any nontrivial commutative semiring `R`, `MultilinearMap.asymBilinearFinTwo R` does not
belong to `MultilinearMap.symmetricSubmodule R (Fin 2) (Fin 2 → R) R`. -/
theorem asymBilinearFinTwo_notMem_symmetricSubmodule [Nontrivial R] :
    asymBilinearFinTwo R ∉ symmetricSubmodule R (Fin 2) (Fin 2 → R) R :=
  not_isSymmetric_asymBilinearFinTwo

/-- Concrete integer witness: `dotBilinearFinTwo ℤ` belongs to
`MultilinearMap.symmetricSubmodule ℤ (Fin 2) (Fin 2 → ℤ) ℤ`. -/
theorem dotBilinearFinTwo_int_mem_symmetricSubmodule :
    dotBilinearFinTwo ℤ ∈ symmetricSubmodule ℤ (Fin 2) (Fin 2 → ℤ) ℤ :=
  dotBilinearFinTwo_mem_symmetricSubmodule

/-- Concrete integer witness: `asymBilinearFinTwo ℤ` does not belong to
`MultilinearMap.symmetricSubmodule ℤ (Fin 2) (Fin 2 → ℤ) ℤ`. -/
theorem asymBilinearFinTwo_int_notMem_symmetricSubmodule :
    asymBilinearFinTwo ℤ ∉ symmetricSubmodule ℤ (Fin 2) (Fin 2 → ℤ) ℤ :=
  asymBilinearFinTwo_notMem_symmetricSubmodule

end SymmetricSubmodule

end MultilinearMap

namespace SymmetricPower

universe u v w

section UniversalEquiv

variable {R ι : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The quotient map `SymmetricPower.mk R ι M` maps pure tensors to pure symmetric tensors. -/
@[simp, grind =]
theorem mk_tprod (m : ι → M) : mk R ι M (⨂ₜ[R] i, m i) = ⨂ₛ[R] i, m i := rfl

/-- The canonical quotient map `SymmetricPower.mk R ι M` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R ι M) :=
  LinearMap.range_eq_top.mp (range_mk R ι M)

/-- The canonical pure symmetric tensor multilinear map `SymmetricPower.tprod R` is symmetric. -/
theorem isSymmetric_tprod : (tprod R (ι := ι) (M := M)).IsSymmetric :=
  fun σ ↦ domDomCongr_tprod ι σ

/-- Precomposing any `R`-linear map out of `Sym[R] ι M` with `SymmetricPower.tprod R` produces a
symmetric `R`-multilinear map. -/
theorem isSymmetric_compMultilinearMap_tprod (g : Sym[R] ι M →ₗ[R] N) :
    (g.compMultilinearMap (tprod R)).IsSymmetric :=
  fun σ ↦ by ext m; simp

/-- Precomposing `SymmetricPower.lift f hf` with `SymmetricPower.tprod R` recovers `f`. -/
@[simp]
theorem compMultilinearMap_lift_tprod (f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N)
    (hf : ∀ e : Equiv.Perm ι, f.domDomCongr e = f) :
    (lift f hf).compMultilinearMap (tprod R) = f :=
  MultilinearMap.ext <| lift_tprod f hf

/-- Lifting `g.compMultilinearMap (tprod R)` back along `SymmetricPower.lift` recovers `g`. -/
@[simp]
theorem lift_compMultilinearMap_tprod (g : Sym[R] ι M →ₗ[R] N)
    (hg : ∀ e : Equiv.Perm ι,
      (g.compMultilinearMap (tprod R)).domDomCongr e = g.compMultilinearMap (tprod R)) :
    lift (g.compMultilinearMap (tprod R)) hg = g :=
  SymmetricPower.ext fun m ↦ lift_tprod (g.compMultilinearMap (tprod R)) hg m

/-- Uniqueness characterization of `SymmetricPower.lift`: `g = lift f hf` if and only if
`g.compMultilinearMap (tprod R) = f`. -/
theorem eq_lift_iff (f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N)
    (hf : ∀ e : Equiv.Perm ι, f.domDomCongr e = f) (g : Sym[R] ι M →ₗ[R] N) :
    g = lift f hf ↔ g.compMultilinearMap (tprod R) = f :=
  ⟨by rintro rfl; exact compMultilinearMap_lift_tprod f hf,
    fun hg ↦ SymmetricPower.ext fun m ↦ by
      rw [lift_tprod f hf m, ← hg, LinearMap.compMultilinearMap_apply]⟩

/-- Universal `R`-linear equivalence identifying symmetric `R`-multilinear maps `M^ι → N` with
`R`-linear maps `Sym[R] ι M →ₗ[R] N`. -/
noncomputable def liftLinearEquiv :
    MultilinearMap.symmetricSubmodule R ι M N ≃ₗ[R] (Sym[R] ι M →ₗ[R] N) where
  toFun f := lift f.val fun e ↦ MultilinearMap.mem_symmetricSubmodule.mp f.property e
  invFun g := ⟨g.compMultilinearMap (tprod R), isSymmetric_compMultilinearMap_tprod g⟩
  left_inv f := Subtype.ext <| compMultilinearMap_lift_tprod f.val _
  right_inv g := lift_compMultilinearMap_tprod g _
  map_add' _ _ := SymmetricPower.ext fun _ ↦ by simp
  map_smul' _ _ := SymmetricPower.ext fun _ ↦ by simp

/-- Explicit forward-map characterization: applying `SymmetricPower.liftLinearEquiv` yields
`SymmetricPower.lift`. -/
@[grind =]
theorem liftLinearEquiv_apply (f : MultilinearMap.symmetricSubmodule R ι M N) :
    liftLinearEquiv f = lift f.val (fun e ↦
      MultilinearMap.mem_symmetricSubmodule.mp f.property e) :=
      rfl

/-- Evaluating `SymmetricPower.liftLinearEquiv f` on a pure symmetric tensor yields `f.1 m`. -/
@[simp, grind =]
theorem liftLinearEquiv_apply_tprod (f : MultilinearMap.symmetricSubmodule R ι M N) (m : ι → M) :
    liftLinearEquiv f (⨂ₛ[R] i, m i) = f.val m :=
  lift_tprod f.val _ m

/-- Underlying multilinear map of `SymmetricPower.liftLinearEquiv.symm g`. -/
@[simp, grind =]
theorem coe_liftLinearEquiv_symm_apply (g : Sym[R] ι M →ₗ[R] N) :
    (liftLinearEquiv.symm g : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) =
      g.compMultilinearMap (tprod R) := rfl

/-- Evaluating `SymmetricPower.liftLinearEquiv.symm g` on `m : ι → M` gives `g (⨂ₛ[R] i, m i)`. -/
@[grind =]
theorem liftLinearEquiv_symm_apply_apply (g : Sym[R] ι M →ₗ[R] N) (m : ι → M) :
    (liftLinearEquiv.symm g : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) m =
      g (⨂ₛ[R] i, m i) := rfl

end UniversalEquiv

/-! ### 2. Canonical reindexing and bijection independence -/

section Reindex

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Canonical `R`-linear equivalence `Sym[R] ι M ≃ₗ[R] Sym[R] ι' M` induced by a bijection
`e : ι ≃ ι'`, sending `⨂ₛ[R] i, m i` to `⨂ₛ[R] i', m (e.symm i')`. -/
noncomputable def reindex {ι ι' : Type u} (e : ι ≃ ι') :
    Sym[R] ι M ≃ₗ[R] Sym[R] ι' M :=
  LinearEquiv.ofLinearMap
    (lift ((tprod R (ι := ι') (M := M)).domDomCongr e.symm)
      (fun σ ↦ (isSymmetric_tprod (R := R) (ι := ι') (M := M)).domDomCongr e.symm σ))
    (lift ((tprod R (ι := ι) (M := M)).domDomCongr e)
      (fun σ ↦ (isSymmetric_tprod (R := R) (ι := ι) (M := M)).domDomCongr e σ))
    (SymmetricPower.ext fun m ↦ by simp)
    (SymmetricPower.ext fun m ↦ by simp)

/-- Explicit characterization of the underlying linear map of `SymmetricPower.reindex`. -/
theorem reindex_def {ι ι' : Type u} (e : ι ≃ ι') :
    (reindex R M e).toLinearMap =
      lift ((tprod R (ι := ι') (M := M)).domDomCongr e.symm)
        (fun σ ↦ (isSymmetric_tprod (R := R) (ι := ι') (M := M)).domDomCongr e.symm σ) := rfl

/-- Action of `SymmetricPower.reindex R M e` on a pure symmetric tensor via `e.symm`. -/
@[simp, grind =]
theorem reindex_tprod {ι ι' : Type u} (e : ι ≃ ι') (m : ι → M) :
    reindex R M e (⨂ₛ[R] i, m i) = ⨂ₛ[R] i', m (e.symm i') :=
  lift_tprod _ _ m

/-- Reindexing commutes with the quotient map `SymmetricPower.mk` from the tensor power. -/
@[simp]
theorem reindex_mk {ι ι' : Type u} (e : ι ≃ ι') (x : ⨂[R] (_ : ι), M) :
    reindex R M e (mk R ι M x) =
      mk R ι' M (PiTensorProduct.reindex R (fun _ : ι ↦ M) e x) := by
  suffices h : (reindex R M e).toLinearMap ∘ₗ mk R ι M =
      mk R ι' M ∘ₗ (PiTensorProduct.reindex R (fun _ : ι ↦ M) e).toLinearMap from
    LinearMap.congr_fun h x
  ext m; simp

/-- Inverse of `SymmetricPower.reindex R M e` equals `SymmetricPower.reindex R M e.symm`. -/
@[simp]
theorem reindex_symm {ι ι' : Type u} (e : ι ≃ ι') :
    (reindex R M e).symm = reindex R M e.symm := rfl

/-- Reindexing along `Equiv.refl ι` is the identity `R`-linear equivalence. -/
@[grind =]
theorem reindex_refl {ι : Type u} :
    reindex R M (Equiv.refl ι) = LinearEquiv.refl R (Sym[R] ι M) := by
  apply LinearEquiv.toLinearMap_injective; ext m; simp

/-- Composition of `SymmetricPower.reindex` equivalences corresponds to `Equiv.trans`. -/
@[simp]
theorem reindex_trans {ι ι' ι'' : Type u} (e : ι ≃ ι') (e' : ι' ≃ ι'') :
    (reindex R M e).trans (reindex R M e') = reindex R M (e.trans e') := by
  apply LinearEquiv.toLinearMap_injective; ext m; simp

/-- Pointwise composition law for `SymmetricPower.reindex`. -/
theorem reindex_apply_reindex {ι ι' ι'' : Type u} (e : ι ≃ ι') (e' : ι' ≃ ι'')
    (x : Sym[R] ι M) :
    reindex R M e' (reindex R M e x) = reindex R M (e.trans e') x :=
  DFunLike.congr_fun (reindex_trans R M e e') x

variable {R M} in
/-- Naturality of `SymmetricPower.reindex` with respect to `SymmetricPower.map` as linear maps. -/
theorem reindex_comp_map {N : Type w} [AddCommMonoid N] [Module R N] {ι ι' : Type u}
    (e : ι ≃ ι') (f : M →ₗ[R] N) :
    (reindex R N e).toLinearMap ∘ₗ map (ι := ι) f =
      map (ι := ι') f ∘ₗ (reindex R M e).toLinearMap := by
  ext m; simp

variable {R M} in
/-- Pointwise naturality of `SymmetricPower.reindex` with respect to `SymmetricPower.map`. -/
theorem reindex_map {N : Type w} [AddCommMonoid N] [Module R N] {ι ι' : Type u}
    (e : ι ≃ ι') (f : M →ₗ[R] N) (x : Sym[R] ι M) :
    reindex R N e (map f x) = map f (reindex R M e x) :=
  LinearMap.congr_fun (reindex_comp_map e f) x

/-- **Bijection independence of symmetric tensor powers**: any two bijections
`e₁, e₂ : ι ≃ ι'` induce the exact same `R`-linear isomorphism `Sym[R] ι M ≃ₗ[R] Sym[R] ι' M`. -/
theorem reindex_eq_reindex {ι ι' : Type u} (e₁ e₂ : ι ≃ ι') :
    reindex R M e₁ = reindex R M e₂ := by
  apply LinearEquiv.toLinearMap_injective
  ext m
  simp only [LinearEquiv.coe_toLinearMap, reindex_tprod]
  let τ : Equiv.Perm ι' := e₂.symm.trans e₁
  have hτ : (fun i' : ι' ↦ m (e₂.symm i')) = fun i' : ι' ↦ m (e₁.symm (τ i')) := by
    funext i'; simp [τ]
  rw [hτ, tprod_equiv τ (fun i' : ι' ↦ m (e₁.symm i'))]

/-- Every permutation `e : Equiv.Perm ι` induces the identity `R`-linear equivalence on
`Sym[R] ι M`. -/
@[simp, grind =]
theorem reindex_perm_eq_refl {ι : Type u} (e : Equiv.Perm ι) :
    reindex R M e = LinearEquiv.refl R (Sym[R] ι M) :=
  (reindex_eq_reindex R M e (Equiv.refl ι)).trans (reindex_refl R M)

/-- Applying `SymmetricPower.reindex R M e` for `e : Equiv.Perm ι` fixes every element. -/
@[grind =]
theorem reindex_perm_apply {ι : Type u} (e : Equiv.Perm ι) (x : Sym[R] ι M) :
    reindex R M e x = x := by
  rw [reindex_perm_eq_refl, LinearEquiv.refl_apply]

end Reindex

end SymmetricPower

/-! ### 3. Functorial equivalences, projectivity, spanning, and low-degree identifications -/

section LinearEquivSymmetricPower

universe u v w z

variable {R ι : Type u} {M : Type v} {N : Type w} {P : Type z}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- An `R`-linear equivalence `e : M ≃ₗ[R] N` induces an `R`-linear equivalence
`e.symmetricPower : Sym[R] ι M ≃ₗ[R] Sym[R] ι N` on symmetric tensor powers. -/
noncomputable def LinearEquiv.symmetricPower (e : M ≃ₗ[R] N) :
    Sym[R] ι M ≃ₗ[R] Sym[R] ι N :=
  LinearEquiv.ofLinearMap (SymmetricPower.map e.toLinearMap)
    (SymmetricPower.map e.symm.toLinearMap)
    (by rw [← SymmetricPower.map_comp, e.comp_symm, SymmetricPower.map_id])
    (by rw [← SymmetricPower.map_comp, e.symm_comp, SymmetricPower.map_id])

/-- Applying `e.symmetricPower` agrees with `SymmetricPower.map e.toLinearMap`. -/
@[grind =]
theorem LinearEquiv.symmetricPower_apply (e : M ≃ₗ[R] N) (x : Sym[R] ι M) :
    e.symmetricPower (ι := ι) x = SymmetricPower.map e.toLinearMap x := rfl

/-- Action of `e.symmetricPower` on a pure symmetric tensor applies `e` slotwise. -/
@[simp, grind =]
theorem LinearEquiv.symmetricPower_tprod (e : M ≃ₗ[R] N) (m : ι → M) :
    e.symmetricPower (⨂ₛ[R] i, m i) = ⨂ₛ[R] i, e (m i) :=
  SymmetricPower.map_tprod e.toLinearMap m

/-- Inverse of `e.symmetricPower` equals `e.symm.symmetricPower`. -/
@[simp, grind =]
theorem LinearEquiv.symmetricPower_symm (e : M ≃ₗ[R] N) :
    (e.symmetricPower (ι := ι)).symm = e.symm.symmetricPower := rfl

/-- `LinearEquiv.refl` induces the identity `R`-linear equivalence on `Sym[R] ι M`. -/
@[simp, grind =]
theorem LinearEquiv.symmetricPower_refl :
    (LinearEquiv.refl R M).symmetricPower (ι := ι) = LinearEquiv.refl R (Sym[R] ι M) :=
  LinearEquiv.toLinearMap_injective SymmetricPower.map_id

/-- `LinearEquiv.symmetricPower` commutes with `LinearEquiv.trans`. -/
@[simp, grind =]
theorem LinearEquiv.symmetricPower_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    (e₁.trans e₂).symmetricPower (ι := ι) = e₁.symmetricPower.trans e₂.symmetricPower :=
  LinearEquiv.toLinearMap_injective <| SymmetricPower.map_comp e₁.toLinearMap e₂.toLinearMap

/-- Coercing `e.symmetricPower` to a linear map recovers `SymmetricPower.map e.toLinearMap`. -/
@[simp, grind =]
theorem LinearEquiv.toLinearMap_symmetricPower (e : M ≃ₗ[R] N) :
    (e.symmetricPower (ι := ι) : Sym[R] ι M →ₗ[R] Sym[R] ι N) =
      SymmetricPower.map e.toLinearMap := rfl

end LinearEquivSymmetricPower

namespace SymmetricPower

section FunctorialAndLowDeg

universe u v w

variable {R ι : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- On a nonempty index type `ι`, `SymmetricPower.map (0 : M →ₗ[R] N) = 0`. -/
@[simp]
theorem map_zero [Nonempty ι] : map (ι := ι) (0 : M →ₗ[R] N) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext m
  simp only [map_tprod, LinearMap.zero_apply]
  exact (tprod R).map_coord_zero i₀ rfl

/-- Over a finite index type `ι`, `SymmetricPower.map` scales `c • f` by `c ^ Fintype.card ι`. -/
theorem map_smul [Fintype ι] (c : R) (f : M →ₗ[R] N) :
    map (ι := ι) (c • f) = c ^ Fintype.card ι • map (ι := ι) f := by
  ext m; simp [(tprod R).map_smul_univ]

/-- If `f : M →ₗ[R] N` is surjective, then `SymmetricPower.map f` is surjective. -/
theorem map_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (map (ι := ι) f) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← span_tprod_eq_top R ι N, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact ⟨⨂ₛ[R] i, Function.surjInv hf (n i), by simp [Function.surjInv_eq hf]⟩

/-- If `g ∘ₗ f = LinearMap.id`, then `map g ∘ₗ map f = LinearMap.id`. -/
theorem map_comp_eq_id {f : M →ₗ[R] N} {g : N →ₗ[R] M} (hfg : g ∘ₗ f = LinearMap.id) :
    map (ι := ι) g ∘ₗ map (ι := ι) f = LinearMap.id := by
  rw [← map_comp, hfg, map_id]

/-- If `f : M →ₗ[R] N` has an `R`-linear left inverse `g : N →ₗ[R] M`, then `SymmetricPower.map f`
is injective. -/
theorem map_injective_of_leftInverse {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hfg : Function.LeftInverse g f) :
    Function.Injective (map (ι := ι) f) :=
  Function.LeftInverse.injective (g := map (ι := ι) g) fun x ↦
    LinearMap.congr_fun (map_comp_eq_id (LinearMap.ext hfg)) x

/-- If `f : M →ₗ[R] N` is bijective, then `SymmetricPower.map f` is bijective. -/
theorem map_bijective {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    Function.Bijective (map (ι := ι) f) :=
  ((LinearEquiv.ofBijective f hf).symmetricPower (ι := ι)).bijective

/-- The range of `SymmetricPower.map f` equals the `R`-submodule spanned by
`{⨂ₛ[R] i, f (m i) | m : ι → M}`. -/
theorem range_map_eq_span (f : M →ₗ[R] N) :
    LinearMap.range (map (ι := ι) f) =
      Submodule.span R (Set.range fun m : ι → M ↦ ⨂ₛ[R] i, f (m i)) := by
  rw [LinearMap.range_eq_map, ← span_tprod_eq_top R ι M, Submodule.map_span, ← Set.range_comp]
  congr 1; ext x; simp

/-- If `ι` is finite and `s ⊆ M` spans `M` over `R`, then the pure symmetric tensors whose
entries all belong to `s` span `Sym[R] ι M` over `R`. -/
theorem span_tprod_of_span_eq_top [Finite ι] {s : Set M} (hs : Submodule.span R s = ⊤) :
    Submodule.span R (tprod R '' {m : ι → M | Set.range m ⊆ s}) = ⊤ := by
  cases nonempty_fintype ι
  classical
  rw [eq_top_iff, ← span_tprod_eq_top R ι M, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have hm : ∀ i : ι, ∃ c : M →₀ R, ↑c.support ⊆ s ∧ ∑ x ∈ c.support, c x • x = m i := fun i ↦
    Submodule.mem_span_set.mp (hs ▸ Submodule.mem_top)
  choose c hc_sub hc_sum using hm
  have h_eq : (⨂ₛ[R] i, m i) = ⨂ₛ[R] i, ∑ x ∈ (c i).support, c i x • x :=
    congrArg (tprod R) (funext fun i ↦ (hc_sum i).symm)
  rw [h_eq, (tprod R).map_sum_finset (fun i x ↦ c i x • x) (fun i ↦ (c i).support)]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  rw [(tprod R).map_smul_univ (fun i ↦ c i (g i)) g]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, ?_, rfl⟩)
  rintro _ ⟨i, rfl⟩
  exact hc_sub i (Finset.mem_coe.mpr ((Fintype.mem_piFinset.mp hg) i))

/-- Over an empty index type `ι`, `Sym[R] ι M` is canonically `R`-linearly isomorphic to `R`. -/
noncomputable def isEmptyEquiv [IsEmpty ι] : Sym[R] ι M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (lift (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : ι ↦ M) (1 : R))
      (fun _ ↦ MultilinearMap.ext fun _ ↦ rfl))
    ((LinearMap.id : R →ₗ[R] R).smulRight (⨂ₛ[R] i : ι, isEmptyElim i))
    (LinearMap.ext fun _ ↦ by simp)
    (SymmetricPower.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply, lift_tprod,
        MultilinearMap.constOfIsEmpty_apply, Function.const_apply, one_smul]
      exact congrArg (tprod R (ι := ι) (M := M)) (funext isEmptyElim))

/-- Explicit underlying linear map of `SymmetricPower.isEmptyEquiv`. -/
theorem isEmptyEquiv_def [IsEmpty ι] :
    (isEmptyEquiv (R := R) (ι := ι) (M := M)).toLinearMap =
      lift (MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : ι ↦ M) (1 : R))
        (fun _ ↦ MultilinearMap.ext fun _ ↦ rfl) := rfl

/-- Over an empty index type `ι`, `SymmetricPower.isEmptyEquiv` sends every pure tensor to `1`. -/
@[simp, grind =]
theorem isEmptyEquiv_tprod [IsEmpty ι] (m : ι → M) :
    isEmptyEquiv (R := R) (ι := ι) (M := M) (⨂ₛ[R] i, m i) = 1 :=
  lift_tprod _ _ m

/-- Inverse of `SymmetricPower.isEmptyEquiv` scales the unique empty pure symmetric tensor. -/
@[simp, grind =]
theorem isEmptyEquiv_symm_apply [IsEmpty ι] (r : R) :
    (isEmptyEquiv (R := R) (ι := ι) (M := M)).symm r = r • ⨂ₛ[R] i : ι, isEmptyElim i := rfl

/-- Naturality of `SymmetricPower.isEmptyEquiv` with respect to `SymmetricPower.map`. -/
@[simp]
theorem isEmptyEquiv_map [IsEmpty ι] (f : M →ₗ[R] N) (x : Sym[R] ι M) :
    isEmptyEquiv (map f x) = isEmptyEquiv x := by
  suffices h : (isEmptyEquiv (R := R) (ι := ι) (M := N)).toLinearMap ∘ₗ map f =
      (isEmptyEquiv (R := R) (ι := ι) (M := M)).toLinearMap from LinearMap.congr_fun h x
  ext m; simp

/-- Over a singleton (`Unique`) index type `ι`, `Sym[R] ι M` is canonically `R`-linearly
isomorphic to `M`, sending `⨂ₛ[R] i, m i` to `m default`. -/
noncomputable def uniqueEquiv [Unique ι] : Sym[R] ι M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap
    (lift
      { toFun := fun m : ι → M ↦ m default
        map_update_add' := fun m i x y ↦ by rw [Unique.eq_default i]; simp
        map_update_smul' := fun m i c x ↦ by rw [Unique.eq_default i]; simp }
      (fun σ ↦ MultilinearMap.ext fun m ↦ by simp [Unique.eq_default (σ default)]))
    { toFun := fun x ↦ ⨂ₛ[R] (_ : ι), x
      map_add' := fun x y ↦ by
        have h1 : Function.update (fun _ : ι ↦ x) default (x + y) = fun _ : ι ↦ x + y :=
          funext fun i ↦ by rw [Unique.eq_default i]; simp
        have h2 : Function.update (fun _ : ι ↦ x) default y = fun _ : ι ↦ y :=
          funext fun i ↦ by rw [Unique.eq_default i]; simp
        have h := (tprod R (ι := ι) (M := M)).map_update_add (fun _ : ι ↦ x) default x y
        rwa [h1, Function.update_eq_self, h2] at h
      map_smul' := fun c x ↦ by
        have h1 : Function.update (fun _ : ι ↦ x) default (c • x) = fun _ : ι ↦ c • x :=
          funext fun i ↦ by rw [Unique.eq_default i]; simp
        have h := (tprod R (ι := ι) (M := M)).map_update_smul (fun _ : ι ↦ x) default c x
        rwa [h1, Function.update_eq_self] at h }
    (LinearMap.ext fun _ ↦ by simp)
    (SymmetricPower.ext fun m ↦ by
      simp only [LinearMap.comp_apply, lift_tprod, MultilinearMap.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply]
      exact congrArg (tprod R) (funext fun i ↦ congrArg m (Unique.eq_default i).symm))

/-- Explicit inverse formula of `SymmetricPower.uniqueEquiv`. -/
theorem uniqueEquiv_def [Unique ι] :
    (uniqueEquiv (R := R) (ι := ι) (M := M)).symm.toFun = fun x ↦ ⨂ₛ[R] (_ : ι), x := rfl

/-- Over a `Unique` index type `ι`, `SymmetricPower.uniqueEquiv` evaluates at `default`. -/
@[simp, grind =]
theorem uniqueEquiv_tprod [Unique ι] (m : ι → M) :
    uniqueEquiv (R := R) (ι := ι) (M := M) (⨂ₛ[R] i, m i) = m default :=
  lift_tprod _ _ m

/-- Inverse of `SymmetricPower.uniqueEquiv` sends `x` to the singleton pure symmetric tensor. -/
@[simp, grind =]
theorem uniqueEquiv_symm_apply [Unique ι] (x : M) :
    (uniqueEquiv (R := R) (ι := ι) (M := M)).symm x = ⨂ₛ[R] (_ : ι), x := rfl

/-- Naturality of `SymmetricPower.uniqueEquiv` with respect to `SymmetricPower.map`. -/
@[simp]
theorem uniqueEquiv_map [Unique ι] (f : M →ₗ[R] N) (x : Sym[R] ι M) :
    uniqueEquiv (map f x) = f (uniqueEquiv x) := by
  suffices h : (uniqueEquiv (R := R) (ι := ι) (M := N)).toLinearMap ∘ₗ map f =
      f ∘ₗ (uniqueEquiv (R := R) (ι := ι) (M := M)).toLinearMap from LinearMap.congr_fun h x
  ext m; simp

end FunctorialAndLowDeg

section FreeAndProjective

universe v

variable {R ι : Type} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Over a finite index type `ι`, `Sym[R] ι M` is free over `R` whenever `M` is free over `R`. -/
instance free_of_finite [Finite ι] [Module.Free R M] : Module.Free R (Sym[R] ι M) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact Module.Free.of_equiv (reindex R M e).symm

/-- Over a finite index type `ι`, `Sym[R] ι M` is projective over `R` whenever `M` is projective
over `R`. -/
instance instProjective [Finite ι] [Module.Projective R M] :
    Module.Projective R (Sym[R] ι M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  exact Module.Projective.of_split (map (ι := ι) s)
    (map (ι := ι) (Finsupp.linearCombination R id)) (map_comp_eq_id hs)

/-- The `n`-th symmetric tensor power `Sym[R]^n M` of a projective `R`-module `M` is projective. -/
instance instProjectiveFin (n : ℕ) [Module.Projective R M] :
    Module.Projective R (Sym[R]^n M) :=
  inferInstance

end FreeAndProjective

/-! ### 4. Right-exactness and quotient presentation of symmetric tensor powers -/

section KerMapSpanSemiring

universe u u₁ v w

variable {R : Type u} [CommSemiring R] {U : Type u₁} {M : Type v} {P : Type w}
variable [AddCommMonoid U] [Module R U] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P]

/-- The `R`-submodule `K_ι(f) ≤ Sym[R] ι M` spanned by all pure symmetric tensors `⨂ₛ[R] j, m j`
for which at least one slot `m i` belongs to `LinearMap.range f`. -/
noncomputable def kerMapSpan (f : U →ₗ[R] M) (ι : Type u) : Submodule R (Sym[R] ι M) :=
  Submodule.span R {x | ∃ (m : ι → M) (i : ι), m i ∈ LinearMap.range f ∧ (⨂ₛ[R] j, m j) = x}

/-- Explicit generator-span definition of `SymmetricPower.kerMapSpan`. -/
theorem kerMapSpan_def (f : U →ₗ[R] M) (ι : Type u) :
    kerMapSpan f ι =
      Submodule.span R
        {x | ∃ (m : ι → M) (i : ι), m i ∈ LinearMap.range f ∧ (⨂ₛ[R] j, m j) = x} := rfl

/-- Any pure symmetric tensor `⨂ₛ[R] j, m j` having `m i ∈ LinearMap.range f` at some `i : ι`
lies in `SymmetricPower.kerMapSpan f ι`. -/
theorem tprod_mem_kerMapSpan_of_mem_range {ι : Type u} {f : U →ₗ[R] M} {m : ι → M} (i : ι)
    (hi : m i ∈ LinearMap.range f) :
    (⨂ₛ[R] j, m j) ∈ kerMapSpan f ι :=
  Submodule.subset_span ⟨m, i, hi, rfl⟩

/-- Whenever `g ∘ₗ f = 0`, `SymmetricPower.kerMapSpan f ι` is contained in
`LinearMap.ker (SymmetricPower.map g)`. -/
theorem kerMapSpan_le_ker_map_of_comp_eq_zero {ι : Type u} {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : g ∘ₗ f = 0) :
    kerMapSpan f ι ≤ LinearMap.ker (map (ι := ι) g) := by
  rw [kerMapSpan_def, Submodule.span_le]
  rintro _ ⟨m, i, ⟨u, hu⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_tprod]
  refine (tprod R).map_coord_zero i ?_
  rw [← hu]
  simpa using LinearMap.congr_fun hfg u

end KerMapSpanSemiring

section ConsMulTensorSemiring

universe u₁ v

variable {R : Type} [CommSemiring R] {U : Type u₁} {M : Type v}
variable [AddCommMonoid U] [Module R U] [AddCommMonoid M] [Module R M]

/-- The canonical `R`-linear map `U ⊗[R] Sym[R]^k M →ₗ[R] Sym[R]^(k + 1) M` sending `u ⊗ₜ x` to
`SymmetricPower.consMul R M k (f u) x` (prepending `f u` to every pure symmetric tensor). -/
noncomputable def consMulTensor (f : U →ₗ[R] M) (k : ℕ) :
    U ⊗[R] Sym[R]^k M →ₗ[R] Sym[R]^(k + 1) M :=
  TensorProduct.lift (consMul R M k ∘ₗ f)

/-- Explicit `TensorProduct.lift` definition of `SymmetricPower.consMulTensor`. -/
theorem consMulTensor_def (f : U →ₗ[R] M) (k : ℕ) :
    consMulTensor f k = TensorProduct.lift (consMul R M k ∘ₗ f) := rfl

/-- Evaluation of `SymmetricPower.consMulTensor f k` on a pure tensor `u ⊗ₜ x`. -/
@[simp, grind =]
theorem consMulTensor_tmul (f : U →ₗ[R] M) (k : ℕ) (u : U) (x : Sym[R]^k M) :
    consMulTensor f k (u ⊗ₜ[R] x) = consMul R M k (f u) x := rfl

/-- Action of `SymmetricPower.consMulTensor` on `u ⊗ₜ (⨂ₛ[R] j, v j)`, prepending `f u` to `v`. -/
theorem consMulTensor_tmul_tprod (f : U →ₗ[R] M) (k : ℕ) (u : U) (v : Fin k → M) :
    consMulTensor f k (u ⊗ₜ[R] (⨂ₛ[R] j, v j)) =
      ⨂ₛ[R] j, (Fin.cons (f u) v : Fin (k + 1) → M) j :=
  consMul_tprod k (f u) v

/-- The image of `SymmetricPower.consMulTensor f k` equals
`SymmetricPower.kerMapSpan f (Fin (k + 1))`. -/
theorem range_consMulTensor_eq_kerMapSpan (f : U →ₗ[R] M) (k : ℕ) :
    LinearMap.range (consMulTensor f k) = kerMapSpan f (Fin (k + 1)) := by
  apply le_antisymm
  · rw [LinearMap.range_le_iff_comap, eq_top_iff, ← TensorProduct.span_tmul_eq_top,
      Submodule.span_le]
    rintro _ ⟨u, y, rfl⟩
    change consMul R M k (f u) y ∈ kerMapSpan f (Fin (k + 1))
    refine LinearMap.apply_mem_of_forall_symmetricPower_tprod (consMul R M k (f u))
      (kerMapSpan f (Fin (k + 1))) (fun v ↦ ?_) y
    rw [consMul_tprod]
    exact tprod_mem_kerMapSpan_of_mem_range 0 ⟨u, rfl⟩
  · rw [kerMapSpan_def, Submodule.span_le]
    rintro _ ⟨m, i, ⟨u, hu⟩, rfl⟩
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
    let m' : Fin (k + 1) → M := m ∘ σ
    have hm'0 : m' 0 = f u := by simp [m', σ, hu]
    refine ⟨u ⊗ₜ[R] (⨂ₛ[R] j, Fin.tail m' j), ?_⟩
    rw [consMulTensor_tmul_tprod, ← hm'0, Fin.cons_self_tail]
    exact tprod_equiv σ m

end ConsMulTensorSemiring

section RightExactRing

universe u u₁ v w

variable {R ι : Type u} [CommRing R] {U : Type u₁} {M : Type v} {P : Type w}
variable [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

private theorem mkQ_kerMapSpan_update_eq {f : U →ₗ[R] M} [DecidableEq ι] (v : ι → M) (i : ι)
    {x y : M} (hxy : x - y ∈ LinearMap.range f) :
    (kerMapSpan f ι).mkQ (⨂ₛ[R] j, Function.update v i x j) =
      (kerMapSpan f ι).mkQ (⨂ₛ[R] j, Function.update v i y j) := by
  have hx : x = y + (x - y) := (add_sub_cancel y x).symm
  have hadd := (tprod R (ι := ι) (M := M)).map_update_add v i y (x - y)
  rw [← hx] at hadd
  have hmem : (⨂ₛ[R] j, Function.update v i (x - y) j) ∈ kerMapSpan f ι :=
    tprod_mem_kerMapSpan_of_mem_range i (by simpa using hxy)
  have hzero : (kerMapSpan f ι).mkQ (⨂ₛ[R] j, Function.update v i (x - y) j) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_mkQ (kerMapSpan f ι)).symm ▸ hmem)
  rw [show (⨂ₛ[R] j, Function.update v i x j) =
      (⨂ₛ[R] j, Function.update v i y j) + (⨂ₛ[R] j, Function.update v i (x - y) j) from hadd,
    map_add, hzero, add_zero]

private noncomputable def rightExactSectionMultilinear {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    MultilinearMap (RingHom.id R) (fun _ : ι ↦ P) (Sym[R] ι M ⧸ kerMapSpan f ι) where
  toFun p := (kerMapSpan f ι).mkQ (⨂ₛ[R] j, Function.surjInv hg (p j))
  map_update_add' {dec} p i x y := by
    classical
    obtain rfl : dec = Classical.decEq ι := Subsingleton.elim _ _
    let s := Function.surjInv hg
    have hs : ∀ z, g (s z) = z := Function.surjInv_eq hg
    have hdiff : s (x + y) - (s x + s y) ∈ LinearMap.range f :=
      (hfg _).mp (by rw [map_sub, map_add, hs, hs, hs, sub_self])
    have hcomp : ∀ z : P,
        (fun j : ι ↦ s (Function.update p i z j)) = Function.update (s ∘ p) i (s z) := fun z ↦
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [hcomp (x + y), hcomp x, hcomp y, mkQ_kerMapSpan_update_eq (s ∘ p) i hdiff, ← map_add,
      ← (tprod R (ι := ι) (M := M)).map_update_add (s ∘ p) i (s x) (s y)]
  map_update_smul' {dec} p i c x := by
    classical
    obtain rfl : dec = Classical.decEq ι := Subsingleton.elim _ _
    let s := Function.surjInv hg
    have hs : ∀ z, g (s z) = z := Function.surjInv_eq hg
    have hdiff : s (c • x) - c • s x ∈ LinearMap.range f :=
      (hfg _).mp (by rw [map_sub, g.map_smul, hs, hs, sub_self])
    have hcomp : ∀ z : P,
        (fun j : ι ↦ s (Function.update p i z j)) = Function.update (s ∘ p) i (s z) := fun z ↦
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [hcomp (c • x), hcomp x, mkQ_kerMapSpan_update_eq (s ∘ p) i hdiff,
      ← (kerMapSpan f ι).mkQ.map_smul,
      ← (tprod R (ι := ι) (M := M)).map_update_smul (s ∘ p) i c (s x)]

private theorem isSymmetric_rightExactSectionMultilinear {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (rightExactSectionMultilinear (ι := ι) hfg hg).IsSymmetric :=
  MultilinearMap.isSymmetric_iff.mpr fun σ p ↦
    congrArg (kerMapSpan f ι).mkQ (tprod_equiv σ (Function.surjInv hg ∘ p))

/-- **Bourbaki's right-exactness theorem for symmetric tensor powers**: if
`U →[f] M →[g] P → 0` is an exact sequence of `R`-modules over a commutative ring `R` and `ι`
is finite, then `LinearMap.ker (SymmetricPower.map g) = SymmetricPower.kerMapSpan f ι`. -/
theorem ker_map_eq_kerMapSpan_of_exact [Finite ι] {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    LinearMap.ker (map (ι := ι) g) = kerMapSpan f ι := by
  apply le_antisymm
  · cases nonempty_fintype ι
    classical
    let q := (kerMapSpan f ι).mkQ
    let s := Function.surjInv hg
    let Ψ : Sym[R] ι P →ₗ[R] (Sym[R] ι M ⧸ kerMapSpan f ι) :=
      lift (rightExactSectionMultilinear (ι := ι) hfg hg)
        (fun σ ↦ isSymmetric_rightExactSectionMultilinear (ι := ι) hfg hg σ)
    have hΨg : Ψ ∘ₗ map (ι := ι) g = q := by
      refine SymmetricPower.ext fun m ↦ ?_
      rw [LinearMap.comp_apply, map_tprod, lift_tprod]
      dsimp only [rightExactSectionMultilinear, MultilinearMap.coe_mk]
      have hstep : ∀ A : Finset ι,
          q (⨂ₛ[R] j, if j ∈ A then s (g (m j)) else m j) = q (⨂ₛ[R] j, m j) := fun A ↦ by
        induction A using Finset.induction with
        | empty => simp
        | insert i A hi ih =>
          let v : ι → M := fun j ↦ if j ∈ A then s (g (m j)) else m j
          have hv_ins : (fun j : ι ↦ if j ∈ insert i A then s (g (m j)) else m j) =
              Function.update v i (s (g (m i))) :=
            funext fun j ↦ by by_cases hj : j = i <;> simp [v, hj]
          have hv_base : v = Function.update v i (m i) :=
            funext fun j ↦ by by_cases hj : j = i <;> simp [v, hj, hi]
          have hdiff : s (g (m i)) - m i ∈ LinearMap.range f :=
            (hfg _).mp (by rw [map_sub, Function.surjInv_eq hg, sub_self])
          rw [hv_ins, mkQ_kerMapSpan_update_eq v i hdiff, ← hv_base, ih]
      simpa [q, s] using hstep Finset.univ
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hqx : q x = 0 := by rw [← LinearMap.congr_fun hΨg x, LinearMap.comp_apply, hx, Ψ.map_zero]
    exact (Submodule.Quotient.mk_eq_zero (kerMapSpan f ι)).mp hqx
  · exact kerMapSpan_le_ker_map_of_comp_eq_zero hfg.linearMap_comp_eq_zero

/-- Canonical `R`-linear equivalence `(Sym[R] ι M ⧸ kerMapSpan f ι) ≃ₗ[R] Sym[R] ι P` induced
by a right-exact sequence `U →[f] M →[g] P → 0` over a commutative ring `R` for finite `ι`. -/
noncomputable def quotientKerMapEquiv [Finite ι] {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (Sym[R] ι M ⧸ kerMapSpan f ι) ≃ₗ[R] Sym[R] ι P :=
  (Submodule.quotEquivOfEq (kerMapSpan f ι) (LinearMap.ker (map (ι := ι) g))
    (ker_map_eq_kerMapSpan_of_exact hfg hg).symm).trans
    ((map (ι := ι) g).quotKerEquivOfSurjective (map_surjective hg))

/-- Explicit quotient-equivalence definition of `SymmetricPower.quotientKerMapEquiv`. -/
theorem quotientKerMapEquiv_def [Finite ι] {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    quotientKerMapEquiv (ι := ι) hfg hg =
      (Submodule.quotEquivOfEq (kerMapSpan f ι) (LinearMap.ker (map (ι := ι) g))
        (ker_map_eq_kerMapSpan_of_exact hfg hg).symm).trans
        ((map (ι := ι) g).quotKerEquivOfSurjective (map_surjective hg)) := rfl

/-- Action of `SymmetricPower.quotientKerMapEquiv` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientKerMapEquiv_mk [Finite ι] {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (x : Sym[R] ι M) :
    quotientKerMapEquiv (ι := ι) hfg hg (Submodule.Quotient.mk x) = map g x := rfl

/-- Action of `(SymmetricPower.quotientKerMapEquiv hfg hg).symm` on a pure symmetric tensor. -/
@[simp]
theorem quotientKerMapEquiv_symm_tprod [Finite ι] {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (p : ι → P) :
    (quotientKerMapEquiv (ι := ι) hfg hg).symm (⨂ₛ[R] i, p i) =
      Submodule.Quotient.mk (⨂ₛ[R] i, Function.surjInv hg (p i)) := by
  apply (quotientKerMapEquiv (ι := ι) hfg hg).injective
  simp [Function.surjInv_eq hg]

/-- Evaluating `(quotientKerMapEquiv hfg hg).symm` on `⨂ₛ[R] i, g (m i)` recovers the quotient
class of `⨂ₛ[R] i, m i`. -/
theorem quotientKerMapEquiv_symm_map_tprod [Finite ι] {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (m : ι → M) :
    (quotientKerMapEquiv (ι := ι) hfg hg).symm (⨂ₛ[R] i, g (m i)) =
      Submodule.Quotient.mk (⨂ₛ[R] i, m i) := by
  apply (quotientKerMapEquiv (ι := ι) hfg hg).injective
  rw [LinearEquiv.apply_symm_apply, quotientKerMapEquiv_mk, map_tprod]

end RightExactRing

section ExactConsMulTensor

universe u₁ v w

variable {R : Type} [CommRing R] {U : Type u₁} {M : Type v} {P : Type w}
variable [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

/-- For any right-exact sequence `U →[f] M →[g] P → 0` over a commutative ring `R` and any
`k : ℕ`, the sequence
`U ⊗[R] Sym[R]^k M →[consMulTensor f k] Sym[R]^(k + 1) M →[map g] Sym[R]^(k + 1) P` is exact. -/
theorem exact_consMulTensor_map {k : ℕ} {f : U →ₗ[R] M} {g : M →ₗ[R] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (consMulTensor f k) (map (ι := Fin (k + 1)) g) :=
  LinearMap.exact_iff.mpr <|
    (ker_map_eq_kerMapSpan_of_exact hfg hg).trans (range_consMulTensor_eq_kerMapSpan f k).symm

end ExactConsMulTensor

end SymmetricPower

end
