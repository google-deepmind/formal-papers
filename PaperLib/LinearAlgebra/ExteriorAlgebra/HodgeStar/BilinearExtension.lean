module

public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.RingTheory.KoszulComplex.Basic

import TauCeti.Order.Hom.PowersetCard

/-!
# Induced Bilinear Forms, Creation–Contraction Adjointness, and Lagrange–Pythagoras Identities

For a commutative ring `R`, an `R`-module `M`, and `B : LinearMap.BilinForm R M`, this module
constructs the orthogonal graded extension `B.exteriorAlgebra` on `ExteriorAlgebra R M`, establishes
Gram determinant evaluation, flip/symmetry preservation, and finite-free bijectivity, and proves
creation–contraction adjointness, the universal Lagrange decomposition, the Pythagorean quadratic
identity, and the orthonormal factorial tuple-sum formula.

## Main declarations

- `ExteriorAlgebra.ι_mul_contractLeft_add`
- `LinearMap.BilinForm.exteriorAlgebra`, `LinearMap.BilinForm.exteriorAlgebra_def`,
  `LinearMap.BilinForm.exteriorAlgebra_coe_same`, `LinearMap.BilinForm.exteriorAlgebra_of_mem_ne`,
  `LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti`,
  `LinearMap.BilinForm.exteriorAlgebra_ιMulti_ιMulti`, `LinearMap.IsSymm.exteriorPower`,
  `LinearMap.IsSymm.exteriorAlgebra`, `LinearMap.BilinForm.bijective_exteriorAlgebra`
- `LinearMap.BilinForm.exteriorAlgebra_ι_mul_left`,
  `LinearMap.BilinForm.exteriorAlgebra_ι_mul_right`,
  `LinearMap.BilinForm.exteriorPower_wedgeLeft_left`,
  `LinearMap.BilinForm.exteriorPower_wedgeLeft_right`,
  `LinearMap.BilinForm.exteriorAlgebra_mul_self_eq_add_contractLeft`,
  `LinearMap.BilinForm.exteriorAlgebra_ιMulti_self_of_orthogonal`,
  `LinearMap.BilinForm.factorial_smul_exteriorPower_eq_sum_tuples`
-/

@[expose] public section

open scoped DirectSum

namespace ExteriorAlgebra

section Lagrange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Universal Lagrange decomposition** on `ExteriorAlgebra R M`: for every `u : M`,
`φ : Module.Dual R M`, and `ω : ExteriorAlgebra R M`,
`ι R u * contractLeft φ ω + contractLeft φ (ι R u * ω) = φ u • ω`. -/
theorem ι_mul_contractLeft_add (u : M) (φ : Module.Dual R M) (ω : ExteriorAlgebra R M) :
    ι R u * CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ ω +
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ (ι R u * ω) =
      φ u • ω := by
  rw [CliffordAlgebra.contractLeft_ι_mul, add_sub_cancel]

private theorem proj_coe_eq_zero_of_ne {k l : ℕ} (hkl : k ≠ l) (y : ⋀[R]^l M) :
    TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k (y : ExteriorAlgebra R M) = 0 :=
  TauCeti.homogeneousProj_apply_of_mem_ne (fun i : ℕ ↦ ⋀[R]^i M) y.property hkl.symm

private theorem sum_coe_proj_finrank [Module.Free R M] [Module.Finite R M]
    (ω : ExteriorAlgebra R M) :
    ∑ k : Fin (Module.finrank R M + 1),
      (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k ω : ExteriorAlgebra R M) = ω := by
  let L : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
    ∑ k : Fin (Module.finrank R M + 1),
      (⋀[R]^(k : ℕ) M).subtype ∘ₗ TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k
  rw [show ∀ z, ∑ k : Fin (Module.finrank R M + 1),
      (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k z : ExteriorAlgebra R M) = L z from
    fun z ↦ by simp [L]]
  induction ω using DirectSum.Decomposition.inductionOn (fun p : ℕ ↦ ⋀[R]^p M) with
  | zero => simp
  | add _ _ iha ihb => rw [map_add, iha, ihb]
  | @homogeneous p x =>
    by_cases hp : p ≤ Module.finrank R M
    · simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [Finset.sum_eq_single ⟨p, Nat.lt_succ_of_le hp⟩]
      · rw [TauCeti.homogeneousProj_apply_of_mem (fun i : ℕ ↦ ⋀[R]^i M) x.property]
      · exact fun k _ hk ↦ by
          rw [proj_coe_eq_zero_of_ne (fun h ↦ hk (Fin.ext h)) x, ZeroMemClass.coe_zero]
      · exact fun hk₀ ↦ (hk₀ (Finset.mem_univ _)).elim
    · rw [exteriorPower.eq_zero_of_finrank_lt p (by omega) x, ZeroMemClass.coe_zero, map_zero]

end Lagrange

end ExteriorAlgebra

namespace LinearMap.BilinForm

section GradedExtension

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M)

/-- **Orthogonal graded bilinear form on `ExteriorAlgebra R M`**: extends `B : BilinForm R M`
across `ExteriorAlgebra R M ≃ ⨁ k : ℕ, ⋀[R]^k M` via `B.exteriorPower k` on each degree. -/
noncomputable def exteriorAlgebra : LinearMap.BilinForm R (_root_.ExteriorAlgebra R M) :=
  DirectSum.toModule R ℕ (Module.Dual R (_root_.ExteriorAlgebra R M))
    (fun k ↦ (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k).dualMap ∘ₗ
      B.exteriorPower k) ∘ₗ
    (DirectSum.decomposeLinearEquiv (fun k : ℕ ↦ ⋀[R]^k M)).toLinearMap

/-- Definitional unfolding of `LinearMap.BilinForm.exteriorAlgebra`. -/
theorem exteriorAlgebra_def :
    B.exteriorAlgebra =
      DirectSum.toModule R ℕ (Module.Dual R (_root_.ExteriorAlgebra R M))
        (fun k ↦ (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k).dualMap ∘ₗ
          B.exteriorPower k) ∘ₗ
        (DirectSum.decomposeLinearEquiv (fun k : ℕ ↦ ⋀[R]^k M)).toLinearMap := rfl

/-- Evaluation of `B.exteriorAlgebra` over the graded `DFinsupp.support` via `proj`. -/
theorem exteriorAlgebra_apply_proj_support [∀ i (x : ⋀[R]^i M), Decidable (x ≠ 0)]
    (ω η : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra ω η = ∑ k ∈ (DirectSum.decompose (fun k : ℕ ↦ ⋀[R]^k M) ω).support,
      B.exteriorPower k (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k ω)
        (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k η) := by
  simp only [exteriorAlgebra_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply]
  change (DFinsupp.lsum ℕ
    (fun k ↦ (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k).dualMap ∘ₗ B.exteriorPower k)
    (DirectSum.decompose (fun k : ℕ ↦ ⋀[R]^k M) ω)) η = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.dualMap_apply,
      TauCeti.homogeneousProj_apply]

/-- Evaluation of `B.exteriorAlgebra` directly in terms of `DirectSum.decompose`. -/
theorem exteriorAlgebra_apply_support [∀ i (x : ⋀[R]^i M), Decidable (x ≠ 0)]
    (ω η : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra ω η = ∑ k ∈ (DirectSum.decompose (fun k : ℕ ↦ ⋀[R]^k M) ω).support,
      B.exteriorPower k (DirectSum.decompose (fun i : ℕ ↦ ⋀[R]^i M) ω k)
        (DirectSum.decompose (fun i : ℕ ↦ ⋀[R]^i M) η k) := by
  rw [B.exteriorAlgebra_apply_proj_support]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [TauCeti.homogeneousProj_apply, TauCeti.homogeneousProj_apply]

/-- Evaluation of `B.exteriorAlgebra ω η` over any `Finset ℕ` outside which `homogeneousProj`
vanishes. -/
theorem exteriorAlgebra_eq_sum_of_proj_eq_zero (ω η : _root_.ExteriorAlgebra R M) {S : Finset ℕ}
    (hS : ∀ k ∉ S, TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k ω = 0) :
    B.exteriorAlgebra ω η = ∑ k ∈ S,
      B.exteriorPower k (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k ω)
        (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k η) := by
  classical
  rw [B.exteriorAlgebra_apply_proj_support]
  refine Finset.sum_subset (fun k hk ↦ by_contra fun hkS ↦ (DFinsupp.mem_support_toFun _ _).mp hk
    ((TauCeti.homogeneousProj_apply (fun i : ℕ ↦ ⋀[R]^i M) k ω).symm.trans (hS k hkS)))
    fun k _ hk ↦ ?_
  rw [TauCeti.homogeneousProj_apply, DFinsupp.notMem_support_iff.mp hk, map_zero,
    LinearMap.zero_apply]

/-- Pairing `(x : ⋀[R]^k M)` on the left projects the right multivector onto degree `k`. -/
theorem exteriorAlgebra_coe_left {k : ℕ} (x : ⋀[R]^k M) (η : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra (x : _root_.ExteriorAlgebra R M) η =
      B.exteriorPower k x (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k η) := by
  simp only [exteriorAlgebra_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.dualMap_apply]

/-- On homogeneous elements of the same degree `k`, `B.exteriorAlgebra` agrees with
`B.exteriorPower k`. -/
@[simp, grind =]
theorem exteriorAlgebra_coe_same {k : ℕ} (x y : ⋀[R]^k M) :
    B.exteriorAlgebra (x : _root_.ExteriorAlgebra R M) (y : _root_.ExteriorAlgebra R M) =
      B.exteriorPower k x y := by
  rw [B.exteriorAlgebra_coe_left,
    TauCeti.homogeneousProj_apply_of_mem (fun i : ℕ ↦ ⋀[R]^i M) y.property]

/-- Membership form of homogeneous block agreement on `⋀[R]^k M`. -/
theorem exteriorAlgebra_of_mem_same {k : ℕ} {ω η : _root_.ExteriorAlgebra R M}
    (hω : ω ∈ ⋀[R]^k M) (hη : η ∈ ⋀[R]^k M) :
    B.exteriorAlgebra ω η = B.exteriorPower k ⟨ω, hω⟩ ⟨η, hη⟩ :=
  B.exteriorAlgebra_coe_same ⟨ω, hω⟩ ⟨η, hη⟩

/-- Homogeneous elements of distinct exterior degrees `k ≠ l` are `B.exteriorAlgebra`-orthogonal. -/
theorem exteriorAlgebra_coe_ne {k l : ℕ} (hkl : k ≠ l) (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    B.exteriorAlgebra (x : _root_.ExteriorAlgebra R M) (y : _root_.ExteriorAlgebra R M) = 0 := by
  rw [B.exteriorAlgebra_coe_left, _root_.ExteriorAlgebra.proj_coe_eq_zero_of_ne hkl, map_zero]

/-- Membership form of homogeneous degree orthogonality for `k ≠ l`. -/
theorem exteriorAlgebra_of_mem_ne {k l : ℕ} (hkl : k ≠ l) {ω η : _root_.ExteriorAlgebra R M}
    (hω : ω ∈ ⋀[R]^k M) (hη : η ∈ ⋀[R]^l M) : B.exteriorAlgebra ω η = 0 :=
  B.exteriorAlgebra_coe_ne hkl ⟨ω, hω⟩ ⟨η, hη⟩

/-- Pairing `(y : ⋀[R]^l M)` on the right projects the left multivector onto degree `l`. -/
theorem exteriorAlgebra_coe_right {l : ℕ} (ω : _root_.ExteriorAlgebra R M) (y : ⋀[R]^l M) :
    B.exteriorAlgebra ω (y : _root_.ExteriorAlgebra R M) =
      B.exteriorPower l (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) l ω) y := by
  induction ω using DirectSum.Decomposition.inductionOn (fun k : ℕ ↦ ⋀[R]^k M) with
  | zero => simp
  | add _ _ iha ihb =>
    rw [map_add, LinearMap.add_apply, iha, ihb, map_add, map_add, LinearMap.add_apply]
  | @homogeneous k x =>
    by_cases hkl : k = l
    · subst hkl
      rw [B.exteriorAlgebra_coe_same,
        TauCeti.homogeneousProj_apply_of_mem (fun i : ℕ ↦ ⋀[R]^i M) x.property]
    · rw [B.exteriorAlgebra_coe_ne hkl,
        _root_.ExteriorAlgebra.proj_coe_eq_zero_of_ne (Ne.symm hkl), map_zero, LinearMap.zero_apply]

/-- **Gram determinant formula on `⋀[R]^k M`**: `B.exteriorPower k (ιMulti R k v) (ιMulti R k w) =
det (B (v i) (w j))`. -/
@[grind =]
theorem exteriorPower_ιMulti_ιMulti (k : ℕ) (v w : Fin k → M) :
    B.exteriorPower k (exteriorPower.ιMulti R k v) (exteriorPower.ιMulti R k w) =
      Matrix.det (Matrix.of fun i j : Fin k ↦ B (v i) (w j)) := by
  rw [bilinForm_ιMulti_ιMulti, ← Matrix.det_transpose]; rfl

/-- **Gram determinant formula on `ExteriorAlgebra R M`**:
`B.exteriorAlgebra (ιMulti R k v) (ιMulti R k w) = det (B (v i) (w j))`. -/
@[simp, grind =]
theorem exteriorAlgebra_ιMulti_ιMulti (k : ℕ) (v w : Fin k → M) :
    B.exteriorAlgebra (_root_.ExteriorAlgebra.ιMulti R k v) (_root_.ExteriorAlgebra.ιMulti R k w) =
      Matrix.det (Matrix.of fun i j : Fin k ↦ B (v i) (w j)) := by
  rw [← exteriorPower.ιMulti_apply_coe, ← exteriorPower.ιMulti_apply_coe,
    B.exteriorAlgebra_coe_same, B.exteriorPower_ιMulti_ιMulti]

/-- On degree-`0` scalars, `B.exteriorAlgebra` multiplies the scalar values. -/
@[simp, grind =]
theorem exteriorAlgebra_algebraMap (r s : R) :
    B.exteriorAlgebra (algebraMap R (_root_.ExteriorAlgebra R M) r)
        (algebraMap R (_root_.ExteriorAlgebra R M) s) = r * s := by
  have h0 : ∀ t : R, algebraMap R (_root_.ExteriorAlgebra R M) t =
      t • _root_.ExteriorAlgebra.ιMulti R 0 ![] := fun t ↦ by simp [Algebra.algebraMap_eq_smul_one]
  simp only [h0, map_smul, LinearMap.smul_apply, smul_eq_mul, B.exteriorAlgebra_ιMulti_ιMulti,
    Matrix.det_fin_zero, mul_one, mul_comm s r]

/-- Normalization `B.exteriorAlgebra 1 1 = 1` on the algebra unit `1`. -/
@[simp, grind =]
theorem exteriorAlgebra_one_one : B.exteriorAlgebra 1 1 = 1 := by
  simpa using B.exteriorAlgebra_algebraMap 1 1

/-- On degree-`1` generators `ι R u` and `ι R v`, `B.exteriorAlgebra` recovers `B u v`. -/
@[simp, grind =]
theorem exteriorAlgebra_ι_ι (u v : M) :
    B.exteriorAlgebra (_root_.ExteriorAlgebra.ι R u) (_root_.ExteriorAlgebra.ι R v) = B u v := by
  have h1 : ∀ m : M, _root_.ExteriorAlgebra.ι R m = _root_.ExteriorAlgebra.ιMulti R 1 ![m] :=
    fun m ↦ by simp [_root_.ExteriorAlgebra.ιMulti_succ_apply]
  rw [h1 u, h1 v, B.exteriorAlgebra_ιMulti_ιMulti, Matrix.det_fin_one]; simp

/-- Flipping the induced bilinear form `B.exteriorPower k` agrees with inducing from `B.flip`. -/
@[simp, grind =]
theorem flip_exteriorPower (k : ℕ) :
    (B.exteriorPower k).flip = LinearMap.BilinForm.exteriorPower B.flip k := by
  apply exteriorPower.linearMap_ext; ext v w
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.flip_apply, exteriorPower_ιMulti_ιMulti]
  rw [← Matrix.det_transpose]; rfl

/-- Flipping `B.exteriorAlgebra` agrees with the orthogonal graded extension of `B.flip`. -/
@[simp, grind =]
theorem flip_exteriorAlgebra :
    B.exteriorAlgebra.flip = LinearMap.BilinForm.exteriorAlgebra B.flip := by
  refine LinearMap.ext fun ω ↦ LinearMap.ext fun η ↦ ?_
  induction ω using DirectSum.Decomposition.inductionOn (fun k : ℕ ↦ ⋀[R]^k M) with
  | zero => simp
  | add _ _ iha ihb =>
    simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply] at iha ihb ⊢; rw [iha, ihb]
  | @homogeneous k x =>
    rw [LinearMap.flip_apply, B.exteriorAlgebra_coe_right,
      LinearMap.BilinForm.exteriorAlgebra_coe_left B.flip, ← B.flip_exteriorPower,
      LinearMap.flip_apply]

variable {B}

/-- Symmetry of `B` passes to every exterior power `B.exteriorPower k`. -/
theorem _root_.LinearMap.IsSymm.exteriorPower (hB : B.IsSymm) (k : ℕ) :
    (B.exteriorPower k).IsSymm := by
  rw [LinearMap.isSymm_iff_eq_flip] at hB ⊢; rw [B.flip_exteriorPower, ← hB]

/-- Symmetry of `B` passes to `B.exteriorAlgebra`. -/
theorem _root_.LinearMap.IsSymm.exteriorAlgebra (hB : B.IsSymm) : B.exteriorAlgebra.IsSymm := by
  rw [LinearMap.isSymm_iff_eq_flip] at hB ⊢; rw [B.flip_exteriorAlgebra, ← hB]

end GradedExtension

section FiniteFreeBijective

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M] (B : LinearMap.BilinForm R M)

/-- **Bijectivity of `B.exteriorAlgebra`**: if `M` is finite free and `B` is bijective, then
`B.exteriorAlgebra` is bijective onto `Module.Dual R (ExteriorAlgebra R M)`. -/
theorem bijective_exteriorAlgebra (hB : Function.Bijective B) :
    Function.Bijective B.exteriorAlgebra := by
  let e : ∀ k : ℕ, ⋀[R]^k M ≃ₗ[R] Module.Dual R (⋀[R]^k M) := fun k ↦
    LinearEquiv.ofBijective (B.exteriorPower k) (B.bijective_exteriorPower k hB)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun Φ ↦ ∑ k : Fin (Module.finrank R M + 1),
      ((e k).symm (Φ ∘ₗ (⋀[R]^(k : ℕ) M).subtype) : _root_.ExteriorAlgebra R M),
      fun ω ↦ ?_, fun Φ ↦ LinearMap.ext fun η ↦ ?_⟩
  · conv_rhs => rw [← _root_.ExteriorAlgebra.sum_coe_proj_finrank ω]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg Subtype.val <|
      (LinearEquiv.symm_apply_eq _).mpr <| LinearMap.ext fun y ↦ ?_
    rw [LinearMap.comp_apply, Submodule.coe_subtype, B.exteriorAlgebra_coe_right]; rfl
  · rw [map_sum, LinearMap.sum_apply]
    have hstep' : ∀ k : Fin (Module.finrank R M + 1),
        B.exteriorAlgebra ((e k).symm (Φ ∘ₗ (⋀[R]^(k : ℕ) M).subtype) : _root_.ExteriorAlgebra R M)
          η = Φ (TauCeti.homogeneousProj (fun i : ℕ ↦ ⋀[R]^i M) k η :
            _root_.ExteriorAlgebra R M) := fun k ↦ by
      rw [B.exteriorAlgebra_coe_left]
      exact LinearMap.congr_fun ((e k).apply_symm_apply (Φ ∘ₗ (⋀[R]^(k : ℕ) M).subtype)) _
    simp_rw [hstep', ← map_sum, _root_.ExteriorAlgebra.sum_coe_proj_finrank]

end FiniteFreeBijective

section CreationContraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M)

/-- **Left creation–contraction adjointness**: left exterior multiplication by `ι R u` is adjoint
to interior contraction by `B u` under `B.exteriorAlgebra`. -/
theorem exteriorAlgebra_ι_mul_left (u : M) (ω η : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra (_root_.ExteriorAlgebra.ι R u * ω) η =
      B.exteriorAlgebra ω
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u) η) := by
  let L : _root_.ExteriorAlgebra R M →ₗ[R] Module.Dual R (_root_.ExteriorAlgebra R M) :=
    B.exteriorAlgebra ∘ₗ LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R u)
  let Rmap : _root_.ExteriorAlgebra R M →ₗ[R] Module.Dual R (_root_.ExteriorAlgebra R M) :=
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u)).dualMap ∘ₗ B.exteriorAlgebra
  change L ω η = Rmap ω η; suffices h : L = Rmap by rw [h]
  ext k v r w
  simp only [L, Rmap, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.dualMap_apply]
  have hcons : _root_.ExteriorAlgebra.ι R u * _root_.ExteriorAlgebra.ιMulti R k v =
      _root_.ExteriorAlgebra.ιMulti R (k + 1) (Fin.cons u v) :=
    (_root_.ExteriorAlgebra.ιMulti_succ_apply (Fin.cons u v)).symm.trans (by simp [Matrix.vecTail])
  rw [hcons]
  by_cases hr : r = k + 1
  · subst hr
    rw [B.exteriorAlgebra_ιMulti_ιMulti, TauCeti.ExteriorAlgebra.contractLeft_ιMulti, map_sum,
      Matrix.det_succ_row_zero (n := k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, B.exteriorAlgebra_ιMulti_ιMulti, smul_eq_mul]
    simp only [Matrix.of_apply, Fin.cons_zero]
    refine congrArg _ (congrArg Matrix.det ?_); ext a b
    simp [Matrix.submatrix, Fin.removeNth_apply]
  · rw [B.exteriorAlgebra_of_mem_ne (Ne.symm hr)
      (_root_.ExteriorAlgebra.ιMulti_range R (k + 1) ⟨_, rfl⟩)
      (_root_.ExteriorAlgebra.ιMulti_range R r ⟨_, rfl⟩)]
    rcases r with _ | m
    · rw [show _root_.ExteriorAlgebra.ιMulti R 0 w = 1 by simp, CliffordAlgebra.contractLeft_one,
        map_zero]
    · exact (B.exteriorAlgebra_of_mem_ne (fun h ↦ hr (congrArg Nat.succ h.symm))
        (_root_.ExteriorAlgebra.ιMulti_range R k ⟨_, rfl⟩)
        (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (B u)
          (_root_.ExteriorAlgebra.ιMulti_range R (m + 1) ⟨_, rfl⟩))).symm

/-- **Right creation–contraction adjointness**: left exterior multiplication by `ι R u` in the
right slot is adjoint to interior contraction by `B.flip u` in the left slot. -/
theorem exteriorAlgebra_ι_mul_right (u : M) (ω η : _root_.ExteriorAlgebra R M) :
    B.exteriorAlgebra ω (_root_.ExteriorAlgebra.ι R u * η) =
      B.exteriorAlgebra
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B.flip u) ω) η := by
  calc
    B.exteriorAlgebra ω (_root_.ExteriorAlgebra.ι R u * η)
      = LinearMap.BilinForm.exteriorAlgebra B.flip (_root_.ExteriorAlgebra.ι R u * η) ω := by
          rw [← B.flip_exteriorAlgebra]; rfl
    _ = LinearMap.BilinForm.exteriorAlgebra B.flip η
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B.flip u) ω) :=
          LinearMap.BilinForm.exteriorAlgebra_ι_mul_left B.flip u η ω
    _ = _ := by rw [← B.flip_exteriorAlgebra]; rfl

/-- Degree-typed left adjointness between `wedgeLeft u k` and `koszulDifferential (B u) k`. -/
theorem exteriorPower_wedgeLeft_left (u : M) (k : ℕ) (x : ⋀[R]^k M) (y : ⋀[R]^(k + 1) M) :
    B.exteriorPower (k + 1) (TauCeti.ExteriorAlgebra.wedgeLeft u k x) y =
      B.exteriorPower k x (TauCeti.koszulDifferential (B u) k y) := by
  rw [← B.exteriorAlgebra_coe_same, ← B.exteriorAlgebra_coe_same,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, TauCeti.coe_koszulDifferential_apply,
    B.exteriorAlgebra_ι_mul_left]

/-- Degree-typed right adjointness between `wedgeLeft u k` and `koszulDifferential (B.flip u) k`. -/
theorem exteriorPower_wedgeLeft_right (u : M) (k : ℕ) (x : ⋀[R]^(k + 1) M) (y : ⋀[R]^k M) :
    B.exteriorPower (k + 1) x (TauCeti.ExteriorAlgebra.wedgeLeft u k y) =
      B.exteriorPower k (TauCeti.koszulDifferential (B.flip u) k x) y := by
  rw [← B.exteriorAlgebra_coe_same, ← B.exteriorAlgebra_coe_same,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, TauCeti.coe_koszulDifferential_apply,
    B.exteriorAlgebra_ι_mul_right]

variable {B}

/-- **Pythagorean quadratic identity** on `ExteriorAlgebra R M`: for symmetric `B`, `u : M`, and
`ω : ExteriorAlgebra R M`, `B u u * B.exteriorAlgebra ω ω = B.exteriorAlgebra (ι R u * ω)
(ι R u * ω) + B.exteriorAlgebra (contractLeft (B u) ω) (contractLeft (B u) ω)`. -/
theorem exteriorAlgebra_mul_self_eq_add_contractLeft (hB : B.IsSymm) (u : M)
    (ω : _root_.ExteriorAlgebra R M) :
    B u u * B.exteriorAlgebra ω ω =
      B.exteriorAlgebra (_root_.ExteriorAlgebra.ι R u * ω) (_root_.ExteriorAlgebra.ι R u * ω) +
        B.exteriorAlgebra
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u) ω)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u) ω) := by
  calc
    B u u * B.exteriorAlgebra ω ω
      = B.exteriorAlgebra ((B u u) • ω) ω := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = B.exteriorAlgebra (_root_.ExteriorAlgebra.ι R u *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u) ω +
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (B u)
            (_root_.ExteriorAlgebra.ι R u * ω)) ω := by
          rw [_root_.ExteriorAlgebra.ι_mul_contractLeft_add]
    _ = _ := by
          rw [map_add, LinearMap.add_apply, B.exteriorAlgebra_ι_mul_left,
            B.exteriorAlgebra_ι_mul_right, ← LinearMap.isSymm_iff_eq_flip.mp hB, add_comm]

variable (B)

/-- **Orthogonal wedge product norm**: if `v : Fin k → M` is pairwise `B`-orthogonal, then
`B.exteriorAlgebra (ιMulti R k v) (ιMulti R k v) = ∏ i, B (v i) (v i)`. -/
theorem exteriorAlgebra_ιMulti_self_of_orthogonal {k : ℕ} {v : Fin k → M}
    (hv : ∀ i j : Fin k, i ≠ j → B (v i) (v j) = 0) :
    B.exteriorAlgebra (_root_.ExteriorAlgebra.ιMulti R k v)
        (_root_.ExteriorAlgebra.ιMulti R k v) = ∏ i : Fin k, B (v i) (v i) := by
  rw [B.exteriorAlgebra_ιMulti_ιMulti]
  have hdiag : (Matrix.of fun i j : Fin k ↦ B (v i) (v j)) =
      Matrix.diagonal (fun i : Fin k ↦ B (v i) (v i)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, hv i j hij]
  rw [hdiag, Matrix.det_diagonal]

private theorem exteriorPower_basis_of_orthonormal {κ : Type*} [LinearOrder κ]
    (b : Module.Basis κ R M) (hb : ∀ i j : κ, B (b i) (b j) = if i = j then 1 else 0) (k : ℕ)
    (s t : Set.powersetCard κ k) :
    B.exteriorPower k (b.exteriorPower k s) (b.exteriorPower k t) = if s = t then 1 else 0 := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, B.exteriorPower_ιMulti_ιMulti]
  split_ifs with hst
  · subst hst; convert Matrix.det_one (R := R) (n := Fin k); ext i j
    simp [hb, Matrix.one_apply, (Set.powersetCard.ofFinEmbEquiv.symm s).injective.eq_iff]
  · obtain ⟨x, hxs, hxt⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp hst
    obtain ⟨i₀, hi₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hxs
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    rw [Matrix.of_apply, Function.comp_apply, Function.comp_apply, hb, hi₀, ite_eq_right_iff]
    rintro rfl
    exact (hxt ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, rfl⟩)).elim

private lemma exteriorPower_eq_sum_basis_of_orthonormal {κ : Type*} [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ R M) (hb : ∀ i j : κ, B (b i) (b j) = if i = j then 1 else 0) (k : ℕ)
    (ω η : ⋀[R]^k M) :
    B.exteriorPower k ω η = ∑ T : Set.powersetCard κ k,
      B.exteriorPower k ω (b.exteriorPower k T) * B.exteriorPower k η (b.exteriorPower k T) := by
  have hcoord : ∀ (z : ⋀[R]^k M) (T : Set.powersetCard κ k),
      B.exteriorPower k z (b.exteriorPower k T) = (b.exteriorPower k).repr z T := fun z T ↦ by
    conv_lhs => rw [← (b.exteriorPower k).sum_repr z]
    rw [map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
      B.exteriorPower_basis_of_orthonormal b hb k]; simp
  conv_lhs => rw [← (b.exteriorPower k).sum_repr η]
  rw [map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [map_smul, smul_eq_mul, ← hcoord η T, mul_comm]

private lemma sum_tuples_eq_sum_powersetCard_perm {κ A : Type*} [Fintype κ] [LinearOrder κ]
    [AddCommMonoid A] (k : ℕ) (f : (Fin k → κ) → A)
    (hf : ∀ s : Fin k → κ, ¬ Function.Injective s → f s = 0) :
    ∑ s : Fin k → κ, f s =
      ∑ T : Set.powersetCard κ k, ∑ σ : Equiv.Perm (Fin k),
        f ((Set.powersetCard.ofFinEmbEquiv.symm T) ∘ σ) := by
  let Φ : Set.powersetCard κ k × Equiv.Perm (Fin k) → (Fin k → κ) :=
    fun p ↦ (Set.powersetCard.ofFinEmbEquiv.symm p.1) ∘ p.2
  have hΦ_img : ∀ p : Set.powersetCard κ k × Equiv.Perm (Fin k),
      Finset.image (Φ p) Finset.univ = (p.1 : Finset κ) := by
    rintro ⟨T, σ⟩; ext x
    simp only [Φ, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp
      ⟨σ i, rfl⟩, fun hx ↦ by
        obtain ⟨j, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x).mpr hx
        exact ⟨σ.symm j, by simp⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨T₁, σ₁⟩ ⟨T₂, σ₂⟩ hEq
    have hT : T₁ = T₂ := Subtype.ext <| by
      simpa only [hΦ_img] using congrArg (fun g ↦ Finset.image g Finset.univ) hEq
    subst hT
    exact Prod.ext rfl (Equiv.Perm.ext fun i ↦
      (Set.powersetCard.ofFinEmbEquiv.symm T₁).injective (congrFun hEq i))
  have hvanish : ∀ s ∉ Finset.image Φ Finset.univ, f s = 0 := fun s hs ↦ hf s fun hinj ↦ hs <| by
    rw [Finset.mem_image]
    have hcard : (Finset.image s Finset.univ).card = k :=
      (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin k)
    let e₂ := ((Finset.image s Finset.univ).orderIsoOfFin hcard).toEquiv
    let g : Fin k → Fin k := fun i ↦ e₂.symm ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
    have hg : Function.Injective g := fun i j hij ↦
      hinj (congrArg Subtype.val (e₂.symm.injective hij))
    refine ⟨(Set.powersetCard.ofCard hcard,
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)), Finset.mem_univ _, ?_⟩
    ext i; simp only [Φ, Function.comp_apply, Equiv.ofBijective_apply,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.ofCard]
    exact congrArg Subtype.val (e₂.apply_symm_apply _)
  rw [← Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ hvanish s hs,
    Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h), Fintype.sum_prod_type]

/-- **Factorial tuple-sum identity**: for any finite linearly ordered `B`-orthonormal basis `b` of
`M`, degree `k : ℕ`, and `ω, η : ⋀[R]^k M`, `k! • B.exteriorPower k ω η` equals the sum over all
tuples `s : Fin k → κ` of `B.exteriorAlgebra ω (ιMulti R k (b ∘ s)) *
B.exteriorAlgebra η (ιMulti R k (b ∘ s))`. -/
theorem factorial_smul_exteriorPower_eq_sum_tuples {κ : Type*} [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ R M) (hb : ∀ i j : κ, B (b i) (b j) = if i = j then 1 else 0) (k : ℕ)
    (ω η : ⋀[R]^k M) :
    k.factorial • B.exteriorPower k ω η =
      ∑ s : Fin k → κ,
        B.exteriorAlgebra (ω : _root_.ExteriorAlgebra R M)
          (_root_.ExteriorAlgebra.ιMulti R k (b ∘ s)) *
        B.exteriorAlgebra (η : _root_.ExteriorAlgebra R M)
          (_root_.ExteriorAlgebra.ιMulti R k (b ∘ s)) := by
  let f : (Fin k → κ) → R := fun s ↦ B.exteriorPower k ω (exteriorPower.ιMulti R k (b ∘ s)) *
    B.exteriorPower k η (exteriorPower.ιMulti R k (b ∘ s))
  simp_rw [show ∀ s : Fin k → κ,
    B.exteriorAlgebra (ω : _root_.ExteriorAlgebra R M) (_root_.ExteriorAlgebra.ιMulti R k (b ∘ s)) *
      B.exteriorAlgebra (η : _root_.ExteriorAlgebra R M)
        (_root_.ExteriorAlgebra.ιMulti R k (b ∘ s)) = f s from fun s ↦ by
    rw [← exteriorPower.ιMulti_apply_coe, B.exteriorAlgebra_coe_same, B.exteriorAlgebra_coe_same]]
  rw [sum_tuples_eq_sum_powersetCard_perm k f fun s hnotinj ↦ by
    simp [f, (exteriorPower.ιMulti R k).map_eq_zero_of_not_injective (b ∘ s)
      (fun h ↦ hnotinj (Function.Injective.of_comp h))]]
  have hterm : ∀ (T : Set.powersetCard κ k) (σ : Equiv.Perm (Fin k)),
      f ((Set.powersetCard.ofFinEmbEquiv.symm T) ∘ σ) =
        B.exteriorPower k ω (b.exteriorPower k T) *
          B.exteriorPower k η (b.exteriorPower k T) := fun T σ ↦ by
    have hperm : exteriorPower.ιMulti R k (b ∘ ((Set.powersetCard.ofFinEmbEquiv.symm T) ∘ σ)) =
        Equiv.Perm.sign σ • b.exteriorPower k T := by
      change exteriorPower.ιMulti R k ((b ∘ Set.powersetCard.ofFinEmbEquiv.symm T) ∘ σ) = _
      rw [(exteriorPower.ιMulti R k).map_perm, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family]
    simp only [f, hperm, Units.smul_def, map_zsmul, zsmul_eq_mul]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      norm_cast; simp [Int.units_mul_self]
    linear_combination B.exteriorPower k ω (b.exteriorPower k T) *
      B.exteriorPower k η (b.exteriorPower k T) * hsq
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Finset.smul_sum, ← B.exteriorPower_eq_sum_basis_of_orthonormal b hb k ω η]

end CreationContraction

end LinearMap.BilinForm
