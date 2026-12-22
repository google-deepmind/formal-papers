module

public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerDerivation
public import Mathlib.LinearAlgebra.FreeModule.Basic

import TauCeti.Algebra.DirectSum.Component
import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

/-!
# Divided-Power Bases, Free Homogeneous Pieces, and Rank-One Shift Operators

For any commutative semiring `R`, this module establishes:

- The canonical `R`-linear equivalence `DividedPowerAlgebra.homogeneousRingEquiv`
  (`R ≃ₗ[R] Γᵈ_R(R)`) and the `R`-basis `DividedPowerAlgebra.rankOneBasis` (`d ↦ dp R d 1`) of
  `DividedPowerAlgebra R R`.
- Freeness of every homogeneous piece `Γᵈ_R(V)` (`DividedPowerAlgebra.instFreeHomogeneousSubmodule`)
  whenever `V` is a free `R`-module, constructed integrally via symmetric tensors.
- The rank-one divided-power shift derivation `DividedPowerAlgebra.dpShift` and its graded
  `R`-linear section `DividedPowerAlgebra.dpUnshift`, with homotopy and kernel characterizations.

## Main declarations

- `DividedPowerAlgebra.homogeneousRingEquiv`, `DividedPowerAlgebra.rankOneBasis`: canonical
  rank-one homogeneous piece equivalence `R ≃ₗ[R] Γᵈ_R(R)` and `R`-basis `(dp R d 1)_{d : ℕ}` of
  `DividedPowerAlgebra R R`.
- `DividedPowerAlgebra.instFreeHomogeneousSubmodule`: freeness of `Γᵈ_R(V)` for any free `R`-module
  `V` over any commutative semiring `R`.
- `DividedPowerAlgebra.dpShift`, `DividedPowerAlgebra.dpUnshift`: the rank-one divided-power shift
  derivation on `DividedPowerAlgebra R R` and its homogeneous `R`-linear right inverse.
- `DividedPowerAlgebra.dpShift_dpUnshift`, `DividedPowerAlgebra.dpUnshift_dpShift_add_augmentation`,
  `DividedPowerAlgebra.ker_dpShift`, `DividedPowerAlgebra.ker_dpShift_eq_homogeneousSubmodule_zero`:
  section, homotopy decomposition, and kernel of `dpShift`.
- `DividedPowerAlgebra.exists_nontrivial_dpShift_int`: proved under standard Lean axioms,
  nontrivial positive and negative
  kernel witness for `dpShift ℤ` and `dpUnshift ℤ` on `DividedPowerAlgebra ℤ ℤ`.
-/

public section

open Module
open scoped TensorProduct

namespace DividedPowerAlgebra

section HomogeneousRingEquiv
variable (R : Type*) [CommSemiring R]

/-- For a commutative semiring `R` and any degree `d : ℕ`, the degree-`d` homogeneous piece
`Γᵈ_R(R)` of `DividedPowerAlgebra R R` is free of rank one on `dp R d 1`: `r ↦ r • dp R d 1` is an
`R`-linear equivalence with inverse `(constantBaseRingEquiv (Fin d) R) ∘ toTensorPower d`. -/
noncomputable def homogeneousRingEquiv (d : ℕ) :
    R ≃ₗ[R] homogeneousSubmodule (R := R) (M := R) d where
  toFun r := r • ⟨dp R d 1, dp_mem_homogeneousSubmodule d 1⟩
  map_add' r s := add_smul r s _
  map_smul' r s := by rw [RingHom.id_apply, smul_eq_mul, mul_smul]
  invFun := (PiTensorProduct.constantBaseRingEquiv (Fin d) R).toLinearMap.comp (toTensorPower d)
  left_inv r := by
    simp only [LinearMap.comp_apply, map_smul, toTensorPower_dp, AlgEquiv.toLinearMap_apply,
      PiTensorProduct.constantBaseRingEquiv_tprod, Finset.prod_const_one, smul_eq_mul, mul_one]
  right_inv x := by
    apply (symmetricTensorMap_bijective (R := R) (M := R) d).1
    apply Subtype.ext
    rw [coe_symmetricTensorMap_apply, coe_symmetricTensorMap_apply, map_smul, toTensorPower_dp]
    have h1 : PiTensorProduct.tprod R (fun _ : Fin d ↦ (1 : R)) = 1 := rfl
    rw [h1, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ← Algebra.algebraMap_eq_smul_one,
      ← PiTensorProduct.constantBaseRingEquiv_symm, AlgEquiv.symm_apply_apply]

/-- Evaluation of `homogeneousRingEquiv R d` at a scalar `r : R`. -/
@[simp, grind =]
theorem homogeneousRingEquiv_apply (d : ℕ) (r : R) :
    homogeneousRingEquiv R d r = r • ⟨dp R d 1, dp_mem_homogeneousSubmodule d 1⟩ := by rfl

/-- The underlying algebra element of `homogeneousRingEquiv R d r` is `r • dp R d 1`. -/
theorem coe_homogeneousRingEquiv_apply (d : ℕ) (r : R) :
    (homogeneousRingEquiv R d r : DividedPowerAlgebra R R) = r • dp R d 1 := by rfl

/-- The inverse of `homogeneousRingEquiv R d` sends `dp R d 1` to `1`. -/
@[simp, grind =]
theorem homogeneousRingEquiv_symm_apply_dp_one (d : ℕ) :
    (homogeneousRingEquiv R d).symm ⟨dp R d 1, dp_mem_homogeneousSubmodule d 1⟩ = 1 := by
  simpa only [homogeneousRingEquiv_apply, one_smul] using
    (homogeneousRingEquiv R d).symm_apply_apply 1

/-- The inverse of `homogeneousRingEquiv R d` sends `dp R d r` to `r ^ d`. -/
theorem homogeneousRingEquiv_symm_apply_dp (d : ℕ) (r : R) :
    (homogeneousRingEquiv R d).symm ⟨dp R d r, dp_mem_homogeneousSubmodule d r⟩ = r ^ d := by
  have h : (⟨dp R d r, dp_mem_homogeneousSubmodule d r⟩ :
      homogeneousSubmodule (R := R) (M := R) d) = homogeneousRingEquiv R d (r ^ d) := by
    apply Subtype.ext
    rw [coe_homogeneousRingEquiv_apply, Submodule.coe_mk]
    have hr : (r : R) = r • (1 : R) := (mul_one r).symm
    conv_lhs => rw [hr, dp_smul]
  rw [h, LinearEquiv.symm_apply_apply]

/-- The canonical `R`-basis `(dp R d 1)_{d : ℕ}` of `DividedPowerAlgebra R R`. -/
noncomputable def rankOneBasis : Basis ℕ R (DividedPowerAlgebra R R) :=
  Basis.mk (v := fun d : ℕ ↦ dp R d 1)
    (by
      rw [LinearIndependent]
      intro l m hlm
      ext d
      let π : DividedPowerAlgebra R R →ₗ[R] R :=
        (homogeneousRingEquiv R d).symm.toLinearMap.comp
          (TauCeti.homogeneousProj (homogeneousSubmodule (R := R) (M := R)) d)
      have hπ : ∀ k : ℕ, π (dp R k 1) = if k = d then 1 else 0 := fun k ↦ by
        simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        split_ifs with hk
        · subst hk
          rw [TauCeti.homogeneousProj_apply_of_mem _ (dp_mem_homogeneousSubmodule k 1)]
          exact homogeneousRingEquiv_symm_apply_dp_one R k
        · rw [TauCeti.homogeneousProj_apply_of_mem_ne _ (dp_mem_homogeneousSubmodule k 1) hk]
          exact map_zero _
      have h0 := congrArg π hlm
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hπ,
        smul_eq_mul, mul_boole, Finset.sum_ite_eq'] at h0
      have hl : (if d ∈ l.support then l d else 0) = l d :=
        ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm
      have hm : (if d ∈ m.support then m d else 0) = m d :=
        ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm
      rwa [hl, hm] at h0)
    (by
      rintro x -
      induction x using DirectSum.Decomposition.inductionOn
          (homogeneousSubmodule (R := R) (M := R)) with
      | zero => exact Submodule.zero_mem _
      | @homogeneous k y =>
        obtain ⟨r, hr⟩ := (homogeneousRingEquiv R k).surjective y
        have hy : (y : DividedPowerAlgebra R R) = r • dp R k 1 := by
          simpa only [coe_homogeneousRingEquiv_apply] using (congrArg Subtype.val hr).symm
        rw [hy]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨k, rfl⟩)
      | add _ _ hx hy => exact Submodule.add_mem _ hx hy)

/-- The `d`-th basis vector of `rankOneBasis R` is `dp R d 1`. -/
@[simp, grind =]
theorem rankOneBasis_apply (d : ℕ) : rankOneBasis R d = dp R d 1 := by
  rw [rankOneBasis, Basis.coe_mk]

end HomogeneousRingEquiv

section FreeHomogeneousPiece

private noncomputable def symmetricTensorsBasis {R V κ : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] (b : Basis κ R V) (d : ℕ) :
    Basis (Sym κ d) R (TensorPower.symmetricTensors R V d) := by
  classical
  let B : Basis (Fin d → κ) R (⨂[R]^d V) := Basis.piTensorProduct fun _ ↦ b
  let fib (s : Sym κ d) : Finset (Fin d → κ) :=
    (Fintype.piFinset fun _ : Fin d ↦ (s : Multiset κ).toFinset).filter fun w ↦ Sym.ofFn w = s
  have hfib : ∀ (s : Sym κ d) (w : Fin d → κ), w ∈ fib s ↔ Sym.ofFn w = s := fun s w ↦ by
    simp only [fib, Finset.mem_filter, Fintype.mem_piFinset, Multiset.mem_toFinset, Sym.mem_coe,
      and_iff_right_iff_imp]
    intro hw t; rw [← hw]; exact Sym.mem_ofFn.mpr ⟨t, rfl⟩
  have hcoord_sum : ∀ (s : Sym κ d) (w : Fin d → κ),
      B.repr (∑ u ∈ fib s, B u) w = if Sym.ofFn w = s then 1 else 0 := fun s w ↦ by
    simp only [map_sum, sum_apply, Basis.repr_self, Finsupp.single_apply,
      Finset.sum_ite_eq, hfib]
  let v (s : Sym κ d) : TensorPower.symmetricTensors R V d :=
    ⟨∑ u ∈ fib s, B u, (TensorPower.mem_symmetricTensors_iff_repr b).mpr fun σ w ↦ by
      change B.repr (∑ u ∈ fib s, B u) (w ∘ σ) = B.repr (∑ u ∈ fib s, B u) w
      rw [hcoord_sum, hcoord_sum, Sym.ofFn_comp_perm]⟩
  refine Basis.mk (v := v) ?_ ?_
  · rw [LinearIndependent]
    intro l m hl
    ext s
    obtain ⟨w, rfl⟩ := Sym.ofFn_surjective s
    have h0 := DFunLike.congr_fun (congrArg B.repr (congrArg Subtype.val hl)) w
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul, map_sum, map_smul, sum_apply, smul_apply, v,
      Basis.repr_self, Finsupp.single_apply, hfib, smul_eq_mul, mul_boole,
      Finset.sum_ite_eq] at h0
    have hl' : (if Sym.ofFn w ∈ l.support then l (Sym.ofFn w) else 0) = l (Sym.ofFn w) :=
      ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm
    have hm' : (if Sym.ofFn w ∈ m.support then m (Sym.ofFn w) else 0) = m (Sym.ofFn w) :=
      ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm
    rwa [hl', hm'] at h0
  · rintro ⟨t, ht⟩ -
    let rep : Sym κ d → (Fin d → κ) := Function.surjInv Sym.ofFn_surjective
    let S : Finset (Sym κ d) := (B.repr t).support.image Sym.ofFn
    suffices h : ⟨t, ht⟩ = ∑ s ∈ S, B.repr t (rep s) • v s by
      rw [h]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    apply Subtype.ext
    apply B.repr.injective
    ext w
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, sum_apply,
      smul_apply, v, Basis.repr_self, Finsupp.single_apply, hfib,
      smul_eq_mul, mul_boole, Finset.sum_ite_eq]
    split_ifs with hw
    · have hrep : Sym.ofFn (rep (Sym.ofFn w)) = Sym.ofFn w :=
        Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn w)
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hrep.symm
      change B.repr t w = (Basis.piTensorProduct fun _ ↦ b).repr t (rep (Sym.ofFn w))
      rw [← hσ, (TensorPower.mem_symmetricTensors_iff_repr b).mp ht σ w]
    · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hw (Finset.mem_image_of_mem _ hmem)

/-- Every homogeneous piece `Γᵈ_R(V)` of the divided power algebra of a free `R`-module `V` is a
free `R`-module. -/
instance instFreeHomogeneousSubmodule {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Module.Free R V] (d : ℕ) :
    Module.Free R (homogeneousSubmodule (R := R) (M := V) d) := by
  have := Module.Free.of_basis (symmetricTensorsBasis (Module.Free.chooseBasis R V) d)
  exact Module.Free.of_equiv (symmetricTensorEquiv R V d).symm

end FreeHomogeneousPiece

section RankOneShift
variable (R : Type*) [CommSemiring R]

/-- The rank-one divided-power shift derivation on `DividedPowerAlgebra R R`, defined as the
universal divided-power derivation extending `Algebra.linearMap R (DividedPowerAlgebra R R)`. It
sends `dp R (k + 1) 1` to `dp R k 1` and `dp R 0 1` to `0`. -/
noncomputable def dpShift :
    Derivation R (DividedPowerAlgebra R R) (DividedPowerAlgebra R R) :=
  dpDerivation (Algebra.linearMap R (DividedPowerAlgebra R R))

/-- Definitional unfolding of `dpShift`. -/
theorem dpShift_def :
    dpShift R = dpDerivation (Algebra.linearMap R (DividedPowerAlgebra R R)) := by rfl

/-- `dpShift R` vanishes on `dp R 0 r = 1`. -/
@[simp, grind =]
theorem dpShift_dp_zero (r : R) : dpShift R (dp R 0 r) = 0 := dpDerivation_dp_zero _ r

/-- `dpShift R` lowers `dp R (k + 1) 1` to `dp R k 1`. -/
@[simp, grind =]
theorem dpShift_dp_succ_one (k : ℕ) : dpShift R (dp R (k + 1) 1) = dp R k 1 := by
  rw [dpShift_def, dpDerivation_dp_succ, Algebra.linearMap_apply, map_one, smul_eq_mul, mul_one]

/-- `dpShift R` sends `dp R 1 1` to `1`. -/
@[simp high, grind =]
theorem dpShift_dp_one_one : dpShift R (dp R 1 1) = 1 := by
  simpa only [Nat.zero_add, dp_zero] using dpShift_dp_succ_one R 0

/-- Value of `dpShift R` on an arbitrary divided-power generator `dp R (k + 1) r`. -/
theorem dpShift_dp_succ (k : ℕ) (r : R) :
    dpShift R (dp R (k + 1) r) = r ^ (k + 1) • dp R k 1 := by
  have hr : (r : R) = r • (1 : R) := (mul_one r).symm
  conv_lhs => rw [hr, dp_smul]
  rw [Derivation.map_smul, dpShift_dp_succ_one]

/-- `dpShift R` is a divided-power derivation. -/
theorem isDPDerivation_dpShift : IsDPDerivation (dpShift R) := isDPDerivation_dpDerivation _

/-- `dpShift R` vanishes on the degree-zero homogeneous piece `homogeneousSubmodule 0`. -/
theorem dpShift_eq_zero_of_mem_zero {x : DividedPowerAlgebra R R}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := R) 0) : dpShift R x = 0 :=
  derivation_eq_zero_of_mem_zero (dpShift R) hx

/-- `dpShift R` maps `homogeneousSubmodule (k + 1)` into `homogeneousSubmodule k`. -/
theorem dpShift_mem_homogeneousSubmodule {k : ℕ} {x : DividedPowerAlgebra R R}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := R) (k + 1)) :
    dpShift R x ∈ homogeneousSubmodule (R := R) (M := R) k := by
  obtain ⟨r, hr⟩ := (homogeneousRingEquiv R (k + 1)).surjective ⟨x, hx⟩
  have hx' : x = r • dp R (k + 1) 1 := by
    simpa only [coe_homogeneousRingEquiv_apply] using (congrArg Subtype.val hr).symm
  rw [hx', Derivation.map_smul, dpShift_dp_succ_one]
  exact Submodule.smul_mem _ r (dp_mem_homogeneousSubmodule k 1)

/-- The `R`-linear degree-raising right inverse `dpUnshift R` of `dpShift R`, sending each
degree-`k` homogeneous component `r • dp R k 1` to `r • dp R (k + 1) 1`. -/
noncomputable def dpUnshift :
    DividedPowerAlgebra R R →ₗ[R] DividedPowerAlgebra R R :=
  (DirectSum.toModule R ℕ (DividedPowerAlgebra R R) fun k ↦
    (LinearMap.toSpanSingleton R (DividedPowerAlgebra R R) (dp R (k + 1) 1)).comp
      (homogeneousRingEquiv R k).symm.toLinearMap).comp
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := R) (M := R))).toLinearMap

/-- Formula for `dpUnshift R` on a homogeneous element of degree `k`. -/
theorem dpUnshift_apply_of_mem {k : ℕ} {x : DividedPowerAlgebra R R}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := R) k) :
    dpUnshift R x = (homogeneousRingEquiv R k).symm ⟨x, hx⟩ • dp R (k + 1) 1 := by
  change DirectSum.toModule R ℕ (DividedPowerAlgebra R R) _
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := R) (M := R))
      (⟨x, hx⟩ : homogeneousSubmodule (R := R) (M := R) k)) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]; rfl

/-- `dpUnshift R` raises `dp R k 1` to `dp R (k + 1) 1`. -/
@[simp, grind =]
theorem dpUnshift_dp_one (k : ℕ) : dpUnshift R (dp R k 1) = dp R (k + 1) 1 := by
  rw [dpUnshift_apply_of_mem R (dp_mem_homogeneousSubmodule k 1),
    homogeneousRingEquiv_symm_apply_dp_one, one_smul]

/-- `dpUnshift R` sends `1` to `dp R 1 1`. -/
@[simp, grind =]
theorem dpUnshift_one : dpUnshift R 1 = dp R 1 1 := by
  simpa only [dp_zero] using dpUnshift_dp_one R 0

/-- Value of `dpUnshift R` on an arbitrary divided-power generator `dp R k r`. -/
theorem dpUnshift_dp (k : ℕ) (r : R) : dpUnshift R (dp R k r) = r ^ k • dp R (k + 1) 1 := by
  rw [dpUnshift_apply_of_mem R (dp_mem_homogeneousSubmodule k r),
    homogeneousRingEquiv_symm_apply_dp]

/-- `dpUnshift R` maps `homogeneousSubmodule k` into `homogeneousSubmodule (k + 1)`. -/
theorem dpUnshift_mem_homogeneousSubmodule {k : ℕ} {x : DividedPowerAlgebra R R}
    (hx : x ∈ homogeneousSubmodule (R := R) (M := R) k) :
    dpUnshift R x ∈ homogeneousSubmodule (R := R) (M := R) (k + 1) := by
  rw [dpUnshift_apply_of_mem R hx]
  exact Submodule.smul_mem _ _ (dp_mem_homogeneousSubmodule (k + 1) 1)

/-- `dpUnshift R` is a right inverse to `dpShift R`. -/
@[simp, grind =]
theorem dpShift_dpUnshift (x : DividedPowerAlgebra R R) : dpShift R (dpUnshift R x) = x := by
  induction x using DirectSum.Decomposition.inductionOn
      (homogeneousSubmodule (R := R) (M := R)) with
  | zero => simp
  | @homogeneous k y =>
    obtain ⟨r, hr⟩ := (homogeneousRingEquiv R k).surjective y
    have hy : (y : DividedPowerAlgebra R R) = r • dp R k 1 := by
      simpa only [coe_homogeneousRingEquiv_apply] using (congrArg Subtype.val hr).symm
    rw [hy, map_smul, dpUnshift_dp_one, Derivation.map_smul, dpShift_dp_succ_one]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Homotopy identity for `dpShift R` and `dpUnshift R` over any commutative semiring `R`:
`dpUnshift R (dpShift R x) + algebraMap R _ (augmentation R R x) = x`. -/
theorem dpUnshift_dpShift_add_augmentation (x : DividedPowerAlgebra R R) :
    dpUnshift R (dpShift R x) +
      algebraMap R (DividedPowerAlgebra R R) (augmentation R R x) = x := by
  induction x using DirectSum.Decomposition.inductionOn
      (homogeneousSubmodule (R := R) (M := R)) with
  | zero => simp
  | @homogeneous k y =>
    obtain ⟨r, hr⟩ := (homogeneousRingEquiv R k).surjective y
    have hy : (y : DividedPowerAlgebra R R) = r • dp R k 1 := by
      simpa only [coe_homogeneousRingEquiv_apply] using (congrArg Subtype.val hr).symm
    cases k with
    | zero =>
      rw [hy, dp_zero, Algebra.smul_def, mul_one, Derivation.map_algebraMap, map_zero, zero_add,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    | succ k =>
      rw [hy, Derivation.map_smul, dpShift_dp_succ_one, map_smul, dpUnshift_dp_one, map_smul,
        augmentation_dp_of_ne_zero (Nat.succ_ne_zero k), smul_zero, map_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add]
    exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) hx hy)

/-- The kernel of `dpShift R` is the image of scalars `algebraMap R (DividedPowerAlgebra R R)`,
valid over any commutative semiring `R`. -/
theorem ker_dpShift :
    LinearMap.ker (dpShift R).toLinearMap =
      Submodule.map (Algebra.linearMap R (DividedPowerAlgebra R R)) ⊤ := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hx
    refine ⟨augmentation R R x, Submodule.mem_top, ?_⟩
    have h := dpUnshift_dpShift_add_augmentation R x
    change dpUnshift R ((dpShift R).toLinearMap x) +
      Algebra.linearMap R (DividedPowerAlgebra R R) (augmentation R R x) = x at h
    rwa [hx, map_zero, zero_add] at h
  · rintro _ ⟨r, -, rfl⟩
    exact Derivation.map_algebraMap (dpShift R) r

/-- The kernel of `dpShift R` coincides with the degree-zero homogeneous piece
`homogeneousSubmodule 0`. -/
theorem ker_dpShift_eq_homogeneousSubmodule_zero :
    LinearMap.ker (dpShift R).toLinearMap = homogeneousSubmodule (R := R) (M := R) 0 := by
  ext x
  rw [ker_dpShift, Submodule.mem_map]
  constructor
  · rintro ⟨r, -, rfl⟩
    change algebraMap R (DividedPowerAlgebra R R) r ∈ _
    rw [← coe_homogeneousZeroEquiv_apply R R r]
    exact (homogeneousZeroEquiv R R r).property
  · intro hx
    refine ⟨augmentation R R x, Submodule.mem_top, ?_⟩
    have h := congrArg Subtype.val ((homogeneousZeroEquiv R R).apply_symm_apply ⟨x, hx⟩)
    rw [homogeneousZeroEquiv_symm_apply, coe_homogeneousZeroEquiv_apply] at h
    exact h

/-- Nontrivial witness under standard Lean axioms for `dpShift ℤ` and `dpUnshift ℤ` on
`DividedPowerAlgebra ℤ ℤ`:
`1` lies in the kernel of `dpShift ℤ` while `dp ℤ 1 1` is nonzero outside the kernel, and
`dpShift ℤ` lowers `dp ℤ 2 1` to `dp ℤ 1 1 = dpUnshift ℤ 1`. -/
theorem exists_nontrivial_dpShift_int :
    Nontrivial (DividedPowerAlgebra ℤ ℤ) ∧
      (1 : DividedPowerAlgebra ℤ ℤ) ∈ LinearMap.ker (dpShift ℤ).toLinearMap ∧
      dp ℤ 1 1 ∉ LinearMap.ker (dpShift ℤ).toLinearMap ∧
      dpShift ℤ (dp ℤ 2 1) = dp ℤ 1 1 ∧
      dpUnshift ℤ 1 = dp ℤ 1 1 := by
  have h1ne : (1 : DividedPowerAlgebra ℤ ℤ) ≠ 0 := by
    intro h0
    have haug := congrArg (augmentation ℤ ℤ) h0
    simp at haug
  have hnt : Nontrivial (DividedPowerAlgebra ℤ ℤ) := ⟨⟨1, 0, h1ne⟩⟩
  refine ⟨hnt, Derivation.map_one_eq_zero (dpShift ℤ), fun hker ↦ ?_,
    dpShift_dp_succ_one ℤ 1, dpUnshift_one ℤ⟩
  rw [LinearMap.mem_ker] at hker
  change dpShift ℤ (dp ℤ 1 1) = 0 at hker
  rw [dpShift_dp_one_one] at hker
  exact h1ne hker

end RankOneShift

end DividedPowerAlgebra
