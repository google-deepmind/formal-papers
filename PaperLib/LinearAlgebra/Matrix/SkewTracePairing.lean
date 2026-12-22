module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
public import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

import Mathlib.Algebra.Field.ZMod

/-!
# Skew-Symmetric Matrix Exterior Duality and Trace Pairings

This module develops the characteristic-free submodule of alternating (zero-diagonal skew-symmetric)
square matrices over commutative rings, its canonical linear isomorphism with alternating `2`-forms
on finite coordinate and basis-equipped modules, congruence transformation under linear pullback,
dual functional representation via trace pairings when `2` is a unit, perfection of the
skew-symmetric trace pairing, isotropic equivalence with bilinear forms, and characteristic-`2`
sharpness.

## Main declarations

* **Alternating matrix submodule**: `Matrix.altMatrixSubmodule`, `Matrix.altMatrixSubmodule_def`,
  `Matrix.mem_altMatrixSubmodule_iff`, `Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'`,
  `Matrix.mem_altMatrixSubmodule_iff_transpose_eq_neg`, `Matrix.altBasisMatrix`,
  `Matrix.altBasisMatrixSubmodule`, `Matrix.transpose_mul_mul_mem_altMatrixSubmodule`,
  `Matrix.mul_mul_transpose_mem_altMatrixSubmodule`.
* **Exterior `2`-form isomorphism & pullback**: `AlternatingMap.stdCovectorWedge`,
  `Matrix.alternatingMapEquivAltMatrix`, `Matrix.alternatingMapEquivAltMatrix_stdCovectorWedge`,
  `Matrix.alternatingMapEquivAltMatrix_compLinearMap`, `Module.Basis.covectorWedge`,
  `Module.Basis.alternatingMapEquivAltMatrix`,
  `Module.Basis.alternatingMapEquivAltMatrix_covectorWedge`,
  `Module.Basis.alternatingMapEquivAltMatrix_compLinearMap`.
* **Dual functional trace representation**: `Matrix.trace_altBasisMatrix_mul_of_transpose_eq_neg`,
  `Matrix.eq_sum_altBasisMatrixSubmodule`, `Matrix.skewDualMatrix`,
  `Matrix.skewDualMatrix_mem_altMatrixSubmodule`, `Matrix.trace_skewDualMatrix_mul`,
  `Matrix.apply_transpose_mul_mul_eq_trace_skewDualMatrix`, `Matrix.altMapDualMatrix`,
  `Matrix.altMapDual_eq_trace`, `Matrix.altMapDual_compLinearMap_eq_trace`.
* **Trace pairing perfection, isotropy & nondegeneracy**: `Matrix.trace_mul_alt_eq_zero_iff`,
  `Matrix.trace_alt_mul_eq_zero_iff`, `Matrix.forall_trace_mul_transpose_mul_eq_zero_iff`,
  `Matrix.mul_mul_transpose_eq_zero_iff_toBilin'_comp`, `Matrix.isotropicAltTraceEquiv`,
  `Matrix.skewDualMatrix_of_bilinForm`, `Matrix.altMapDualMatrix_of_bilinForm`,
  `Matrix.nondegenerate_toBilin'_transpose_skewDualMatrix_of_bilinForm`,
  `Matrix.nondegenerate_toBilin'_transpose_altMapDualMatrix_of_bilinForm`.
* **Characteristic-`2` sharpness**: `Matrix.skewTracePairing_zmod_two_sharpness`.

## References

* Julian Lawrence Demeio, *Ramified descent*, arXiv:2112.00843 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Matrix

/-! ### 1. Alternating / Skew-Symmetric Matrix Submodule and Elementary Skew Matrices -/

namespace Matrix

/-- The characteristic-free `R`-submodule of alternating `ι × ι` matrices over `R`, consisting of
matrices `M` satisfying `Mᵀ = -M` and `∀ i, M i i = 0`. Over rings in which `2` is a unit, this
coincides with the full submodule of skew-symmetric matrices `{M | Mᵀ = -M}`. -/
@[expose]
def altMatrixSubmodule (ι R : Type*) [CommRing R] : Submodule R (Matrix ι ι R) where
  carrier := {M : Matrix ι ι R | Mᵀ = -M ∧ ∀ i, M i i = 0}
  zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
  add_mem' {A B} hA hB :=
    ⟨by rw [transpose_add, hA.1, hB.1, neg_add], fun i ↦ by simp [hA.2 i, hB.2 i]⟩
  smul_mem' c {A} hA :=
    ⟨by rw [transpose_smul, hA.1, smul_neg], fun i ↦ by simp [hA.2 i]⟩

/-- Definitional carrier equation for `Matrix.altMatrixSubmodule`. -/
theorem altMatrixSubmodule_def (ι R : Type*) [CommRing R] :
    (altMatrixSubmodule ι R : Set (Matrix ι ι R)) =
      {M : Matrix ι ι R | Mᵀ = -M ∧ ∀ i, M i i = 0} :=
  rfl

section SubmoduleAndBasis

variable {ι κ R : Type*} [CommRing R]

theorem mem_altMatrixSubmodule_iff {M : Matrix ι ι R} :
    M ∈ altMatrixSubmodule ι R ↔ Mᵀ = -M ∧ ∀ i, M i i = 0 :=
  Iff.rfl

/-- Off-diagonal antisymmetry `M j i = -M i j` for `M ∈ Matrix.altMatrixSubmodule ι R`. -/
theorem apply_symm_of_mem_altMatrixSubmodule {M : Matrix ι ι R}
    (hM : M ∈ altMatrixSubmodule ι R) (i j : ι) :
    M j i = -M i j := by
  simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hM.1 i) j

/-- Transposing a matrix in `Matrix.altMatrixSubmodule ι R` preserves membership. -/
theorem transpose_mem_altMatrixSubmodule {M : Matrix ι ι R}
    (hM : M ∈ altMatrixSubmodule ι R) :
    Mᵀ ∈ altMatrixSubmodule ι R := by
  rw [hM.1]
  exact (altMatrixSubmodule ι R).neg_mem hM

theorem transpose_mem_altMatrixSubmodule_iff {M : Matrix ι ι R} :
    Mᵀ ∈ altMatrixSubmodule ι R ↔ M ∈ altMatrixSubmodule ι R :=
  ⟨fun h ↦ transpose_transpose M ▸ transpose_mem_altMatrixSubmodule h,
    transpose_mem_altMatrixSubmodule⟩

/-- When `2` is a unit in `R`, a matrix belongs to `Matrix.altMatrixSubmodule ι R` if and only if
it is skew-symmetric (`Mᵀ = -M`), because `2 • M i i = 0` forces `M i i = 0`. -/
theorem mem_altMatrixSubmodule_iff_transpose_eq_neg (h2 : IsUnit (2 : R)) {M : Matrix ι ι R} :
    M ∈ altMatrixSubmodule ι R ↔ Mᵀ = -M :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, diag_eq_zero_of_transpose_eq_neg h h2.eq_zero_of_add_self_eq_zero⟩⟩

/-- Over a finite index type `ι`, a matrix belongs to `Matrix.altMatrixSubmodule ι R` if and only
if its associated bilinear form `Matrix.toBilin' M` is alternating. -/
theorem mem_altMatrixSubmodule_iff_isAlt_toBilin' [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} :
    M ∈ altMatrixSubmodule ι R ↔ LinearMap.IsAlt (toBilin' M) := by
  refine ⟨fun hM x ↦ ?_, fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · rw [toBilin'_apply, ← Finset.sum_product']
    refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
      Prod.swap_swap
    · simp only [Prod.fst_swap, Prod.snd_swap, apply_symm_of_mem_altMatrixSubmodule hM p.1 p.2]
      ring
    · obtain ⟨i, j⟩ := p
      obtain rfl : i = j := congrArg Prod.fst hswap.symm
      simp [hM.2] at hp
  · ext i j
    have hij := h (Pi.single i 1 + Pi.single j 1)
    simp only [map_add, LinearMap.add_apply, h (Pi.single i 1), h (Pi.single j 1), zero_add,
      add_zero] at hij
    simpa [toBilin'_apply', transpose_apply, Matrix.neg_apply, eq_neg_iff_add_eq_zero,
      add_comm] using hij
  · simpa [toBilin'_apply'] using h (Pi.single i 1)

/-- Congruence `Pᵀ * N * P` preserves `Matrix.altMatrixSubmodule` in every characteristic. -/
theorem transpose_mul_mul_mem_altMatrixSubmodule [Fintype ι] {N : Matrix ι ι R}
    (hN : N ∈ altMatrixSubmodule ι R) (P : Matrix ι κ R) :
    Pᵀ * N * P ∈ altMatrixSubmodule κ R := by
  refine ⟨by simp [transpose_mul, hN.1, Matrix.mul_assoc], fun k ↦ ?_⟩
  simp only [Matrix.mul_apply, transpose_apply]
  have hsum : (∑ a : ι, (∑ b : ι, P b k * N b a) * P a k) =
      ∑ p : ι × ι, P p.2 k * P p.1 k * N p.2 p.1 := by
    simp_rw [Finset.sum_mul, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
    Prod.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap, apply_symm_of_mem_altMatrixSubmodule hN p.1 p.2]
    ring
  · obtain ⟨a, b⟩ := p
    obtain rfl : a = b := congrArg Prod.fst hswap.symm
    simp [hN.2] at hp

/-- Congruence `M * H * Mᵀ` preserves `Matrix.altMatrixSubmodule` in every characteristic. -/
theorem mul_mul_transpose_mem_altMatrixSubmodule [Fintype κ] {H : Matrix κ κ R}
    (hH : H ∈ altMatrixSubmodule κ R) (M : Matrix ι κ R) :
    M * H * Mᵀ ∈ altMatrixSubmodule ι R := by
  simpa [Matrix.mul_assoc] using transpose_mul_mul_mem_altMatrixSubmodule hH Mᵀ

/-- The elementary skew-symmetric basis matrix `E_{ij} - E_{ji}` (`single i j 1 - single j i 1`). -/
@[expose]
def altBasisMatrix [DecidableEq ι] (i j : ι) : Matrix ι ι R :=
  single i j 1 - single j i 1

/-- Definitional unfolding of `Matrix.altBasisMatrix`. -/
theorem altBasisMatrix_def [DecidableEq ι] (i j : ι) :
    (altBasisMatrix i j : Matrix ι ι R) = single i j 1 - single j i 1 :=
  rfl

@[simp, grind =]
theorem altBasisMatrix_apply [DecidableEq ι] (i j a b : ι) :
    (altBasisMatrix i j : Matrix ι ι R) a b =
      (if i = a ∧ j = b then 1 else 0) - (if j = a ∧ i = b then 1 else 0) := by
  simp [altBasisMatrix_def, single_apply]

@[simp]
theorem transpose_altBasisMatrix [DecidableEq ι] (i j : ι) :
    (altBasisMatrix i j : Matrix ι ι R)ᵀ = -altBasisMatrix i j :=
  transpose_single_sub_single i j 1

theorem altBasisMatrix_swap [DecidableEq ι] (i j : ι) :
    (altBasisMatrix j i : Matrix ι ι R) = -altBasisMatrix i j := by
  simp [altBasisMatrix_def, neg_sub]

@[simp]
theorem altBasisMatrix_self [DecidableEq ι] (i : ι) :
    (altBasisMatrix i i : Matrix ι ι R) = 0 :=
  sub_self _

theorem altBasisMatrix_diag [DecidableEq ι] (i j k : ι) :
    (altBasisMatrix i j : Matrix ι ι R) k k = 0 := by
  simp [altBasisMatrix_apply, and_comm]

/-- Every elementary skew matrix `Matrix.altBasisMatrix i j` belongs to
`Matrix.altMatrixSubmodule ι R`. -/
theorem altBasisMatrix_mem_altMatrixSubmodule [DecidableEq ι] (i j : ι) :
    (altBasisMatrix i j : Matrix ι ι R) ∈ altMatrixSubmodule ι R :=
  ⟨transpose_altBasisMatrix i j, altBasisMatrix_diag i j⟩

/-- Bundled element of `Matrix.altMatrixSubmodule ι R` corresponding to `Matrix.altBasisMatrix i j`.
-/
@[expose]
def altBasisMatrixSubmodule [DecidableEq ι] (i j : ι) : altMatrixSubmodule ι R :=
  ⟨altBasisMatrix i j, altBasisMatrix_mem_altMatrixSubmodule i j⟩

/-- Definitional unfolding of `Matrix.altBasisMatrixSubmodule`. -/
theorem altBasisMatrixSubmodule_def [DecidableEq ι] (i j : ι) :
    (altBasisMatrixSubmodule i j : altMatrixSubmodule ι R) =
      ⟨altBasisMatrix i j, altBasisMatrix_mem_altMatrixSubmodule i j⟩ :=
  rfl

@[simp, grind =]
theorem coe_altBasisMatrixSubmodule [DecidableEq ι] (i j : ι) :
    ((altBasisMatrixSubmodule i j : altMatrixSubmodule ι R) : Matrix ι ι R) =
      altBasisMatrix i j :=
  rfl

theorem altBasisMatrixSubmodule_swap [DecidableEq ι] (i j : ι) :
    (altBasisMatrixSubmodule j i : altMatrixSubmodule ι R) = -altBasisMatrixSubmodule i j :=
  Subtype.ext (altBasisMatrix_swap i j)

@[simp]
theorem altBasisMatrixSubmodule_self [DecidableEq ι] (i : ι) :
    (altBasisMatrixSubmodule i i : altMatrixSubmodule ι R) = 0 :=
  Subtype.ext (altBasisMatrix_self i)

end SubmoduleAndBasis

end Matrix

/-! ### 2. Exterior `2`-Form Isomorphism and Pullback Congruence -/

namespace AlternatingMap

section StdCovectorWedge

variable {ι R : Type*} [CommRing R]

/-- The elementary coordinate alternating `2`-form `e_i^* ∧ e_j^*` on `ι → R`, sending `(v, w)` to
`v i * w j - v j * w i`. -/
@[expose]
def stdCovectorWedge (i j : ι) : AlternatingMap R (ι → R) R (Fin 2) where
  toFun v := v 0 i * v 1 j - v 0 j * v 1 i
  map_update_add' v k x y := by
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
        Pi.add_apply]; ring
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
        Pi.add_apply]; ring
  map_update_smul' v k c x := by
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  map_eq_zero_of_eq' v k l hv hkl := by
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · have hv' : v 0 = v 1 := hv; rw [hv']; ring
    · have hv' : v 1 = v 0 := hv; rw [hv']; ring
    · exact absurd rfl hkl

/-- Definitional unfolding of `AlternatingMap.stdCovectorWedge` as a function on `Fin 2 → ι → R`.
-/
theorem stdCovectorWedge_def (i j : ι) :
    (stdCovectorWedge i j : (Fin 2 → ι → R) → R) =
      fun v ↦ v 0 i * v 1 j - v 0 j * v 1 i :=
  rfl

@[simp, grind =]
theorem stdCovectorWedge_apply (i j : ι) (v : Fin 2 → ι → R) :
    stdCovectorWedge i j v = v 0 i * v 1 j - v 0 j * v 1 i :=
  rfl

theorem stdCovectorWedge_swap (i j : ι) :
    (stdCovectorWedge j i : AlternatingMap R (ι → R) R (Fin 2)) = -stdCovectorWedge i j := by
  ext v; simp [neg_sub]

@[simp]
theorem stdCovectorWedge_self (i : ι) :
    (stdCovectorWedge i i : AlternatingMap R (ι → R) R (Fin 2)) = 0 := by
  ext v; rw [stdCovectorWedge_apply, sub_self, zero_apply]

end StdCovectorWedge

end AlternatingMap

namespace Matrix

section AlternatingEquiv

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Canonical `R`-linear isomorphism
`AlternatingMap R (ι → R) R (Fin 2) ≃ₗ[R] altMatrixSubmodule ι R` sending an alternating `2`-form
`β` on `ι → R` to its coordinate matrix `M_β i j = β ![Pi.single i 1, Pi.single j 1]`, with
explicit inverse sending `M` to `(v, w) ↦ ∑ i, ∑ j, v i * M i j * w j`. -/
@[expose]
def alternatingMapEquivAltMatrix :
    AlternatingMap R (ι → R) R (Fin 2) ≃ₗ[R] altMatrixSubmodule ι R where
  toFun β :=
    ⟨LinearMap.BilinForm.toMatrix' β.toMultilinearMap.toBilinMap,
      mem_altMatrixSubmodule_iff_isAlt_toBilin'.mpr (by
        rw [toBilin'_toMatrix']
        exact β.isAlt_toBilinMap)⟩
  map_add' β₁ β₂ := Subtype.ext (by ext i j; simp)
  map_smul' c β := Subtype.ext (by ext i j; simp)
  invFun M := (mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp M.property).toAlternatingMap
  left_inv β := by
    ext v
    change LinearMap.IsAlt.toAlternatingMap _ v = β v
    rw [LinearMap.IsAlt.toAlternatingMap_apply, toBilin'_toMatrix',
      MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap]
    exact congrArg β (funext fun k ↦ by fin_cases k <;> rfl)
  right_inv M := Subtype.ext <| by
    ext i j
    change LinearMap.BilinForm.toMatrix'
      (LinearMap.IsAlt.toAlternatingMap _).toMultilinearMap.toBilinMap i j = M.val i j
    rw [LinearMap.IsAlt.toBilinMap_toAlternatingMap, LinearMap.BilinForm.toMatrix'_toBilin']

/-- Definitional unfolding of `Matrix.alternatingMapEquivAltMatrix` on `β`. -/
theorem alternatingMapEquivAltMatrix_def (β : AlternatingMap R (ι → R) R (Fin 2)) :
    (alternatingMapEquivAltMatrix β : Matrix ι ι R) =
      LinearMap.BilinForm.toMatrix' β.toMultilinearMap.toBilinMap :=
  rfl

@[simp, grind =]
theorem coe_alternatingMapEquivAltMatrix_apply
    (β : AlternatingMap R (ι → R) R (Fin 2)) (i j : ι) :
    (alternatingMapEquivAltMatrix β : Matrix ι ι R) i j =
      β ![Pi.single i 1, Pi.single j 1] := by
  rw [alternatingMapEquivAltMatrix_def, LinearMap.BilinForm.toMatrix'_apply,
    MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap]

/-- Evaluating `Matrix.alternatingMapEquivAltMatrix.symm M` on `v : Fin 2 → ι → R` yields
`∑ i, ∑ j, v 0 i * M.1 i j * v 1 j`. -/
@[simp, grind =]
theorem alternatingMapEquivAltMatrix_symm_apply
    (M : altMatrixSubmodule ι R) (v : Fin 2 → ι → R) :
    alternatingMapEquivAltMatrix.symm M v =
      ∑ i : ι, ∑ j : ι, v 0 i * M.val i j * v 1 j := by
  change (mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp M.property).toAlternatingMap v = _
  rw [LinearMap.IsAlt.toAlternatingMap_apply, toBilin'_apply]

/-- Dot-product form of `Matrix.alternatingMapEquivAltMatrix_symm_apply`:
`alternatingMapEquivAltMatrix.symm M v = v 0 ⬝ᵥ M.1 *ᵥ v 1`. -/
theorem alternatingMapEquivAltMatrix_symm_apply'
    (M : altMatrixSubmodule ι R) (v : Fin 2 → ι → R) :
    alternatingMapEquivAltMatrix.symm M v = v 0 ⬝ᵥ M.val *ᵥ v 1 := by
  change (mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp M.property).toAlternatingMap v = _
  rw [LinearMap.IsAlt.toAlternatingMap_apply, toBilin'_apply']

/-- Under `Matrix.alternatingMapEquivAltMatrix`, the elementary coordinate wedge `e_i^* ∧ e_j^*`
maps to the elementary skew matrix `E_{ij} - E_{ji}` (`Matrix.altBasisMatrixSubmodule i j`). -/
@[simp]
theorem alternatingMapEquivAltMatrix_stdCovectorWedge (i j : ι) :
    alternatingMapEquivAltMatrix (AlternatingMap.stdCovectorWedge i j :
      AlternatingMap R (ι → R) R (Fin 2)) =
      altBasisMatrixSubmodule i j := by
  apply Subtype.ext
  ext a b
  rw [coe_altBasisMatrixSubmodule, coe_alternatingMapEquivAltMatrix_apply,
    AlternatingMap.stdCovectorWedge_apply, altBasisMatrix_apply]
  have h0 : (![Pi.single a (1 : R), Pi.single b 1] : Fin 2 → ι → R) 0 = Pi.single a 1 := rfl
  have h1 : (![Pi.single a (1 : R), Pi.single b 1] : Fin 2 → ι → R) 1 = Pi.single b 1 := rfl
  rw [h0, h1]
  simp only [Pi.single_apply]
  by_cases hia : i = a <;> by_cases hjb : j = b <;> by_cases hja : j = a <;> by_cases hib : i = b
    <;> simp_all

@[simp]
theorem alternatingMapEquivAltMatrix_symm_altBasisMatrixSubmodule (i j : ι) :
    alternatingMapEquivAltMatrix.symm (altBasisMatrixSubmodule i j : altMatrixSubmodule ι R) =
      AlternatingMap.stdCovectorWedge i j :=
  alternatingMapEquivAltMatrix.symm_apply_eq.mpr
    (alternatingMapEquivAltMatrix_stdCovectorWedge i j).symm

/-- **Pullback congruence formula.** Pulling back an alternating `2`-form
`β : AlternatingMap R (ι → R) R (Fin 2)` along a linear map `φ : (κ → R) →ₗ[R] (ι → R)` corresponds
under `Matrix.alternatingMapEquivAltMatrix` to congruence `(LinearMap.toMatrix' φ)ᵀ * M_β *
LinearMap.toMatrix' φ`. -/
theorem coe_alternatingMapEquivAltMatrix_compLinearMap
    (β : AlternatingMap R (ι → R) R (Fin 2)) (φ : (κ → R) →ₗ[R] (ι → R)) :
    (alternatingMapEquivAltMatrix (β.compLinearMap φ) : Matrix κ κ R) =
      (LinearMap.toMatrix' φ)ᵀ * (alternatingMapEquivAltMatrix β : Matrix ι ι R) *
        LinearMap.toMatrix' φ := by
  have hcomp :
      ((β.compLinearMap φ).toMultilinearMap.toBilinMap : LinearMap.BilinForm R (κ → R)) =
        LinearMap.BilinForm.comp (β.toMultilinearMap.toBilinMap : LinearMap.BilinForm R (ι → R))
          φ φ := by
    apply LinearMap.ext₂
    intro x y
    rw [MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap,
      AlternatingMap.compLinearMap_apply, LinearMap.BilinForm.comp_apply,
      MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap]
    refine congrArg β (funext fun k ↦ ?_)
    fin_cases k <;> rfl
  rw [alternatingMapEquivAltMatrix_def, hcomp, LinearMap.BilinForm.toMatrix'_comp,
    alternatingMapEquivAltMatrix_def]

/-- Submodule-valued pullback congruence formula for `Matrix.alternatingMapEquivAltMatrix`. -/
theorem alternatingMapEquivAltMatrix_compLinearMap
    (β : AlternatingMap R (ι → R) R (Fin 2)) (φ : (κ → R) →ₗ[R] (ι → R)) :
    alternatingMapEquivAltMatrix (β.compLinearMap φ) =
      ⟨(LinearMap.toMatrix' φ)ᵀ * (alternatingMapEquivAltMatrix β : Matrix ι ι R) *
          LinearMap.toMatrix' φ,
        transpose_mul_mul_mem_altMatrixSubmodule (alternatingMapEquivAltMatrix β).property
          (LinearMap.toMatrix' φ)⟩ :=
  Subtype.ext (coe_alternatingMapEquivAltMatrix_compLinearMap β φ)

end AlternatingEquiv

end Matrix

namespace Module.Basis

section BasisCovectorWedge

variable {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]

/-- The elementary dual-basis wedge `b_i^* ∧ b_j^*` on `V` associated to a basis
`b : Module.Basis ι R V`, sending `(v, w)` to `b.coord i v * b.coord j w - b.coord j v *
b.coord i w`. -/
@[expose]
noncomputable def covectorWedge (b : Module.Basis ι R V) (i j : ι) :
    AlternatingMap R V R (Fin 2) :=
  (AlternatingMap.stdCovectorWedge i j).compLinearMap b.equivFun.toLinearMap

/-- Definitional unfolding of `Module.Basis.covectorWedge`. -/
theorem covectorWedge_def (b : Module.Basis ι R V) (i j : ι) :
    b.covectorWedge i j =
      (AlternatingMap.stdCovectorWedge i j).compLinearMap b.equivFun.toLinearMap :=
  rfl

@[simp, grind =]
theorem covectorWedge_apply (b : Module.Basis ι R V) (i j : ι) (v : Fin 2 → V) :
    b.covectorWedge i j v =
      b.repr (v 0) i * b.repr (v 1) j - b.repr (v 0) j * b.repr (v 1) i := by
  rw [covectorWedge_def, AlternatingMap.compLinearMap_apply, AlternatingMap.stdCovectorWedge_apply]
  rfl

end BasisCovectorWedge

section BasisAlternatingEquiv

variable {ι κ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]

/-- Canonical basis-indexed `R`-linear isomorphism
`AlternatingMap R V R (Fin 2) ≃ₗ[R] Matrix.altMatrixSubmodule ι R` sending `β` to the alternating
matrix `M_β i j = β ![b i, b j]`. -/
noncomputable def alternatingMapEquivAltMatrix (b : Module.Basis ι R V) :
    AlternatingMap R V R (Fin 2) ≃ₗ[R] Matrix.altMatrixSubmodule ι R := by
  classical
  exact (AlternatingMap.domLCongr R R (Fin 2) R b.equivFun).trans
    Matrix.alternatingMapEquivAltMatrix

@[simp, grind =]
theorem coe_alternatingMapEquivAltMatrix_apply (b : Module.Basis ι R V)
    (β : AlternatingMap R V R (Fin 2)) (i j : ι) :
    (b.alternatingMapEquivAltMatrix β : Matrix ι ι R) i j = β ![b i, b j] := by
  classical
  change (Matrix.alternatingMapEquivAltMatrix
    ((AlternatingMap.domLCongr R R (Fin 2) R b.equivFun) β) : Matrix ι ι R) i j = _
  rw [Matrix.coe_alternatingMapEquivAltMatrix_apply, AlternatingMap.domLCongr_apply,
    AlternatingMap.compLinearMap_apply]
  congr 1
  ext k
  fin_cases k <;> simp

@[simp, grind =]
theorem alternatingMapEquivAltMatrix_symm_apply (b : Module.Basis ι R V)
    (M : Matrix.altMatrixSubmodule ι R) (v : Fin 2 → V) :
    b.alternatingMapEquivAltMatrix.symm M v =
      ∑ i : ι, ∑ j : ι, b.repr (v 0) i * M.val i j * b.repr (v 1) j := by
  classical
  change ((AlternatingMap.domLCongr R R (Fin 2) R b.equivFun).symm
    (Matrix.alternatingMapEquivAltMatrix.symm M)) v = _
  rw [AlternatingMap.domLCongr_symm, AlternatingMap.domLCongr_apply,
    AlternatingMap.compLinearMap_apply, Matrix.alternatingMapEquivAltMatrix_symm_apply]
  rfl

/-- Under `b.alternatingMapEquivAltMatrix`, the dual-basis wedge `b.covectorWedge i j` maps to the
elementary skew matrix `Matrix.altBasisMatrixSubmodule i j`. -/
@[simp]
theorem alternatingMapEquivAltMatrix_covectorWedge [DecidableEq ι] (b : Module.Basis ι R V)
    (i j : ι) :
    b.alternatingMapEquivAltMatrix (b.covectorWedge i j) =
      Matrix.altBasisMatrixSubmodule i j := by
  apply Subtype.ext
  ext a c
  rw [Matrix.coe_altBasisMatrixSubmodule, coe_alternatingMapEquivAltMatrix_apply,
    covectorWedge_apply, Matrix.altBasisMatrix_apply]
  have h0 : (![b a, b c] : Fin 2 → V) 0 = b a := rfl
  have h1 : (![b a, b c] : Fin 2 → V) 1 = b c := rfl
  rw [h0, h1, b.repr_self, b.repr_self]
  simp only [Finsupp.single_apply]
  by_cases hia : i = a <;> by_cases hjc : j = c <;> by_cases hja : j = a <;> by_cases hic : i = c
    <;> simp_all

private lemma coe_alternatingMapEquivAltMatrix_eq_domLCongr [DecidableEq ι]
    (b : Module.Basis ι R V) (β : AlternatingMap R V R (Fin 2)) :
    (b.alternatingMapEquivAltMatrix β : Matrix ι ι R) =
      (Matrix.alternatingMapEquivAltMatrix
        ((AlternatingMap.domLCongr R R (Fin 2) R b.equivFun) β) : Matrix ι ι R) := by
  ext i j
  rw [coe_alternatingMapEquivAltMatrix_apply, Matrix.coe_alternatingMapEquivAltMatrix_apply,
    AlternatingMap.domLCongr_apply, AlternatingMap.compLinearMap_apply]
  exact congrArg β (funext fun m ↦ by fin_cases m <;> simp)

/-- Basis-indexed pullback congruence formula: for bases `b : Basis ι R V` and `c : Basis κ R W` and
a linear map `φ : W →ₗ[R] V`, pulling back `β : AlternatingMap R V R (Fin 2)` along `φ` corresponds
to `(LinearMap.toMatrix c b φ)ᵀ * M_β * LinearMap.toMatrix c b φ`. -/
theorem coe_alternatingMapEquivAltMatrix_compLinearMap [DecidableEq κ]
    (b : Module.Basis ι R V) (c : Module.Basis κ R W)
    (β : AlternatingMap R V R (Fin 2)) (φ : W →ₗ[R] V) :
    (c.alternatingMapEquivAltMatrix (β.compLinearMap φ) : Matrix κ κ R) =
      (LinearMap.toMatrix c b φ)ᵀ * (b.alternatingMapEquivAltMatrix β : Matrix ι ι R) *
        LinearMap.toMatrix c b φ := by
  classical
  let ψ : (κ → R) →ₗ[R] (ι → R) :=
    b.equivFun.toLinearMap ∘ₗ φ ∘ₗ c.equivFun.symm.toLinearMap
  have hmat : LinearMap.toMatrix' ψ = LinearMap.toMatrix c b φ := by
    ext i k
    simp [ψ, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
  have hpull :
      (AlternatingMap.domLCongr R R (Fin 2) R c.equivFun) (β.compLinearMap φ) =
        ((AlternatingMap.domLCongr R R (Fin 2) R b.equivFun) β).compLinearMap ψ := by
    ext u
    simp [ψ, AlternatingMap.compLinearMap_apply]
  rw [coe_alternatingMapEquivAltMatrix_eq_domLCongr c, hpull,
    Matrix.coe_alternatingMapEquivAltMatrix_compLinearMap, hmat,
    ← coe_alternatingMapEquivAltMatrix_eq_domLCongr b]

/-- Submodule-valued basis-indexed pullback congruence formula. -/
theorem alternatingMapEquivAltMatrix_compLinearMap [DecidableEq κ]
    (b : Module.Basis ι R V) (c : Module.Basis κ R W)
    (β : AlternatingMap R V R (Fin 2)) (φ : W →ₗ[R] V) :
    c.alternatingMapEquivAltMatrix (β.compLinearMap φ) =
      ⟨(LinearMap.toMatrix c b φ)ᵀ * (b.alternatingMapEquivAltMatrix β : Matrix ι ι R) *
          LinearMap.toMatrix c b φ,
        Matrix.transpose_mul_mul_mem_altMatrixSubmodule (b.alternatingMapEquivAltMatrix β).property
          (LinearMap.toMatrix c b φ)⟩ :=
  Subtype.ext (coe_alternatingMapEquivAltMatrix_compLinearMap b c β φ)

end BasisAlternatingEquiv

end Module.Basis

/-! ### 3. Dual Functional Trace Representation -/

namespace Matrix

section BasisExpansion

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Contracting an elementary skew matrix `E_{ij} - E_{ji}` on the left with any matrix `X`
satisfying `Xᵀ = -X` yields `trace ((E_{ij} - E_{ji}) * X) = 2 * X j i` in every characteristic. -/
theorem trace_altBasisMatrix_mul_of_transpose_eq_neg {X : Matrix ι ι R} (hX : Xᵀ = -X) (i j : ι) :
    trace (altBasisMatrix i j * X) = 2 * X j i := by
  have hsymm : X i j = -X j i := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hX j) i
  rw [altBasisMatrix_def, sub_mul, trace_sub, trace_single_mul, trace_single_mul, one_smul,
    one_smul, hsymm, sub_neg_eq_add, two_mul]

/-- Contracting an elementary skew matrix `E_{ij} - E_{ji}` on the right with any matrix `X`
satisfying `Xᵀ = -X` yields `trace (X * (E_{ij} - E_{ji})) = 2 * X j i` in every characteristic. -/
theorem trace_mul_altBasisMatrix_of_transpose_eq_neg {X : Matrix ι ι R} (hX : Xᵀ = -X) (i j : ι) :
    trace (X * altBasisMatrix i j) = 2 * X j i := by
  rw [trace_mul_comm, trace_altBasisMatrix_mul_of_transpose_eq_neg hX]

/-- For `M ∈ Matrix.altMatrixSubmodule ι R`, doubling `M` expands over all index pairs as
`∑ i, ∑ j, M i j • altBasisMatrix i j`. -/
theorem two_smul_eq_sum_altBasisMatrix {M : Matrix ι ι R} (hM : M ∈ altMatrixSubmodule ι R) :
    (2 : R) • M = ∑ i : ι, ∑ j : ι, M i j • altBasisMatrix i j := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, two_mul, Matrix.sum_apply, altBasisMatrix_def,
    Matrix.sub_apply, single_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : ι, ∑ j : ι, M i j * if i = a ∧ j = b then (1 : R) else 0) = M a b := by
    simp [ite_and]
  have h2 : (∑ i : ι, ∑ j : ι, M i j * if j = a ∧ i = b then (1 : R) else 0) = -M a b := by
    rw [Finset.sum_comm]
    simp [ite_and, apply_symm_of_mem_altMatrixSubmodule hM a b]
  rw [h1, h2, sub_neg_eq_add]

/-- When `2` is a unit in `R`, every `M : Matrix.altMatrixSubmodule ι R` decomposes as
`(↑h2.unit⁻¹ : R) • ∑ i, ∑ j, M i j • altBasisMatrixSubmodule i j`. -/
theorem eq_sum_altBasisMatrixSubmodule (h2 : IsUnit (2 : R)) (M : altMatrixSubmodule ι R) :
    M = (↑h2.unit⁻¹ : R) • ∑ i : ι, ∑ j : ι, M.val i j • altBasisMatrixSubmodule i j := by
  apply Subtype.ext
  have hval := two_smul_eq_sum_altBasisMatrix M.property
  have hcoe :
      ((∑ i : ι, ∑ j : ι, M.val i j • altBasisMatrixSubmodule i j : altMatrixSubmodule ι R) :
          Matrix ι ι R) =
        ∑ i : ι, ∑ j : ι, M.val i j • altBasisMatrix i j := by
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_altBasisMatrixSubmodule]
  rw [Submodule.coe_smul, hcoe, ← hval, smul_smul, Units.inv_mul_of_eq h2.unit_spec, one_smul]

end BasisExpansion

section SkewDualMatrixDefs

variable {ι R : Type*} [CommRing R] [DecidableEq ι]

/-- The skew-symmetric representing matrix `H̃` of a linear functional
`H : altMatrixSubmodule ι R →ₗ[R] R` when `2` is a unit in `R`, with `(i, j)`-entry
`(↑h2.unit⁻¹ : R) * H (altBasisMatrixSubmodule j i)`. -/
@[expose]
noncomputable def skewDualMatrix (H : altMatrixSubmodule ι R →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    Matrix ι ι R :=
  of fun i j ↦ (↑h2.unit⁻¹ : R) * H (altBasisMatrixSubmodule j i)

/-- Definitional unfolding of `Matrix.skewDualMatrix`. -/
theorem skewDualMatrix_def (H : altMatrixSubmodule ι R →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    skewDualMatrix H h2 = of fun i j ↦ (↑h2.unit⁻¹ : R) * H (altBasisMatrixSubmodule j i) :=
  rfl

@[simp, grind =]
theorem skewDualMatrix_apply (H : altMatrixSubmodule ι R →ₗ[R] R) (h2 : IsUnit (2 : R))
    (i j : ι) :
    skewDualMatrix H h2 i j = (↑h2.unit⁻¹ : R) * H (altBasisMatrixSubmodule j i) :=
  rfl

/-- `Matrix.skewDualMatrix H h2` belongs to `Matrix.altMatrixSubmodule ι R`. -/
theorem skewDualMatrix_mem_altMatrixSubmodule (H : altMatrixSubmodule ι R →ₗ[R] R)
    (h2 : IsUnit (2 : R)) :
    skewDualMatrix H h2 ∈ altMatrixSubmodule ι R := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    rw [transpose_apply, Matrix.neg_apply, skewDualMatrix_apply, skewDualMatrix_apply,
      altBasisMatrixSubmodule_swap j i, map_neg, mul_neg]
  · rw [skewDualMatrix_apply, altBasisMatrixSubmodule_self, map_zero, mul_zero]

@[simp]
theorem transpose_skewDualMatrix (H : altMatrixSubmodule ι R →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    (skewDualMatrix H h2)ᵀ = -skewDualMatrix H h2 :=
  (skewDualMatrix_mem_altMatrixSubmodule H h2).1

end SkewDualMatrixDefs

section DualTraceFormulas

variable {ι κ R : Type*} [CommRing R]

/-- **Dual functional trace representation on `Matrix.altMatrixSubmodule`.** When `2` is a unit in
`R`, every linear functional `H : altMatrixSubmodule ι R →ₗ[R] R` is represented on all
`M ∈ altMatrixSubmodule ι R` by `H ⟨M, hM⟩ = trace (skewDualMatrix H h2 * M)`. -/
theorem trace_skewDualMatrix_mul [Fintype ι] [DecidableEq ι]
    (H : altMatrixSubmodule ι R →ₗ[R] R) (h2 : IsUnit (2 : R))
    {M : Matrix ι ι R} (hM : M ∈ altMatrixSubmodule ι R) :
    trace (skewDualMatrix H h2 * M) = H ⟨M, hM⟩ := by
  conv_rhs => rw [eq_sum_altBasisMatrixSubmodule h2 ⟨M, hM⟩]
  simp only [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  rw [trace]
  simp_rw [diag_apply, Matrix.mul_apply, skewDualMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Combined congruence and dual trace formula on `Matrix.altMatrixSubmodule`: for any
`N ∈ altMatrixSubmodule ι R` and `P : Matrix ι κ R`, evaluating `H` on `Pᵀ * N * P` equals
`trace (skewDualMatrix H h2 * Pᵀ * N * P)`. -/
theorem apply_transpose_mul_mul_eq_trace_skewDualMatrix [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : altMatrixSubmodule κ R →ₗ[R] R) (h2 : IsUnit (2 : R))
    {N : Matrix ι ι R} (hN : N ∈ altMatrixSubmodule ι R) (P : Matrix ι κ R) :
    H ⟨Pᵀ * N * P, transpose_mul_mul_mem_altMatrixSubmodule hN P⟩ =
      trace (skewDualMatrix H h2 * Pᵀ * N * P) := by
  rw [← trace_skewDualMatrix_mul H h2 (transpose_mul_mul_mem_altMatrixSubmodule hN P)]
  simp only [Matrix.mul_assoc]

/-- The skew-symmetric representing matrix of a linear functional
`H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R` on exterior `2`-forms when `2` is a unit in `R`,
with `(i, j)`-entry `(↑h2.unit⁻¹ : R) * H (stdCovectorWedge j i)`. -/
@[expose]
noncomputable def altMapDualMatrix [Fintype ι] [DecidableEq ι]
    (H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R)) : Matrix ι ι R :=
  skewDualMatrix (H.comp alternatingMapEquivAltMatrix.symm.toLinearMap) h2

/-- Definitional unfolding of `Matrix.altMapDualMatrix` via `Matrix.skewDualMatrix`. -/
theorem altMapDualMatrix_def [Fintype ι] [DecidableEq ι]
    (H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    altMapDualMatrix H h2 =
      skewDualMatrix (H.comp alternatingMapEquivAltMatrix.symm.toLinearMap) h2 :=
  rfl

@[simp, grind =]
theorem altMapDualMatrix_apply [Fintype ι] [DecidableEq ι]
    (H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R)) (i j : ι) :
    altMapDualMatrix H h2 i j = (↑h2.unit⁻¹ : R) * H (AlternatingMap.stdCovectorWedge j i) := by
  rw [altMapDualMatrix_def, skewDualMatrix_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, alternatingMapEquivAltMatrix_symm_altBasisMatrixSubmodule]

/-- `Matrix.altMapDualMatrix H h2` belongs to `Matrix.altMatrixSubmodule ι R`. -/
theorem altMapDualMatrix_mem_altMatrixSubmodule [Fintype ι] [DecidableEq ι]
    (H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    altMapDualMatrix H h2 ∈ altMatrixSubmodule ι R :=
  skewDualMatrix_mem_altMatrixSubmodule _ h2

@[simp]
theorem transpose_altMapDualMatrix [Fintype ι] [DecidableEq ι]
    (H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    (altMapDualMatrix H h2)ᵀ = -altMapDualMatrix H h2 :=
  (altMapDualMatrix_mem_altMatrixSubmodule H h2).1

/-- **Dual functional trace formula on `AlternatingMap`.** For every
`γ : AlternatingMap R (ι → R) R (Fin 2)`, `H γ = trace (altMapDualMatrix H h2 * M_γ)`. -/
theorem altMapDual_eq_trace [Fintype ι] [DecidableEq ι]
    (H : AlternatingMap R (ι → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R))
    (γ : AlternatingMap R (ι → R) R (Fin 2)) :
    H γ = trace (altMapDualMatrix H h2 * (alternatingMapEquivAltMatrix γ : Matrix ι ι R)) := by
  rw [altMapDualMatrix_def,
    trace_skewDualMatrix_mul _ h2 (alternatingMapEquivAltMatrix γ).property]
  simp

/-- **Combined pullback and dual trace formula.** For any linear map
`φ : (κ → R) →ₗ[R] (ι → R)`, `β : AlternatingMap R (ι → R) R (Fin 2)`, and dual functional
`H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R`,
`H (β.compLinearMap φ) = trace (altMapDualMatrix H h2 * M_φᵀ * M_β * M_φ)`. -/
theorem altMapDual_compLinearMap_eq_trace [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R))
    (β : AlternatingMap R (ι → R) R (Fin 2)) (φ : (κ → R) →ₗ[R] (ι → R)) :
    H (β.compLinearMap φ) =
      trace (altMapDualMatrix H h2 * (LinearMap.toMatrix' φ)ᵀ *
        (alternatingMapEquivAltMatrix β : Matrix ι ι R) * LinearMap.toMatrix' φ) := by
  rw [altMapDual_eq_trace H h2 (β.compLinearMap φ), coe_alternatingMapEquivAltMatrix_compLinearMap]
  simp only [Matrix.mul_assoc]

end DualTraceFormulas

/-! ### 4. Perfectness of the Skew-Symmetric Trace Pairing & Isotropic Equivalence -/

section TracePerfection

variable {ι κ R : Type*} [CommRing R]

/-- **Perfectness of the trace pairing on `Matrix.altMatrixSubmodule` (left kernel).** When `2` is a
unit in `R` and `X ∈ altMatrixSubmodule ι R`, `trace (X * N) = 0` for all
`N ∈ altMatrixSubmodule ι R` if and only if `X = 0`. -/
theorem trace_mul_alt_eq_zero_iff [Fintype ι] (h2 : IsUnit (2 : R)) {X : Matrix ι ι R}
    (hX : X ∈ altMatrixSubmodule ι R) :
    (∀ N ∈ altMatrixSubmodule ι R, trace (X * N) = 0) ↔ X = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h N _ ↦ by rw [h, zero_mul, trace_zero]⟩
  ext i j
  have hij := h (altBasisMatrix j i) (altBasisMatrix_mem_altMatrixSubmodule j i)
  rw [trace_mul_altBasisMatrix_of_transpose_eq_neg hX.1] at hij
  have hmul : (↑h2.unit⁻¹ : R) * ((2 : R) * X i j) = 0 := by
    rw [hij, mul_zero]
  rwa [← mul_assoc, Units.inv_mul_of_eq h2.unit_spec, one_mul] at hmul

/-- **Perfectness of the trace pairing on `Matrix.altMatrixSubmodule` (right kernel).** When `2` is
a unit in `R` and `Y ∈ altMatrixSubmodule ι R`, `trace (N * Y) = 0` for all
`N ∈ altMatrixSubmodule ι R` if and only if `Y = 0`. -/
theorem trace_alt_mul_eq_zero_iff [Fintype ι] (h2 : IsUnit (2 : R)) {Y : Matrix ι ι R}
    (hY : Y ∈ altMatrixSubmodule ι R) :
    (∀ N ∈ altMatrixSubmodule ι R, trace (N * Y) = 0) ↔ Y = 0 := by
  simp_rw [trace_mul_comm _ Y]
  exact trace_mul_alt_eq_zero_iff h2 hY

/-- **Cyclic trace orthogonality criterion.** When `2` is a unit in `R`, for any
`H ∈ altMatrixSubmodule κ R` and rectangular matrix `M : Matrix ι κ R`,
`(∀ N ∈ altMatrixSubmodule ι R, trace (H * Mᵀ * N * M) = 0)` holds if and only if
`M * H * Mᵀ = 0` (and equivalently `M * Hᵀ * Mᵀ = 0`). -/
theorem forall_trace_mul_transpose_mul_eq_zero_iff [Fintype ι] [Fintype κ] (h2 : IsUnit (2 : R))
    {H : Matrix κ κ R} (hH : H ∈ altMatrixSubmodule κ R) (M : Matrix ι κ R) :
    (∀ N ∈ altMatrixSubmodule ι R, trace (H * Mᵀ * N * M) = 0) ↔ M * H * Mᵀ = 0 := by
  have hcyc : ∀ N : Matrix ι ι R, trace (H * Mᵀ * N * M) = trace ((M * H * Mᵀ) * N) := fun N ↦ by
    rw [trace_mul_comm (H * Mᵀ * N) M]
    simp only [Matrix.mul_assoc]
  simp_rw [hcyc]
  exact trace_mul_alt_eq_zero_iff h2 (mul_mul_transpose_mem_altMatrixSubmodule hH M)

end TracePerfection

section IsotropyAndNondegeneracy

variable {ι κ R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Isotropic bilinear form bridge.** For any square matrix `H : Matrix κ κ R` and rectangular
matrix `M : Matrix ι κ R`, `M * H * Mᵀ = 0` if and only if the linear map
`Matrix.toLin' Mᵀ : (ι → R) →ₗ[R] (κ → R)` pulls back `Matrix.toBilin' Hᵀ` to zero. -/
theorem mul_mul_transpose_eq_zero_iff_toBilin'_comp (H : Matrix κ κ R) (M : Matrix ι κ R) :
    M * H * Mᵀ = 0 ↔ (toBilin' Hᵀ).comp (toLin' Mᵀ) (toLin' Mᵀ) = 0 := by
  rw [toLin'_apply', toBilin'_comp, transpose_transpose,
    map_eq_zero_iff _ (toBilin' (R₁ := R) (n := ι)).injective,
    ← transpose_eq_zero (M := M * H * Mᵀ), transpose_mul, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc]

/-- Explicit bijection `M ↦ Matrix.toLin' Mᵀ` between rectangular matrices `M : Matrix ι κ R`
satisfying `∀ N ∈ altMatrixSubmodule ι R, trace (H * Mᵀ * N * M) = 0` and `R`-linear maps
`φ : (ι → R) →ₗ[R] (κ → R)` isotropic for `Matrix.toBilin' Hᵀ` (`(toBilin' Hᵀ).comp φ φ = 0`),
whenever `2` is a unit in `R` and `H ∈ altMatrixSubmodule κ R`. -/
@[expose]
def isotropicAltTraceEquiv (h2 : IsUnit (2 : R)) {H : Matrix κ κ R}
    (hH : H ∈ altMatrixSubmodule κ R) :
    {M : Matrix ι κ R // ∀ N ∈ altMatrixSubmodule ι R, trace (H * Mᵀ * N * M) = 0} ≃
      {φ : (ι → R) →ₗ[R] (κ → R) // (toBilin' Hᵀ).comp φ φ = 0} where
  toFun M :=
    ⟨toLin' M.valᵀ,
      (mul_mul_transpose_eq_zero_iff_toBilin'_comp H M.val).mp
        ((forall_trace_mul_transpose_mul_eq_zero_iff h2 hH M.val).mp M.property)⟩
  invFun φ :=
    ⟨(LinearMap.toMatrix' φ.val)ᵀ,
      (forall_trace_mul_transpose_mul_eq_zero_iff h2 hH (LinearMap.toMatrix' φ.val)ᵀ).mpr <| by
        rw [mul_mul_transpose_eq_zero_iff_toBilin'_comp H, transpose_transpose, toLin'_apply',
          LinearMap.mulVecLin_toMatrix']
        exact φ.property⟩
  left_inv M := Subtype.ext (by simp)
  right_inv φ := Subtype.ext (by simp)

@[simp, grind =]
theorem coe_isotropicAltTraceEquiv_apply (h2 : IsUnit (2 : R)) {H : Matrix κ κ R}
    (hH : H ∈ altMatrixSubmodule κ R)
    (M : {M : Matrix ι κ R // ∀ N ∈ altMatrixSubmodule ι R, trace (H * Mᵀ * N * M) = 0}) :
    ((isotropicAltTraceEquiv h2 hH M :
        {φ : (ι → R) →ₗ[R] (κ → R) // (toBilin' Hᵀ).comp φ φ = 0}) :
        (ι → R) →ₗ[R] (κ → R)) =
      toLin' M.valᵀ :=
  rfl

@[simp, grind =]
theorem coe_isotropicAltTraceEquiv_symm_apply (h2 : IsUnit (2 : R)) {H : Matrix κ κ R}
    (hH : H ∈ altMatrixSubmodule κ R)
    (φ : {φ : (ι → R) →ₗ[R] (κ → R) // (toBilin' Hᵀ).comp φ φ = 0}) :
    (((isotropicAltTraceEquiv h2 hH).symm φ :
        {M : Matrix ι κ R // ∀ N ∈ altMatrixSubmodule ι R, trace (H * Mᵀ * N * M) = 0}) :
        Matrix ι κ R) =
      (LinearMap.toMatrix' φ.val)ᵀ :=
  rfl

/-- `Matrix.toBilin' (skewDualMatrix H h2)ᵀ` is always an alternating bilinear form on `κ → R`. -/
theorem isAlt_toBilin'_transpose_skewDualMatrix
    (H : altMatrixSubmodule κ R →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    (toBilin' (skewDualMatrix H h2)ᵀ).IsAlt :=
  mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp
    (transpose_mem_altMatrixSubmodule (skewDualMatrix_mem_altMatrixSubmodule H h2))

/-- `Matrix.toBilin' (altMapDualMatrix H h2)ᵀ` is always an alternating bilinear form on `κ → R`. -/
theorem isAlt_toBilin'_transpose_altMapDualMatrix
    (H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R)) :
    (toBilin' (altMapDualMatrix H h2)ᵀ).IsAlt :=
  isAlt_toBilin'_transpose_skewDualMatrix _ h2

/-- **Nondegeneracy bridge (`skewDualMatrix` form).** If a functional
`H : altMatrixSubmodule κ R →ₗ[R] R` evaluates on elementary skew matrices as
`H (altBasisMatrixSubmodule i j) = B (Pi.single i 1) (Pi.single j 1)` for a bilinear form `B` on
`κ → R`, then `skewDualMatrix H h2 = (↑h2.unit⁻¹ : R) • (B.toMatrix')ᵀ`. -/
theorem skewDualMatrix_of_bilinForm
    (H : altMatrixSubmodule κ R →ₗ[R] R) (h2 : IsUnit (2 : R))
    (B : LinearMap.BilinForm R (κ → R))
    (hHB : ∀ i j : κ, H (altBasisMatrixSubmodule i j) = B (Pi.single i 1) (Pi.single j 1)) :
    skewDualMatrix H h2 = (↑h2.unit⁻¹ : R) • (LinearMap.BilinForm.toMatrix' B)ᵀ := by
  ext i j
  rw [skewDualMatrix_apply, hHB j i, Matrix.smul_apply, transpose_apply,
    LinearMap.BilinForm.toMatrix'_apply, smul_eq_mul]

/-- **Nondegeneracy bridge (`AlternatingMap` form).** If a functional
`H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R` evaluates on elementary coordinate wedges as
`H (stdCovectorWedge i j) = B (Pi.single i 1) (Pi.single j 1)` for a bilinear form `B` on `κ → R`,
then `altMapDualMatrix H h2 = (↑h2.unit⁻¹ : R) • (B.toMatrix')ᵀ`. -/
theorem altMapDualMatrix_of_bilinForm
    (H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R))
    (B : LinearMap.BilinForm R (κ → R))
    (hHB : ∀ i j : κ,
      H (AlternatingMap.stdCovectorWedge i j) = B (Pi.single i 1) (Pi.single j 1)) :
    altMapDualMatrix H h2 = (↑h2.unit⁻¹ : R) • (LinearMap.BilinForm.toMatrix' B)ᵀ := by
  ext i j
  rw [altMapDualMatrix_apply, hHB j i, Matrix.smul_apply, transpose_apply,
    LinearMap.BilinForm.toMatrix'_apply, smul_eq_mul]

private lemma nondegenerate_smul_unit {M : Type*} [AddCommGroup M] [Module R M]
    (u : Rˣ) {B : LinearMap.BilinForm R M}
    (hB : B.Nondegenerate) : ((u : R) • B).Nondegenerate := by
  refine ⟨fun x hx ↦ hB.1 x fun y ↦ ?_, fun y hy ↦ hB.2 y fun x ↦ ?_⟩
  · have hxy := congrArg ((↑u⁻¹ : R) * ·) (hx y)
    simpa [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] using hxy
  · have hxy := congrArg ((↑u⁻¹ : R) * ·) (hy x)
    simpa [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] using hxy

/-- If `H : altMatrixSubmodule κ R →ₗ[R] R` is induced on elementary skew matrices by a
nondegenerate alternating bilinear form `B` on `κ → R`, then
`Matrix.toBilin' (skewDualMatrix H h2)ᵀ` equals `(↑h2.unit⁻¹ : R) • B` and is both alternating and
nondegenerate. -/
theorem nondegenerate_toBilin'_transpose_skewDualMatrix_of_bilinForm
    (H : altMatrixSubmodule κ R →ₗ[R] R) (h2 : IsUnit (2 : R))
    {B : LinearMap.BilinForm R (κ → R)} (hB : B.Nondegenerate)
    (hHB : ∀ i j : κ, H (altBasisMatrixSubmodule i j) = B (Pi.single i 1) (Pi.single j 1)) :
    (toBilin' (skewDualMatrix H h2)ᵀ).IsAlt ∧ (toBilin' (skewDualMatrix H h2)ᵀ).Nondegenerate := by
  refine ⟨isAlt_toBilin'_transpose_skewDualMatrix H h2, ?_⟩
  rw [skewDualMatrix_of_bilinForm H h2 B hHB, transpose_smul, transpose_transpose, map_smul,
    toBilin'_toMatrix']
  exact nondegenerate_smul_unit h2.unit⁻¹ hB

/-- If `H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R` is induced on elementary coordinate wedges
by a nondegenerate alternating bilinear form `B` on `κ → R`, then
`Matrix.toBilin' (altMapDualMatrix H h2)ᵀ` is both alternating and nondegenerate. -/
theorem nondegenerate_toBilin'_transpose_altMapDualMatrix_of_bilinForm
    (H : AlternatingMap R (κ → R) R (Fin 2) →ₗ[R] R) (h2 : IsUnit (2 : R))
    {B : LinearMap.BilinForm R (κ → R)} (hB : B.Nondegenerate)
    (hHB : ∀ i j : κ,
      H (AlternatingMap.stdCovectorWedge i j) = B (Pi.single i 1) (Pi.single j 1)) :
    (toBilin' (altMapDualMatrix H h2)ᵀ).IsAlt ∧
      (toBilin' (altMapDualMatrix H h2)ᵀ).Nondegenerate := by
  refine ⟨isAlt_toBilin'_transpose_altMapDualMatrix H h2, ?_⟩
  rw [altMapDualMatrix_of_bilinForm H h2 B hHB, transpose_smul, transpose_transpose, map_smul,
    toBilin'_toMatrix']
  exact nondegenerate_smul_unit h2.unit⁻¹ hB

end IsotropyAndNondegeneracy

/-! ### 5. Characteristic-`2` Sharpness over `ZMod 2` -/

section Sharpness

/-- **Characteristic-`2` sharpness over `ZMod 2`.** The off-diagonal swap matrix
`X = [[0, 1], [1, 0]]` belongs to `altMatrixSubmodule (Fin 2) (ZMod 2)` and is nonzero, yet
`trace (X * N) = 0` for every `N ∈ altMatrixSubmodule (Fin 2) (ZMod 2)`, showing that
`IsUnit (2 : R)` cannot be dropped in `Matrix.trace_mul_alt_eq_zero_iff`. -/
theorem skewTracePairing_zmod_two_sharpness :
    let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := of ![![0, 1], ![1, 0]]
    X ∈ altMatrixSubmodule (Fin 2) (ZMod 2) ∧ X ≠ 0 ∧
      ∀ N ∈ altMatrixSubmodule (Fin 2) (ZMod 2), trace (X * N) = 0 := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 2) (ZMod 2) := of ![![0, 1], ![1, 0]]
  refine ⟨⟨by ext i j; fin_cases i <;> fin_cases j <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩, ?_, ?_⟩
  · intro h0
    have h01 : X 0 1 = 0 := by rw [h0]; rfl
    revert h01; decide
  · intro N hN
    have hsymm : N 1 0 = -N 0 1 := apply_symm_of_mem_altMatrixSubmodule hN 0 1
    have hneg : (-N 0 1 : ZMod 2) = N 0 1 := (by decide : ∀ z : ZMod 2, -z = z) (N 0 1)
    rw [trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [X, of_apply, cons_val_zero, cons_val_one,
      zero_mul, one_mul, zero_add, add_zero, hsymm, hneg]
    exact CharTwo.add_self_eq_zero (N 0 1)

end Sharpness

end Matrix
