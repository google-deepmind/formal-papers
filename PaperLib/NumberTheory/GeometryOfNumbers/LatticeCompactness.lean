module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Module.ZLattice.Dual

import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Unimodular Matrix Lattices, Bounded Bases, and Mahler's Compactness Theorem

This module develops the unimodular integer group action on Euclidean column lattices and proves
Mahler's compactness theorem for sequences of invertible real matrices (both primal and dual
variants), together with a concrete hyperbolic non-compactness witness showing sharpness of the
uniform shortest-vector lower bound.

## Main declarations

- **Unimodular group action and dual lattice**: `Matrix.euclideanColLattice_mul_unimodular`,
  `Matrix.abs_det_unimodular`, `Matrix.abs_det_mul_unimodular`, `Matrix.glIntTransposeInv`,
  `Matrix.glIntTransposeInv_val`, `Matrix.coe_glIntTransposeInv`,
  `Matrix.euclideanColLattice_inv_transpose_eq_dual`.
- **Bounded lattice basis criterion**: `Matrix.exists_unimodular_mul_col_norm_le`,
  `Matrix.exists_unimodular_mul_entry_abs_le`.
- **Mahler compactness and dual variant**: `Matrix.mahler_compactness`,
  `Matrix.continuousAt_inv_of_det_ne_zero`, `Matrix.mahler_compactness_dual`.
- **Sharpness witness**: `Matrix.det_diagonal_inv_succ`,
  `Matrix.exists_nonzero_int_norm_mulVec_diagonal_inv_succ`,
  `Matrix.not_tendsto_diagonal_inv_succ_mul_unimodular`.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Module
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace Matrix

/-! ## Unimodular Integer Matrix Action and Dual Lattice Bases -/

section UnimodularAction

/-- Right multiplication by a unimodular integer matrix preserves the Euclidean column lattice
`Matrix.euclideanColLattice`. -/
theorem euclideanColLattice_mul_unimodular {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (U : GL (Fin d) ℤ) :
    (B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast).euclideanColLattice =
      B.euclideanColLattice := by
  ext x
  simp only [mem_euclideanColLattice_iff_ofLp_mem_colLattice, colLattice_mul_gl_eq]

/-- Every unimodular integer matrix `U : GL n ℤ` has determinant of absolute value `1`. -/
theorem abs_det_unimodular {n : Type*} [Fintype n] [DecidableEq n] (U : GL n ℤ) :
    |(U : Matrix n n ℤ).det| = 1 :=
  Int.isUnit_iff_abs_eq.mp (GeneralLinearGroup.det U).isUnit

/-- Right multiplication by a unimodular integer matrix preserves `|B.det|`. -/
theorem abs_det_mul_unimodular {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (U : GL n ℤ) :
    |(B * (U : Matrix n n ℤ).map Int.cast).det| = |B.det| := by
  have hdetU : |((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)).det| = 1 := by
    rw [show ((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)).det = ((U : Matrix n n ℤ).det : ℝ) from
        ((Int.castRingHom ℝ).map_det (U : Matrix n n ℤ)).symm,
      ← Int.cast_abs, abs_det_unimodular U, Int.cast_one]
  rw [det_mul, abs_mul, hdetU, mul_one]

/-- The inverse-transpose `U⁻¹ᵀ` of a unimodular integer matrix `U : GL n ℤ`, viewed as an
element of `GL n ℤ`. -/
def glIntTransposeInv {n : Type*} [Fintype n] [DecidableEq n] (U : GL n ℤ) : GL n ℤ where
  val := (↑U⁻¹ : Matrix n n ℤ)ᵀ
  inv := (U : Matrix n n ℤ)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Definitional matrix entries of `Matrix.glIntTransposeInv`. -/
theorem glIntTransposeInv_val {n : Type*} [Fintype n] [DecidableEq n] (U : GL n ℤ) :
    (glIntTransposeInv U : Matrix n n ℤ) = (↑U⁻¹ : Matrix n n ℤ)ᵀ := by
  rfl

/-- Casting `Matrix.glIntTransposeInv U` to any commutative ring `R` yields `U⁻¹ᵀ`. -/
@[simp]
theorem coe_glIntTransposeInv {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (U : GL n ℤ) :
    ((glIntTransposeInv U : Matrix n n ℤ).map (Int.cast : ℤ → R)) =
      ((U : Matrix n n ℤ).map (Int.cast : ℤ → R))⁻¹ᵀ := by
  let f : ℤ →+* R := Int.castRingHom R
  have hmap_inv : (↑U⁻¹ : Matrix n n ℤ).map f = ((U : Matrix n n ℤ).map f)⁻¹ := by
    have h1 := congrArg (fun g : GL n R ↦ (g : Matrix n n R)) (GeneralLinearGroup.map_inv f U)
    rw [GeneralLinearGroup.coe_inv] at h1
    exact h1
  calc
    ((glIntTransposeInv U : Matrix n n ℤ).map (Int.cast : ℤ → R))
        = ((↑U⁻¹ : Matrix n n ℤ)ᵀ).map f := by rw [glIntTransposeInv_val]; rfl
    _ = ((↑U⁻¹ : Matrix n n ℤ).map f)ᵀ := by rw [Matrix.transpose_map]
    _ = ((U : Matrix n n ℤ).map (Int.cast : ℤ → R))⁻¹ᵀ := by rw [hmap_inv]; rfl

/-- For an invertible square real matrix `B`, the Euclidean column lattice of `B⁻¹ᵀ` is the
dual lattice `ZLattice.dual B.euclideanColLattice`. -/
theorem euclideanColLattice_inv_transpose_eq_dual {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    B⁻¹ᵀ.euclideanColLattice = ZLattice.dual B.euclideanColLattice := by
  have hBt : Bᵀ.det ≠ 0 := by simpa [det_transpose] using hB
  ext x
  rw [mem_euclideanColLattice_iff, ZLattice.mem_dual]
  constructor
  · rintro ⟨z, rfl⟩ y hy
    obtain ⟨w, rfl⟩ := (mem_euclideanColLattice_iff B y).mp hy
    refine ⟨∑ j : Fin d, z j * w j, ?_⟩
    have hmul : (B⁻¹ᵀ)ᵀ * B = 1 := by
      rw [transpose_transpose, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]
    calc
      ⟪WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun j ↦ (z j : ℝ)),
          WithLp.toLp 2 (B *ᵥ fun j ↦ (w j : ℝ))⟫
          = (B⁻¹ᵀ *ᵥ fun j ↦ (z j : ℝ)) ⬝ᵥ (B *ᵥ fun j ↦ (w j : ℝ)) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, mul_comm]
      _ = (fun j ↦ (z j : ℝ)) ⬝ᵥ (((B⁻¹ᵀ)ᵀ * B) *ᵥ fun j ↦ (w j : ℝ)) := by
            rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec]
      _ = (fun j ↦ (z j : ℝ)) ⬝ᵥ (fun j ↦ (w j : ℝ)) := by rw [hmul, one_mulVec]
      _ = ((∑ j : Fin d, z j * w j : ℤ) : ℝ) := by
            simp [dotProduct, Int.cast_sum, Int.cast_mul]
  · intro hx
    have hmem : ∀ j : Fin d,
        ∃ z : ℤ, ⟪x, WithLp.toLp 2 (B.col j)⟫ = z := fun j ↦
      hx _ (by rw [euclideanColLattice_def]; exact Submodule.subset_span ⟨j, rfl⟩)
    choose z hz using hmem
    refine ⟨z, ?_⟩
    have hBt_mul : Bᵀ *ᵥ WithLp.ofLp x = fun j ↦ (z j : ℝ) := by
      ext j
      have hinner : ⟪x, WithLp.toLp 2 (B.col j)⟫ = (Bᵀ *ᵥ WithLp.ofLp x) j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mulVec]
      exact hinner.symm.trans (hz j)
    have hmul_inv : B⁻¹ᵀ *ᵥ (fun j ↦ (z j : ℝ)) = WithLp.ofLp x := by
      rw [← hBt_mul, transpose_nonsing_inv, mulVec_mulVec,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBt), one_mulVec]
    ext i
    exact congrFun hmul_inv i

end UnimodularAction

/-! ## Bounded Lattice Bases via Minkowski's Second Theorem -/

section BoundedBasis

/-- Auxiliary bridge turning any `ℤ`-basis of `B.euclideanColLattice` into a unimodular integer
matrix `U : GL (Fin d) ℤ` whose right-product columns realize the basis vectors. -/
private lemma exists_unimodular_mul_col_eq_basis {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (b : Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℤ
      B.euclideanColLattice) :
    ∃ U : GL (Fin d) ℤ, ∀ j : Fin d,
      WithLp.toLp 2 ((B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast).col j) =
        (b (finCongr finrank_euclideanSpace_fin.symm j) : EuclideanSpace ℝ (Fin d)) := by
  let e : Fin d ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have hmem : ∀ j : Fin d, ∃ z : Fin d → ℤ,
      WithLp.toLp 2 (B *ᵥ fun k ↦ (z k : ℝ)) = (b (e j) : EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ (mem_euclideanColLattice_iff B _).mp (b (e j)).property
  choose z hz using hmem
  let P : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j ↦ z j k
  have hBP_col : ∀ j : Fin d,
      WithLp.toLp 2 ((B * P.map (Int.cast : ℤ → ℝ)).col j) =
        (b (e j) : EuclideanSpace ℝ (Fin d)) := fun j ↦ by
    rw [← hz j]
    ext i
    simp [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct, P]
  have hcol_mem : ∀ j : Fin d, WithLp.toLp 2 (B.col j) ∈ B.euclideanColLattice := fun j ↦ by
    rw [euclideanColLattice_def]
    exact Submodule.subset_span ⟨j, rfl⟩
  let q : Fin d → Fin d → ℤ := fun j k ↦
    b.repr ⟨WithLp.toLp 2 (B.col j), hcol_mem j⟩ (e k)
  have hq : ∀ j : Fin d,
      ∑ k : Fin d, q j k • (b (e k) : EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (B.col j) := by
    intro j
    have hrepr := b.sum_repr ⟨WithLp.toLp 2 (B.col j), hcol_mem j⟩
    have hval := congrArg (fun x : B.euclideanColLattice ↦ (x : EuclideanSpace ℝ (Fin d))) hrepr
    rw [Submodule.coe_sum] at hval
    simp only [AddSubgroupClass.coe_zsmul] at hval
    have hsum_cast :
        (∑ i, b.repr ⟨WithLp.toLp 2 (B.col j), hcol_mem j⟩ i • (b i : EuclideanSpace ℝ (Fin d))) =
          ∑ k : Fin d, q j k • (b (e k) : EuclideanSpace ℝ (Fin d)) :=
      (Equiv.sum_comp e _).symm
    exact hsum_cast.symm.trans hval
  let Q : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j ↦ q j k
  have hBPQ_real : B * (P * Q).map (Int.cast : ℤ → ℝ) = B := by
    ext i j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) (hq j)
    have hlhs :
        (∑ k : Fin d, q j k • (b (e k) : EuclideanSpace ℝ (Fin d))) i =
          ∑ k : Fin d, (q j k : ℝ) * ∑ r : Fin d, B i r * (z k r : ℝ) := by
      simp only [← hBP_col]
      simp [Matrix.mul_apply, P]
    have hrhs : (B * (P * Q).map (Int.cast : ℤ → ℝ)) i j =
        ∑ r : Fin d, B i r * ∑ k : Fin d, (z k r : ℝ) * (q j k : ℝ) := by
      simp [Matrix.mul_apply, P, Q]
    rw [hlhs] at hj
    have hswap : ∑ k : Fin d, (q j k : ℝ) * ∑ r : Fin d, B i r * (z k r : ℝ) =
        ∑ r : Fin d, B i r * ∑ k : Fin d, (z k r : ℝ) * (q j k : ℝ) := by
      calc
        ∑ k : Fin d, (q j k : ℝ) * ∑ r : Fin d, B i r * (z k r : ℝ)
            = ∑ k : Fin d, ∑ r : Fin d, B i r * ((z k r : ℝ) * (q j k : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r : Fin d, ∑ k : Fin d, B i r * ((z k r : ℝ) * (q j k : ℝ)) := Finset.sum_comm
        _ = ∑ r : Fin d, B i r * ∑ k : Fin d, (z k r : ℝ) * (q j k : ℝ) :=
              Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
    rw [hrhs, ← hswap]
    exact hj
  have hPQ : P * Q = 1 := by
    have hunitB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB)
    have hreal : (P * Q).map (Int.cast : ℤ → ℝ) = 1 :=
      hunitB.mul_left_cancel (by simpa [Matrix.mul_assoc] using hBPQ_real)
    ext i j
    have hij := congrFun (congrFun hreal i) j
    by_cases h : i = j
    · subst h; simpa using hij
    · simpa [h] using hij
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  exact ⟨⟨P, Q, hPQ, hQP⟩, hBP_col⟩

/-- **Mahler's bounded-basis criterion (column-norm form)**: every invertible `d × d` real matrix
`B` (`0 < d`) with `0 < |B.det| ≤ C` whose nonzero column-lattice vectors all have Euclidean norm
at least `δ > 0` admits a unimodular right multiplier `U : GL (Fin d) ℤ` whose columns have
Euclidean norm bounded explicitly in terms of `d`, `δ`, and `C`. -/
theorem exists_unimodular_mul_col_norm_le {d : ℕ} (hd : 0 < d) (δ C : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) {B : Matrix (Fin d) (Fin d) ℝ}
    (hBdet_pos : 0 < |B.det|) (hBdet_le : |B.det| ≤ C)
    (hshort : ∀ z : Fin d → ℤ, z ≠ 0 → δ ≤ ‖WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ))‖) :
    ∃ U : GL (Fin d) ℤ, ∀ j : Fin d,
      ‖WithLp.toLp 2 ((B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast).col j)‖ ≤
        max 1 ((d : ℝ) / 2) * (2 ^ d * C /
          (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) *
            δ ^ (d - 1))) := by
  have hB : B.det ≠ 0 := abs_pos.mp hBdet_pos
  have : DiscreteTopology B.euclideanColLattice := discreteTopology_euclideanColLattice hB
  have : IsZLattice ℝ B.euclideanColLattice := isZLattice_euclideanColLattice hB
  let K := ConvexBody.euclideanUnitBall d
  have hK : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall d
  have hsymm : ∀ x ∈ K, -x ∈ K := fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx
  let V : ℝ := volume.real (K : Set (EuclideanSpace ℝ (Fin d)))
  have hV : 0 < V := ConvexBody.volume_real_euclideanUnitBall_pos d
  let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨0, by simpa [finrank_euclideanSpace_fin] using hd⟩
  have hlam0_ge : δ ≤ ZLattice.successiveMin B.euclideanColLattice K i0 := by
    obtain ⟨v, hvL, hv0, hnorm⟩ :=
      ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall B.euclideanColLattice hd
    obtain ⟨z, rfl⟩ := (mem_euclideanColLattice_iff B v).mp hvL
    have hz0 : z ≠ 0 := fun h0 ↦ hv0 (by subst h0; ext i; simp [mulVec])
    exact (hshort z hz0).trans_eq hnorm
  have hlam_ge : ∀ k, δ ≤ ZLattice.successiveMin B.euclideanColLattice K k := fun k ↦
    hlam0_ge.trans (ZLattice.monotone_successiveMin B.euclideanColLattice hK
      (Fin.mk_le_mk.mpr k.val.zero_le))
  have hmink :
      (∏ k, ZLattice.successiveMin B.euclideanColLattice K k) * V ≤ 2 ^ d * C := by
    have hprod := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
      B.euclideanColLattice volume (K := K) hsymm
    have hpow2 : (2 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 2 ^ d := by
      rw [finrank_euclideanSpace_fin]
    rw [hpow2, covolume_euclideanColLattice hB] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left hBdet_le (by positivity))
  have hlam_le : ∀ i,
      ZLattice.successiveMin B.euclideanColLattice K i ≤ 2 ^ d * C / (V * δ ^ (d - 1)) := by
    intro i
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun k ↦ ZLattice.successiveMin B.euclideanColLattice K k) (Finset.mem_univ i)
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      simp [Finset.card_erase_of_mem]
    have hpow_le : δ ^ (d - 1) ≤
        ∏ k ∈ Finset.univ.erase i, ZLattice.successiveMin B.euclideanColLattice K k := by
      calc
        δ ^ (d - 1) = ∏ _ ∈ Finset.univ.erase i, δ := by rw [Finset.prod_const, hcard]
        _ ≤ ∏ k ∈ Finset.univ.erase i, ZLattice.successiveMin B.euclideanColLattice K k :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun k _ ↦ hlam_ge k
    have hlam_pos : 0 < ZLattice.successiveMin B.euclideanColLattice K i :=
      ZLattice.successiveMin_pos B.euclideanColLattice hK i
    have hmul_le :
        ZLattice.successiveMin B.euclideanColLattice K i * (V * δ ^ (d - 1)) ≤ 2 ^ d * C := by
      calc
        ZLattice.successiveMin B.euclideanColLattice K i * (V * δ ^ (d - 1))
            ≤ ZLattice.successiveMin B.euclideanColLattice K i *
                ((∏ k ∈ Finset.univ.erase i,
                  ZLattice.successiveMin B.euclideanColLattice K k) * V) := by
              rw [mul_comm V (δ ^ (d - 1))]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le hV.le) hlam_pos.le
        _ = (∏ k, ZLattice.successiveMin B.euclideanColLattice K k) * V := by
              rw [← mul_assoc, hsplit]
        _ ≤ 2 ^ d * C := hmink
    exact (le_div_iff₀ (mul_pos hV (pow_pos hδ (d - 1)))).mpr hmul_le
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin B.euclideanColLattice hK hsymm
  obtain ⟨U, hU⟩ := exists_unimodular_mul_col_eq_basis hB b
  refine ⟨U, fun j ↦ ?_⟩
  let i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j
  have hi_pos : 0 < max 1 ((((i : ℕ) : ℝ) + 1) / 2) *
      ZLattice.successiveMin B.euclideanColLattice K i :=
    mul_pos (lt_max_of_lt_left one_pos) (ZLattice.successiveMin_pos B.euclideanColLattice hK i)
  have hnorm_i : ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
      max 1 ((((i : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin B.euclideanColLattice K i := by
    obtain ⟨x, hx, hbx⟩ := Set.mem_smul_set.mp (hb i)
    rw [← hbx, norm_smul, Real.norm_of_nonneg hi_pos.le]
    exact mul_le_of_le_one_right hi_pos.le (ConvexBody.mem_euclideanUnitBall.mp hx)
  have hcoeff : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ max 1 ((d : ℝ) / 2) := by
    apply max_le_max_left 1
    have hnat : (i : ℕ) + 1 ≤ d := j.isLt
    have hreal : (((i : ℕ) : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hnat
    linarith
  have hrhs_nonneg : 0 ≤ 2 ^ d * C / (V * δ ^ (d - 1)) :=
    div_nonneg (mul_nonneg (by positivity) hC.le) (mul_pos hV (pow_pos hδ (d - 1))).le
  rw [hU j]
  exact hnorm_i.trans
    ((mul_le_mul_of_nonneg_left (hlam_le i) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoeff hrhs_nonneg))

/-- **Mahler's bounded-basis criterion (uniform entry bound)**: under the hypotheses of
`Matrix.exists_unimodular_mul_col_norm_le`, the same unimodular multiplier `U : GL (Fin d) ℤ`
bounds every entry of `B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast` uniformly in `B`. -/
theorem exists_unimodular_mul_entry_abs_le {d : ℕ} (hd : 0 < d) (δ C : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) {B : Matrix (Fin d) (Fin d) ℝ}
    (hBdet_pos : 0 < |B.det|) (hBdet_le : |B.det| ≤ C)
    (hshort : ∀ z : Fin d → ℤ, z ≠ 0 → δ ≤ ‖WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ))‖) :
    ∃ U : GL (Fin d) ℤ, ∀ i j : Fin d,
      |(B * (U : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) i j| ≤
        max 1 ((d : ℝ) / 2) * (2 ^ d * C /
          (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) *
            δ ^ (d - 1))) := by
  obtain ⟨U, hU⟩ := exists_unimodular_mul_col_norm_le hd δ C hδ hC hBdet_pos hBdet_le hshort
  refine ⟨U, fun i j ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((B * (U : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).col j)
  have hle : |v i| ≤ ‖v‖ := by
    have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hterm : |v i| ^ 2 = ‖v i‖ ^ 2 := by rw [Real.norm_eq_abs]
      rw [hterm]
      exact Finset.single_le_sum (f := fun k : Fin d ↦ ‖v k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have habs : ‖v‖ ≥ 0 := norm_nonneg v
    nlinarith [abs_nonneg (v i)]
  exact hle.trans (hU j)

end BoundedBasis

/-! ## Mahler's Compactness Theorem, Dual Variant, and Sharpness Witness -/

section MahlerCompactness

/-- **Mahler's compactness theorem**: every sequence `B : ℕ → Matrix (Fin d) (Fin d) ℝ` (`0 < d`)
with determinants bounded away from zero and infinity (`0 < c₁ ≤ |(B n).det| ≤ c₂`) and nonzero
lattice vectors uniformly bounded below (`δ ≤ ‖B n * z‖₂` for `z ≠ 0`) admits unimodular
multipliers `U n : GL (Fin d) ℤ` and a convergent subsequence `B (φ k) * U (φ k) → Bstar` with
`c₁ ≤ |Bstar.det| ≤ c₂`. -/
theorem mahler_compactness {d : ℕ} (hd : 0 < d) (c₁ c₂ δ : ℝ)
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hdet₁ : ∀ n, c₁ ≤ |(B n).det|) (hdet₂ : ∀ n, |(B n).det| ≤ c₂)
    (hshort : ∀ n, ∀ z : Fin d → ℤ, z ≠ 0 →
      δ ≤ ‖WithLp.toLp 2 (B n *ᵥ fun j ↦ (z j : ℝ))‖) :
    ∃ (U : ℕ → GL (Fin d) ℤ) (φ : ℕ → ℕ) (Bstar : Matrix (Fin d) (Fin d) ℝ),
      StrictMono φ ∧ c₁ ≤ |Bstar.det| ∧ |Bstar.det| ≤ c₂ ∧ Bstar.det ≠ 0 ∧
        Filter.Tendsto
          (fun k ↦ B (φ k) * (U (φ k) : Matrix (Fin d) (Fin d) ℤ).map Int.cast)
          Filter.atTop (nhds Bstar) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ ((hdet₁ 0).trans (hdet₂ 0))
  let R : ℝ := max 1 ((d : ℝ) / 2) * (2 ^ d * c₂ /
    (volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) * δ ^ (d - 1)))
  have hbound : ∀ n : ℕ, ∃ U : GL (Fin d) ℤ, ∀ i j : Fin d,
      |(B n * (U : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) i j| ≤ R := fun n ↦
    exists_unimodular_mul_entry_abs_le hd δ c₂ hδ hc₂
      (hc₁.trans_le (hdet₁ n)) (hdet₂ n) (hshort n)
  choose U hU using hbound
  let M : ℕ → Matrix (Fin d) (Fin d) ℝ :=
    fun n ↦ B n * (U n : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  let M' : ℕ → Fin d → Fin d → ℝ := fun n i j ↦ M n i j
  have hmem : ∀ n : ℕ,
      M' n ∈ Set.univ.pi (fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) :=
    fun n i _ j _ ↦ abs_le.mp (hU n i j)
  have hK : IsCompact
      (Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨Bstar', -, φ, hφ, hlim'⟩ := hK.tendsto_subseq hmem
  let Bstar : Matrix (Fin d) (Fin d) ℝ := Matrix.of Bstar'
  have hlim : Filter.Tendsto (fun k ↦ M (φ k)) Filter.atTop (nhds Bstar) :=
    (continuous_id.matrixOf.continuousAt.tendsto).comp hlim'
  have hdet_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ |A.det|) :=
    continuous_abs.comp continuous_id.matrix_det
  have hdet_tend : Filter.Tendsto (fun k ↦ |(M (φ k)).det|) Filter.atTop (nhds |Bstar.det|) :=
    (hdet_cont.continuousAt.tendsto).comp hlim
  have hdet_eq : ∀ k : ℕ, |(M (φ k)).det| = |(B (φ k)).det| :=
    fun k ↦ abs_det_mul_unimodular (B (φ k)) (U (φ k))
  have hc₁_le : c₁ ≤ |Bstar.det| := ge_of_tendsto hdet_tend
    (Filter.Eventually.of_forall fun k ↦ (hdet₁ (φ k)).trans_eq (hdet_eq k).symm)
  have hle_c₂ : |Bstar.det| ≤ c₂ := le_of_tendsto hdet_tend
    (Filter.Eventually.of_forall fun k ↦ (hdet_eq k).trans_le (hdet₂ (φ k)))
  have hdet_ne : Bstar.det ≠ 0 := abs_pos.mp (hc₁.trans_le hc₁_le)
  exact ⟨U, φ, Bstar, hφ, hc₁_le, hle_c₂, hdet_ne, hlim⟩

/-- Matrix inversion `Inv.inv` is continuous at every square matrix `A` with nonzero determinant
over a topological field with continuous inversion on units (in particular over `ℝ`). -/
theorem continuousAt_inv_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    {A : Matrix n n 𝕜} (hA : A.det ≠ 0) :
    ContinuousAt Inv.inv A := by
  refine continuousAt_matrix_inv A ?_
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hA

/-- **Dual Mahler compactness theorem**: if a sequence `B : ℕ → Matrix (Fin d) (Fin d) ℝ`
(`0 < d`) has `0 < c₁ ≤ |(B n).det| ≤ c₂` and the dual lattices `(B n)⁻¹ᵀ ℤ^d` satisfy a
uniform nonzero shortest-vector lower bound `δ > 0`, then there exist unimodular multipliers
`U : ℕ → GL (Fin d) ℤ` and a convergent subsequence `B (φ k) * U (φ k) → Bstar` with
`c₁ ≤ |Bstar.det| ≤ c₂`. -/
theorem mahler_compactness_dual {d : ℕ} (hd : 0 < d) (c₁ c₂ δ : ℝ)
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (B : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hdet₁ : ∀ n, c₁ ≤ |(B n).det|) (hdet₂ : ∀ n, |(B n).det| ≤ c₂)
    (hshort : ∀ n, ∀ z : Fin d → ℤ, z ≠ 0 →
      δ ≤ ‖WithLp.toLp 2 ((B n)⁻¹ᵀ *ᵥ fun j ↦ (z j : ℝ))‖) :
    ∃ (U : ℕ → GL (Fin d) ℤ) (φ : ℕ → ℕ) (Bstar : Matrix (Fin d) (Fin d) ℝ),
      StrictMono φ ∧ c₁ ≤ |Bstar.det| ∧ |Bstar.det| ≤ c₂ ∧ Bstar.det ≠ 0 ∧
        Filter.Tendsto
          (fun k ↦ B (φ k) * (U (φ k) : Matrix (Fin d) (Fin d) ℤ).map Int.cast)
          Filter.atTop (nhds Bstar) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ ((hdet₁ 0).trans (hdet₂ 0))
  let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ (B n)⁻¹ᵀ
  have hAdet_abs : ∀ n : ℕ, |(A n).det| = |(B n).det|⁻¹ := fun n ↦ by
    simp only [A, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv, abs_inv]
  have hAdet₁ : ∀ n : ℕ, c₂⁻¹ ≤ |(A n).det| := fun n ↦ by
    rw [hAdet_abs]
    exact inv_anti₀ (hc₁.trans_le (hdet₁ n)) (hdet₂ n)
  have hAdet₂ : ∀ n : ℕ, |(A n).det| ≤ c₁⁻¹ := fun n ↦ by
    rw [hAdet_abs]
    exact inv_anti₀ hc₁ (hdet₁ n)
  obtain ⟨V, φ, Astar, hφ, hAdet₁_lim, hAdet₂_lim, hAdet_ne, hAtend⟩ :=
    mahler_compactness hd c₂⁻¹ c₁⁻¹ δ (inv_pos.mpr hc₂) hδ A hAdet₁ hAdet₂ hshort
  let U : ℕ → GL (Fin d) ℤ := fun n ↦ glIntTransposeInv (V n)
  let Bstar : Matrix (Fin d) (Fin d) ℝ := Astar⁻¹ᵀ
  have hinv_t : ∀ n : ℕ,
      (A n * (V n : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))⁻¹ᵀ =
        B n * (U n : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) := fun n ↦ by
    have hBn_det : IsUnit (B n)ᵀ.det := by
      rw [det_transpose, isUnit_iff_ne_zero]
      exact abs_pos.mp (hc₁.trans_le (hdet₁ n))
    rw [mul_inv_rev, transpose_mul]
    have hAn_inv : ((A n)⁻¹)ᵀ = B n := by
      dsimp only [A]
      rw [transpose_nonsing_inv (B n), nonsing_inv_nonsing_inv _ hBn_det, transpose_transpose]
    rw [hAn_inv, coe_glIntTransposeInv]
  have hcont_inv_t : ContinuousAt (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X⁻¹ᵀ) Astar :=
    (continuous_id.matrix_transpose.continuousAt).comp (continuousAt_inv_of_det_ne_zero hAdet_ne)
  have hBtend : Filter.Tendsto
      (fun k ↦ B (φ k) * (U (φ k) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))
      Filter.atTop (nhds Bstar) := by
    have hsub := (hcont_inv_t.tendsto).comp hAtend
    simpa only [Function.comp_def, hinv_t] using hsub
  have hBstar_abs : |Bstar.det| = |Astar.det|⁻¹ := by
    simp only [Bstar, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv, abs_inv]
  have hBdet₁ : c₁ ≤ |Bstar.det| := by
    rw [hBstar_abs, ← inv_inv c₁]
    exact inv_anti₀ (inv_pos.mpr hc₂ |>.trans_le hAdet₁_lim) hAdet₂_lim
  have hBdet₂ : |Bstar.det| ≤ c₂ := by
    rw [hBstar_abs, ← inv_inv c₂]
    exact inv_anti₀ (inv_pos.mpr hc₂) hAdet₁_lim
  have hBdet_ne : Bstar.det ≠ 0 := abs_pos.mp (hc₁.trans_le hBdet₁)
  exact ⟨U, φ, Bstar, hφ, hBdet₁, hBdet₂, hBdet_ne, hBtend⟩

/-- The hyperbolic degenerating matrices `diag((n + 1)⁻¹, n + 1)` have determinant `1`. -/
theorem det_diagonal_inv_succ (n : ℕ) :
    (Matrix.diagonal ![((n : ℝ) + 1)⁻¹, (n : ℝ) + 1]).det = 1 := by
  rw [det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact inv_mul_cancel₀ (by positivity)

/-- The shortest nonzero vector in the lattice generated by `diag((n + 1)⁻¹, n + 1)` has norm
`(n + 1)⁻¹`, so no uniform `δ > 0` shortest-vector lower bound holds as `n → ∞`. -/
theorem exists_nonzero_int_norm_mulVec_diagonal_inv_succ (n : ℕ) :
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧
      ‖WithLp.toLp 2 (Matrix.diagonal ![((n : ℝ) + 1)⁻¹, (n : ℝ) + 1] *ᵥ
        fun j ↦ (z j : ℝ))‖ = ((n : ℝ) + 1)⁻¹ := by
  refine ⟨![1, 0], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · have hvec : Matrix.diagonal ![((n : ℝ) + 1)⁻¹, (n : ℝ) + 1] *ᵥ
        (fun j : Fin 2 ↦ ((![(1 : ℤ), 0] j : ℤ) : ℝ)) = ![((n : ℝ) + 1)⁻¹, 0] := by
      ext i
      fin_cases i <;> simp [mulVec, dotProduct]
    rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [inv_pow, Real.sqrt_inv, Real.sqrt_sq (by positivity)]

/-- **Sharpness witness for Mahler compactness**: without the uniform shortest-vector lower
bound `δ > 0`, compactness fails even for `det = 1` unimodular lattices: no unimodular
multipliers `U n : GL (Fin 2) ℤ` can make a subsequence of `diag((n + 1)⁻¹, n + 1) * U n`
converge. -/
theorem not_tendsto_diagonal_inv_succ_mul_unimodular :
    ¬ ∃ (U : ℕ → GL (Fin 2) ℤ) (φ : ℕ → ℕ) (Bstar : Matrix (Fin 2) (Fin 2) ℝ),
      StrictMono φ ∧
        Filter.Tendsto
          (fun k ↦ Matrix.diagonal ![((φ k : ℝ) + 1)⁻¹, (φ k : ℝ) + 1] *
            (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)
          Filter.atTop (nhds Bstar) := by
  rintro ⟨U, φ, Bstar, hφ, hlim⟩
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ Matrix.diagonal ![((n : ℝ) + 1)⁻¹, (n : ℝ) + 1]
  have hrow0 : Filter.Tendsto
      (fun k ↦ |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 0|)
      Filter.atTop (nhds |Bstar 1 0|) :=
    ((continuous_abs.comp ((continuous_id : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      A)).matrix_elem 1 0)).continuousAt.tendsto).comp hlim
  have hrow1 : Filter.Tendsto
      (fun k ↦ |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 1|)
      Filter.atTop (nhds |Bstar 1 1|) :=
    ((continuous_abs.comp ((continuous_id : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      A)).matrix_elem 1 1)).continuousAt.tendsto).comp hlim
  have hge : ∀ k : ℕ, (k : ℝ) + 1 ≤
      |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 0| +
        |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 1| := by
    intro k
    have hdet : (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 := by
      have h1 := abs_det_unimodular (U (φ k))
      intro h0
      rw [h0, abs_zero] at h1
      norm_num at h1
    have hnz : (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0 ∨
        (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
      by_contra! hzero
      apply hdet
      rw [det_fin_two, hzero.1, hzero.2]
      ring
    have hentry : ∀ j : Fin 2,
        (B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 j =
          ((φ k : ℝ) + 1) * ((U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 j : ℝ) := fun j ↦ by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hsum_ge : ((φ k : ℝ) + 1) ≤
        |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 0| +
          |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 1| := by
      rw [hentry 0, hentry 1, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < (φ k : ℝ) + 1)]
      rcases hnz with h0 | h1
      · have h1le : (1 : ℝ) ≤ |((U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)| := by
          exact_mod_cast Int.one_le_abs h0
        nlinarith [abs_nonneg ((U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)]
      · have h1le : (1 : ℝ) ≤ |((U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)| := by
          exact_mod_cast Int.one_le_abs h1
        nlinarith [abs_nonneg ((U (φ k) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)]
    have hk_le : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      have hk : k ≤ φ k := hφ.id_le k
      exact_mod_cast Nat.succ_le_succ hk
    exact hk_le.trans hsum_ge
  have hsum_tend : Filter.Tendsto
      (fun k ↦ |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 0| +
        |(B (φ k) * (U (φ k) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) 1 1|)
      Filter.atTop (nhds (|Bstar 1 0| + |Bstar 1 1|)) :=
    hrow0.add hrow1
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsum_tend 1 one_pos
  set m : ℕ := max K (Nat.ceil (|Bstar 1 0| + |Bstar 1 1| + 1))
  have hm1 := hK m (le_max_left _ _)
  have hm2 : |Bstar 1 0| + |Bstar 1 1| + 1 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right K _)
  have hm3 := hge m
  rw [Real.dist_eq, abs_lt] at hm1
  linarith

end MahlerCompactness

end Matrix
