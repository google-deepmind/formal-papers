/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Discrete Hartley Matrices and Symmetric Circulant Diagonalization

Node-centered trigonometric cosine and sine transform matrices (`nodeCosMatrix`, `nodeSinMatrix`),
the positive-phase unitary discrete Fourier transform (`nodeDFTMatrix`), the symmetric orthogonal
node-centered Hartley matrices (`nodeHartleyPlus`, `nodeHartleyMinus`), the cell-centered Hartley
matrix (`cellHartleyMatrix`) with its diagonal shift factors (`cellHartleyCosDiag`,
`cellHartleySinDiag`), orthogonality and shift-decomposition identities, the Bini–Favati
node-centered diagonalization of real symmetric circulant matrices, and the cell-centered
extension of Briant et al.

## Main declarations

- **Node-centered matrices and symmetry**: `Matrix.nodeCosMatrix`, `Matrix.nodeSinMatrix`,
  `Matrix.nodeDFTMatrix`, `Matrix.nodeHartleyPlus`, `Matrix.nodeHartleyMinus`, together with their
  `_def`, `@[simp, grind =] _apply`, `transpose_*`, and `isSymm_*` APIs.
- **Trigonometric sums and node-centered orthogonality**: `Matrix.sum_fin_cos_two_mul_pi_div`,
  `Matrix.sum_fin_sin_two_mul_pi_div`, `Matrix.sum_fin_cos_two_mul_add_one_sub_pi_div`,
  `Matrix.sum_fin_sin_two_mul_add_one_pi_div`, `Matrix.nodeCosMatrix_sq_add_nodeSinMatrix_sq`,
  `Matrix.nodeCosMatrix_mul_nodeSinMatrix`, `Matrix.nodeSinMatrix_mul_nodeCosMatrix`,
  `Matrix.nodeCosMatrix_mulVec_one`, `Matrix.nodeSinMatrix_mulVec_one`,
  `Matrix.nodeHartleyPlus_mulVec_one`, `Matrix.nodeHartleyMinus_mulVec_one`,
  `Matrix.nodeHartleyPlus_mul_self`, `Matrix.nodeHartleyMinus_mul_self`,
  `Matrix.nodeHartleyPlus_mul_nodeHartleyMinus`, `Matrix.nodeHartleyMinus_mul_nodeHartleyPlus`,
  `Matrix.nodeDFTMatrix_sq`, `Matrix.nodeDFTMatrix_conjTranspose_mul_self`,
  `Matrix.nodeDFTMatrix_mul_conjTranspose_self`, `Matrix.nodeDFTMatrix_mem_unitaryGroup`, and
  `Matrix.nodeCosMatrix_sq_sub_nodeSinMatrix_sq_apply`.
- **Cell-centered Hartley matrix and shift decomposition**: `Matrix.cellHartleyMatrix`,
  `Matrix.cellHartleyCosDiag`, `Matrix.cellHartleySinDiag`,
  `Matrix.cellHartleyMatrix_mul_transpose`, `Matrix.cellHartleyMatrix_transpose_mul`,
  `Matrix.cellHartleyMatrix_eq_sqrt_mul`, `Matrix.transpose_cellHartleyMatrix_eq_sqrt_mul`, and
  `Matrix.cellHartleyCosDiag_mul_sq_mul_sinDiag_add`.
- **Symmetric circulant diagonalization** (Bini–Favati; Briant et al. for the cell-centered basis):
  `Matrix.isSymm_circulant_iff_forall_neg`, `Matrix.isSymm_circulant_iff_sub`,
  `Matrix.nodeCosMatrix_mul_circulant_mul_nodeSinMatrix`,
  `Matrix.nodeSinMatrix_mul_circulant_mul_nodeCosMatrix`,
  `Matrix.nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus`,
  `Matrix.nodeHartleyMinus_mul_circulant_mul_nodeHartleyMinus`,
  `Matrix.nodeHartleyPlus_mul_circulant_mul_nodeHartleyMinus`,
  `Matrix.nodeHartleyMinus_mul_circulant_mul_nodeHartleyPlus`,
  `Matrix.cellHartleyMatrix_transpose_mul_circulant_mul`, and
  `Matrix.circulant_eq_cellHartleyMatrix_mul_diagonal_mul_transpose`.
- **Witnesses**: `Matrix.hartley_fin_four_symm_circulant_witness` and
  `Matrix.hartley_fin_three_nonSymm_circulant_witness`.

## References

* Jérémy Briant, Paul Mycek, Mayeul Destouches, Olivier Goux, Serge Gratton, Selime Gürol,
  Ehouarn Simon, and Anthony T. Weaver, *A filtered multilevel Monte Carlo method for estimating
  the expectation of cell-centered discretized random fields*, International Journal for
  Uncertainty Quantification 15(6) (2025), 1–36,
  DOI: 10.1615/Int.J.UncertaintyQuantification.2025057754.
  The cell-centered matrix and its diagonalization are in the author version arXiv:2311.06069v4
  (CC BY 4.0), Appendix A, Eq. (71), and Appendix D, Theorem 2. The node-centered result is
  Theorem 1 there, attributed to Bini–Favati.
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: Node-centered trigonometric, DFT, and Hartley matrices -/

section NodeDefinitions

/-- The `n × n` normalized node-centered discrete cosine matrix with `(j, k)`-entry
`(Real.sqrt n)⁻¹ * Real.cos (2 * j * k * Real.pi / n)`. -/
noncomputable def nodeCosMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k : Fin n ↦
    (Real.sqrt n)⁻¹ * Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))

theorem nodeCosMatrix_def (n : ℕ) :
    nodeCosMatrix n = Matrix.of fun j k : Fin n ↦
      (Real.sqrt n)⁻¹ * Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem nodeCosMatrix_apply (n : ℕ) (j k : Fin n) :
    nodeCosMatrix n j k =
      (Real.sqrt n)⁻¹ * Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp]
theorem transpose_nodeCosMatrix (n : ℕ) : (nodeCosMatrix n)ᵀ = nodeCosMatrix n := by
  ext j k
  rw [transpose_apply, nodeCosMatrix_apply, nodeCosMatrix_apply]
  congr 2
  ring

theorem isSymm_nodeCosMatrix (n : ℕ) : (nodeCosMatrix n).IsSymm :=
  transpose_nodeCosMatrix n

/-- The `n × n` normalized node-centered discrete sine matrix with `(j, k)`-entry
`(Real.sqrt n)⁻¹ * Real.sin (2 * j * k * Real.pi / n)`. -/
noncomputable def nodeSinMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k : Fin n ↦
    (Real.sqrt n)⁻¹ * Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))

theorem nodeSinMatrix_def (n : ℕ) :
    nodeSinMatrix n = Matrix.of fun j k : Fin n ↦
      (Real.sqrt n)⁻¹ * Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem nodeSinMatrix_apply (n : ℕ) (j k : Fin n) :
    nodeSinMatrix n j k =
      (Real.sqrt n)⁻¹ * Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp]
theorem transpose_nodeSinMatrix (n : ℕ) : (nodeSinMatrix n)ᵀ = nodeSinMatrix n := by
  ext j k
  rw [transpose_apply, nodeSinMatrix_apply, nodeSinMatrix_apply]
  congr 2
  ring

theorem isSymm_nodeSinMatrix (n : ℕ) : (nodeSinMatrix n).IsSymm :=
  transpose_nodeSinMatrix n

/-- The `n × n` node-centered positive-phase unitary DFT matrix
`nodeCosMatrix.map ofReal + I • nodeSinMatrix.map ofReal`. -/
noncomputable def nodeDFTMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (nodeCosMatrix n).map Complex.ofReal + Complex.I • (nodeSinMatrix n).map Complex.ofReal

theorem nodeDFTMatrix_def (n : ℕ) :
    nodeDFTMatrix n =
      (nodeCosMatrix n).map Complex.ofReal + Complex.I • (nodeSinMatrix n).map Complex.ofReal :=
  rfl

theorem nodeDFTMatrix_apply_cos_sin (n : ℕ) (j k : Fin n) :
    nodeDFTMatrix n j k =
      ((Real.sqrt n : ℂ)⁻¹) *
        (Complex.ofReal (Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) +
          Complex.I * Complex.ofReal (Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)))) := by
  rw [nodeDFTMatrix_def, Matrix.add_apply, Matrix.smul_apply, map_apply, map_apply,
    nodeCosMatrix_apply, nodeSinMatrix_apply, smul_eq_mul]
  push_cast
  ring

@[simp, grind =]
theorem nodeDFTMatrix_apply (n : ℕ) (j k : Fin n) :
    nodeDFTMatrix n j k =
      ((Real.sqrt n : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
  rw [nodeDFTMatrix_apply_cos_sin,
    show Complex.ofReal (Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) +
        Complex.I * Complex.ofReal (Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) =
      Complex.cos ((2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) +
        Complex.sin ((2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_cos, Complex.ofReal_sin]; ring,
    Complex.cos_add_sin_I]
  congr 2
  push_cast
  ring

@[simp]
theorem transpose_nodeDFTMatrix (n : ℕ) : (nodeDFTMatrix n)ᵀ = nodeDFTMatrix n := by
  ext j k
  rw [transpose_apply, nodeDFTMatrix_apply, nodeDFTMatrix_apply]
  congr 2
  ring

theorem isSymm_nodeDFTMatrix (n : ℕ) : (nodeDFTMatrix n).IsSymm :=
  transpose_nodeDFTMatrix n

theorem conjTranspose_nodeDFTMatrix (n : ℕ) :
    (nodeDFTMatrix n)ᴴ =
      (nodeCosMatrix n).map Complex.ofReal - Complex.I • (nodeSinMatrix n).map Complex.ofReal := by
  ext j k
  rw [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul,
    nodeDFTMatrix_apply_cos_sin, nodeCosMatrix_apply, nodeSinMatrix_apply, RCLike.star_def,
    map_mul, map_inv₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I,
    show 2 * (k : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) =
      2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) by ring]
  push_cast
  ring

/-- The `n × n` node-centered positive discrete Hartley matrix
`nodeCosMatrix n + nodeSinMatrix n`. -/
noncomputable def nodeHartleyPlus (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  nodeCosMatrix n + nodeSinMatrix n

theorem nodeHartleyPlus_def (n : ℕ) :
    nodeHartleyPlus n = nodeCosMatrix n + nodeSinMatrix n :=
  rfl

@[simp, grind =]
theorem nodeHartleyPlus_apply (n : ℕ) (j k : Fin n) :
    nodeHartleyPlus n j k =
      (Real.sqrt n)⁻¹ *
        (Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) +
          Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) := by
  rw [nodeHartleyPlus_def, Matrix.add_apply, nodeCosMatrix_apply, nodeSinMatrix_apply, mul_add]

@[simp]
theorem transpose_nodeHartleyPlus (n : ℕ) : (nodeHartleyPlus n)ᵀ = nodeHartleyPlus n := by
  rw [nodeHartleyPlus_def, transpose_add, transpose_nodeCosMatrix, transpose_nodeSinMatrix]

theorem isSymm_nodeHartleyPlus (n : ℕ) : (nodeHartleyPlus n).IsSymm :=
  transpose_nodeHartleyPlus n

/-- The `n × n` node-centered negative discrete Hartley matrix
`nodeCosMatrix n - nodeSinMatrix n`. -/
noncomputable def nodeHartleyMinus (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  nodeCosMatrix n - nodeSinMatrix n

theorem nodeHartleyMinus_def (n : ℕ) :
    nodeHartleyMinus n = nodeCosMatrix n - nodeSinMatrix n :=
  rfl

@[simp, grind =]
theorem nodeHartleyMinus_apply (n : ℕ) (j k : Fin n) :
    nodeHartleyMinus n j k =
      (Real.sqrt n)⁻¹ *
        (Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) -
          Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) := by
  rw [nodeHartleyMinus_def, Matrix.sub_apply, nodeCosMatrix_apply, nodeSinMatrix_apply, mul_sub]

@[simp]
theorem transpose_nodeHartleyMinus (n : ℕ) : (nodeHartleyMinus n)ᵀ = nodeHartleyMinus n := by
  rw [nodeHartleyMinus_def, transpose_sub, transpose_nodeCosMatrix, transpose_nodeSinMatrix]

theorem isSymm_nodeHartleyMinus (n : ℕ) : (nodeHartleyMinus n).IsSymm :=
  transpose_nodeHartleyMinus n

private lemma two_mul_nat_mul_fin_neg_angle {n : ℕ} [NeZero n] (j k : Fin n) :
    2 * (j : ℝ) * ((-k : Fin n) : ℝ) * Real.pi / (n : ℝ) =
      if (k : ℕ) = 0 then 0 else (j : ℕ) * (2 * Real.pi) -
        2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) := by
  have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  split_ifs with hk
  · obtain rfl : k = 0 := Fin.ext hk
    simp
  · have hkn : (((-k : Fin n) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega), Nat.cast_sub k.isLt.le]
    rw [hkn]
    field_simp [hNne]

theorem nodeCosMatrix_neg_right (n : ℕ) (j k : Fin n) :
    nodeCosMatrix n j (-k) = nodeCosMatrix n j k := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt k.isLt⟩
  rw [nodeCosMatrix_apply, nodeCosMatrix_apply, two_mul_nat_mul_fin_neg_angle]
  split_ifs with hk
  · obtain rfl : k = 0 := Fin.ext hk
    simp
  · have hcos : Real.cos ((j : ℕ) * (2 * Real.pi)) = 1 := by simp
    have hsin : Real.sin ((j : ℕ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 j
    rw [Real.cos_sub, hcos, hsin, one_mul, zero_mul, add_zero]

theorem nodeSinMatrix_neg_right (n : ℕ) (j k : Fin n) :
    nodeSinMatrix n j (-k) = -nodeSinMatrix n j k := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt k.isLt⟩
  rw [nodeSinMatrix_apply, nodeSinMatrix_apply, two_mul_nat_mul_fin_neg_angle]
  split_ifs with hk
  · obtain rfl : k = 0 := Fin.ext hk
    simp
  · have hcos : Real.cos ((j : ℕ) * (2 * Real.pi)) = 1 := by simp
    have hsin : Real.sin ((j : ℕ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 j
    rw [Real.sin_sub, hsin, hcos, zero_mul, one_mul, zero_sub, mul_neg]

theorem nodeCosMatrix_neg_left (n : ℕ) (j k : Fin n) :
    nodeCosMatrix n (-j) k = nodeCosMatrix n j k :=
  calc nodeCosMatrix n (-j) k = (nodeCosMatrix n)ᵀ k (-j) := rfl
    _ = nodeCosMatrix n k (-j) := by rw [transpose_nodeCosMatrix]
    _ = nodeCosMatrix n k j := nodeCosMatrix_neg_right n k j
    _ = (nodeCosMatrix n)ᵀ j k := rfl
    _ = nodeCosMatrix n j k := by rw [transpose_nodeCosMatrix]

theorem nodeSinMatrix_neg_left (n : ℕ) (j k : Fin n) :
    nodeSinMatrix n (-j) k = -nodeSinMatrix n j k :=
  calc nodeSinMatrix n (-j) k = (nodeSinMatrix n)ᵀ k (-j) := rfl
    _ = nodeSinMatrix n k (-j) := by rw [transpose_nodeSinMatrix]
    _ = -nodeSinMatrix n k j := nodeSinMatrix_neg_right n k j
    _ = -(nodeSinMatrix n)ᵀ j k := rfl
    _ = -nodeSinMatrix n j k := by rw [transpose_nodeSinMatrix]

end NodeDefinitions

/-! ### Section 2: Trigonometric finite sums and node-centered orthogonality -/

section NodeOrthogonality

private lemma sum_exp_fin_eq_ite {n : ℕ} [NeZero n] (m : ℤ) :
    ∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hNne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  split_ifs with hm
  · obtain ⟨q, rfl⟩ := hm
    have h1 (k : Fin n) :
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (q : ℂ)) * (k : ℂ) / (n : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((n : ℂ) * (q : ℂ)) * (k : ℂ) / (n : ℂ) =
        ((q * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
    have hz_pow (k : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)) = z ^ k := by
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmn : (m : ℂ) / (n : ℂ) = (q : ℂ) :=
        mul_left_cancel₀ h2piI <| by linear_combination hq
      exact hm ⟨q, by exact_mod_cast (show (m : ℂ) = (n : ℂ) * (q : ℂ) by rw [← hmn]; field_simp)⟩
    have hzn : z ^ n = 1 := by
      rw [← hz_pow n, show 2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (n : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [show ∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)) =
        ∑ k ∈ Finset.range n, z ^ k by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ hz_pow k.val,
      geom_sum_eq hz_ne_one, hzn, sub_self, zero_div]

/-- Exact cosine root-of-unity sum over `Fin n` for `n ≠ 0`. -/
theorem sum_fin_cos_two_mul_pi_div (n : ℕ) [NeZero n] (m : ℤ) :
    ∑ k : Fin n, Real.cos (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
      if (n : ℤ) ∣ m then (n : ℝ) else 0 := by
  have hre := congrArg Complex.re (sum_exp_fin_eq_ite (n := n) m)
  rw [Complex.re_sum] at hre
  have hterm (k : Fin n) :
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ))).re =
        Real.cos (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
    rw [show 2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ) =
        ((2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hre
  refine hre.trans ?_
  split_ifs <;> simp

/-- Exact sine root-of-unity sum over `Fin n`: vanishes for every integer frequency `m`. -/
theorem sum_fin_sin_two_mul_pi_div (n : ℕ) (m : ℤ) :
    ∑ k : Fin n, Real.sin (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    have him := congrArg Complex.im (sum_exp_fin_eq_ite (n := n) m)
    rw [Complex.im_sum] at him
    have hterm (k : Fin n) :
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ))).im =
          Real.sin (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ) =
          ((2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    simp_rw [hterm] at him
    refine him.trans ?_
    split_ifs <;> simp

private lemma dvd_sub_iff_eq {n : ℕ} (j k : Fin n) :
    (n : ℤ) ∣ ((j : ℤ) - (k : ℤ)) ↔ j = k :=
  ⟨fun ⟨q, hq⟩ ↦ Fin.ext <| by
    have hq0 : q = 0 := by nlinarith [Int.ofNat_lt.mpr j.isLt, Int.ofNat_lt.mpr k.isLt]
    rw [hq0, mul_zero] at hq
    omega, fun h ↦ by subst h; simp⟩

private lemma sum_exp_odd_fin_eq {n : ℕ} [NeZero n] (m : ℤ) :
    ∑ k : Fin n,
        Complex.exp (((2 * (k : ℝ) + 1) * (m : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) =
      Complex.exp (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) * Complex.I) *
        if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  rw [← sum_exp_fin_eq_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact odd-midpoint cosine sum over `Fin n` for frequency difference `i - j`. -/
theorem sum_fin_cos_two_mul_add_one_sub_pi_div (n : ℕ) [NeZero n] (i j : Fin n) :
    ∑ k : Fin n,
        Real.cos ((2 * (k : ℝ) + 1) * ((i : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ)) =
      if i = j then (n : ℝ) else 0 := by
  set m : ℤ := (i : ℤ) - (j : ℤ)
  have hre := congrArg Complex.re (sum_exp_odd_fin_eq (n := n) m)
  rw [Complex.re_sum] at hre
  simp_rw [Complex.exp_ofReal_mul_I_re] at hre
  refine (Finset.sum_congr rfl fun k _ ↦ by push_cast [m]; rfl).trans (hre.trans ?_)
  simp only [m, dvd_sub_iff_eq]
  split_ifs with hij
  · subst hij
    simp
  · simp

/-- Exact odd-midpoint sine sum over `Fin n`: vanishes for every integer frequency `m`. -/
theorem sum_fin_sin_two_mul_add_one_pi_div (n : ℕ) (m : ℤ) :
    ∑ k : Fin n, Real.sin ((2 * (k : ℝ) + 1) * (m : ℝ) * Real.pi / (n : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have him := congrArg Complex.im (sum_exp_odd_fin_eq (n := n) m)
    rw [Complex.im_sum] at him
    simp_rw [Complex.exp_ofReal_mul_I_im] at him
    refine him.trans ?_
    split_ifs with hm
    · obtain ⟨q, rfl⟩ := hm
      rw [show (((n : ℤ) * q : ℤ) : ℝ) * Real.pi / (n : ℝ) = (q : ℤ) * Real.pi by
            push_cast; field_simp [hNne],
        Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.sin_int_mul_pi, Complex.natCast_im, mul_zero, zero_mul, add_zero]
    · simp

private lemma dvd_iff_zero_or_add_eq {n : ℕ} (j k : Fin n) :
    (n : ℤ) ∣ ((j : ℤ) + (k : ℤ)) ↔ ((j : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (j : ℕ) + (k : ℕ) = n := by
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · rintro ⟨q, hq⟩
    have hq_nonneg : 0 ≤ q := by nlinarith
    have hq_le : q ≤ 1 := by nlinarith
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · left; omega
    · right; omega
  · rintro (⟨h1, h2⟩ | h3)
    · refine ⟨0, by omega⟩
    · refine ⟨1, by omega⟩

private lemma nodeCosMatrix_sq_apply {n : ℕ} [NeZero n] (j k : Fin n) :
    (nodeCosMatrix n ^ 2) j k =
      (2 * (n : ℝ))⁻¹ *
        ((if j = k then (n : ℝ) else 0) +
          (if ((j : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (j : ℕ) + (k : ℕ) = n then (n : ℝ) else 0)) := by
  have hsqrt_sq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [pow_two, Matrix.mul_apply]
  have hterm (r : Fin n) :
      nodeCosMatrix n j r * nodeCosMatrix n r k =
        (2 * (n : ℝ))⁻¹ *
          (Real.cos (2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ)) +
            Real.cos (2 * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ))) := by
    rw [nodeCosMatrix_apply, nodeCosMatrix_apply]
    set θ₁ : ℝ := 2 * (j : ℝ) * (r : ℝ) * Real.pi / (n : ℝ)
    set θ₂ : ℝ := 2 * (r : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)
    have hcos : 2 * (Real.cos θ₁ * Real.cos θ₂) =
        Real.cos (θ₁ - θ₂) + Real.cos (θ₁ + θ₂) := by rw [Real.cos_sub, Real.cos_add]; ring
    have ha1 : θ₁ - θ₂ = 2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ) := by
      simp only [θ₁, θ₂]; push_cast; ring
    have ha2 : θ₁ + θ₂ = 2 * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ) := by
      simp only [θ₁, θ₂]; push_cast; ring
    rw [← ha1, ← ha2, ← hcos]
    linear_combination (Real.cos θ₁ * Real.cos θ₂) * hsqrt_sq
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_fin_cos_two_mul_pi_div,
    dvd_sub_iff_eq, dvd_iff_zero_or_add_eq]

private lemma nodeSinMatrix_sq_apply {n : ℕ} [NeZero n] (j k : Fin n) :
    (nodeSinMatrix n ^ 2) j k =
      (2 * (n : ℝ))⁻¹ *
        ((if j = k then (n : ℝ) else 0) -
          (if ((j : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (j : ℕ) + (k : ℕ) = n then (n : ℝ) else 0)) := by
  have hsqrt_sq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [pow_two, Matrix.mul_apply]
  have hterm (r : Fin n) :
      nodeSinMatrix n j r * nodeSinMatrix n r k =
        (2 * (n : ℝ))⁻¹ *
          (Real.cos (2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ)) -
            Real.cos (2 * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ))) := by
    rw [nodeSinMatrix_apply, nodeSinMatrix_apply]
    set θ₁ : ℝ := 2 * (j : ℝ) * (r : ℝ) * Real.pi / (n : ℝ)
    set θ₂ : ℝ := 2 * (r : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)
    have hsin : 2 * (Real.sin θ₁ * Real.sin θ₂) =
        Real.cos (θ₁ - θ₂) - Real.cos (θ₁ + θ₂) := by rw [Real.cos_sub, Real.cos_add]; ring
    have ha1 : θ₁ - θ₂ = 2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ) := by
      simp only [θ₁, θ₂]; push_cast; ring
    have ha2 : θ₁ + θ₂ = 2 * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ) := by
      simp only [θ₁, θ₂]; push_cast; ring
    rw [← ha1, ← ha2, ← hsin]
    linear_combination (Real.sin θ₁ * Real.sin θ₂) * hsqrt_sq
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_fin_cos_two_mul_pi_div,
    dvd_sub_iff_eq, dvd_iff_zero_or_add_eq]

/-- Fundamental Pythagorean matrix identity for node-centered cosine and sine transforms:
`nodeCosMatrix n ^ 2 + nodeSinMatrix n ^ 2 = 1`. -/
theorem nodeCosMatrix_sq_add_nodeSinMatrix_sq (n : ℕ) :
    nodeCosMatrix n ^ 2 + nodeSinMatrix n ^ 2 = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    ext j k
    rw [Matrix.add_apply, nodeCosMatrix_sq_apply, nodeSinMatrix_sq_apply, Matrix.one_apply]
    split_ifs <;> field_simp [hNne] <;> ring

theorem nodeCosMatrix_mul_self_add_nodeSinMatrix_mul_self (n : ℕ) :
    nodeCosMatrix n * nodeCosMatrix n + nodeSinMatrix n * nodeSinMatrix n = 1 := by
  simpa only [← pow_two] using nodeCosMatrix_sq_add_nodeSinMatrix_sq n

/-- Entrywise formula for `nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2`: `1` when
`(j = 0 ∧ k = 0) ∨ j + k = n` and `0` otherwise. -/
theorem nodeCosMatrix_sq_sub_nodeSinMatrix_sq_apply (n : ℕ) (j k : Fin n) :
    (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) j k =
      if ((j : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (j : ℕ) + (k : ℕ) = n then 1 else 0 := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt j.isLt⟩
  have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Matrix.sub_apply, nodeCosMatrix_sq_apply, nodeSinMatrix_sq_apply]
  split_ifs <;> field_simp [hNne] <;> ring

theorem nodeCosMatrix_sq_sub_nodeSinMatrix_sq_apply_neg (n : ℕ) (j k : Fin n) :
    (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) j k = if k = -j then 1 else 0 := by
  rw [nodeCosMatrix_sq_sub_nodeSinMatrix_sq_apply]
  have h : (((j : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (j : ℕ) + (k : ℕ) = n) ↔ k = -j := by
    have : NeZero n := ⟨Nat.ne_zero_of_lt j.isLt⟩
    have hj := j.isLt
    have hk := k.isLt
    by_cases hj0 : (j : ℕ) = 0
    · obtain rfl : j = 0 := Fin.ext hj0
      simp only [neg_zero]
      constructor
      · rintro (⟨_, h2⟩ | h3)
        · exact Fin.ext h2
        · omega
      · intro hkj
        left
        exact ⟨rfl, congrArg Fin.val hkj⟩
    · have hneg : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by
        rw [Fin.val_neg' j, Nat.mod_eq_of_lt (by omega)]
      simp only [hj0, false_and, false_or, Fin.ext_iff, hneg]
      omega
  simp only [h]

/-- Vanishing of the cosine-sine cross product: `nodeCosMatrix n * nodeSinMatrix n = 0`. -/
theorem nodeCosMatrix_mul_nodeSinMatrix (n : ℕ) :
    nodeCosMatrix n * nodeSinMatrix n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext j k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hterm (r : Fin n) :
        nodeCosMatrix n j r * nodeSinMatrix n r k =
          ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ / 2) *
            (Real.sin (2 * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ)) -
              Real.sin (2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ))) := by
      rw [nodeCosMatrix_apply, nodeSinMatrix_apply]
      set θ₁ : ℝ := 2 * (j : ℝ) * (r : ℝ) * Real.pi / (n : ℝ)
      set θ₂ : ℝ := 2 * (r : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)
      have hcs : 2 * (Real.cos θ₁ * Real.sin θ₂) =
          Real.sin (θ₁ + θ₂) - Real.sin (θ₁ - θ₂) := by
        rw [Real.sin_add, Real.sin_sub]
        ring
      have ha1 : θ₁ + θ₂ = 2 * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ) := by
        simp only [θ₁, θ₂]; push_cast; ring
      have ha2 : θ₁ - θ₂ = 2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ) := by
        simp only [θ₁, θ₂]; push_cast; ring
      rw [← ha1, ← ha2, ← hcs]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_fin_sin_two_mul_pi_div,
      sub_self, mul_zero]

/-- Vanishing of the sine-cosine cross product: `nodeSinMatrix n * nodeCosMatrix n = 0`. -/
theorem nodeSinMatrix_mul_nodeCosMatrix (n : ℕ) :
    nodeSinMatrix n * nodeCosMatrix n = 0 := by
  have h := congrArg Matrix.transpose (nodeCosMatrix_mul_nodeSinMatrix n)
  rw [transpose_mul, transpose_nodeSinMatrix, transpose_nodeCosMatrix, transpose_zero] at h
  exact h

/-- Action of `nodeCosMatrix n` on the all-ones vector: `nodeCosMatrix n *ᵥ 1 = √n • e_0`. -/
theorem nodeCosMatrix_mulVec_one (n : ℕ) [NeZero n] :
    nodeCosMatrix n *ᵥ (1 : Fin n → ℝ) = Real.sqrt n • Pi.single 0 1 := by
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  ext j
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [Pi.one_apply, mul_one, nodeCosMatrix_apply, ← Finset.mul_sum]
  have hterm (k : Fin n) :
      Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
        Real.cos (2 * ((j : ℤ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
    push_cast; rfl
  simp_rw [hterm, sum_fin_cos_two_mul_pi_div]
  have hdvd : (n : ℤ) ∣ (j : ℤ) ↔ j = 0 := by
    simpa [Fin.val_zero] using dvd_sub_iff_eq j 0
  simp only [hdvd]
  split_ifs with hij
  · subst hij
    simp only [mul_one]
    calc (Real.sqrt n)⁻¹ * (n : ℝ) = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
          rw [hsqrt_sq]
      _ = Real.sqrt n := inv_mul_cancel_left₀ hsqrt_ne _
  · simp

/-- Action of `nodeSinMatrix n` on the all-ones vector: `nodeSinMatrix n *ᵥ 1 = 0`. -/
theorem nodeSinMatrix_mulVec_one (n : ℕ) :
    nodeSinMatrix n *ᵥ (1 : Fin n → ℝ) = 0 := by
  ext j
  rw [mulVec, dotProduct, Pi.zero_apply]
  simp only [Pi.one_apply, mul_one, nodeSinMatrix_apply, ← Finset.mul_sum]
  have hterm (k : Fin n) :
      Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
        Real.sin (2 * ((j : ℤ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
    push_cast; rfl
  simp_rw [hterm, sum_fin_sin_two_mul_pi_div, mul_zero]

theorem nodeHartleyPlus_mulVec_one (n : ℕ) [NeZero n] :
    nodeHartleyPlus n *ᵥ (1 : Fin n → ℝ) = Real.sqrt n • Pi.single 0 1 := by
  rw [nodeHartleyPlus_def, add_mulVec, nodeCosMatrix_mulVec_one, nodeSinMatrix_mulVec_one, add_zero]

theorem nodeHartleyMinus_mulVec_one (n : ℕ) [NeZero n] :
    nodeHartleyMinus n *ᵥ (1 : Fin n → ℝ) = Real.sqrt n • Pi.single 0 1 := by
  rw [nodeHartleyMinus_def, sub_mulVec, nodeCosMatrix_mulVec_one, nodeSinMatrix_mulVec_one,
    sub_zero]

/-- Orthogonality and involution of `nodeHartleyPlus n`: `H⁺ * H⁺ = 1`. -/
theorem nodeHartleyPlus_mul_self (n : ℕ) :
    nodeHartleyPlus n * nodeHartleyPlus n = 1 := by
  rw [nodeHartleyPlus_def, add_mul, mul_add, mul_add, nodeCosMatrix_mul_nodeSinMatrix,
    nodeSinMatrix_mul_nodeCosMatrix, add_zero, zero_add,
    nodeCosMatrix_mul_self_add_nodeSinMatrix_mul_self]

theorem nodeHartleyPlus_sq (n : ℕ) : nodeHartleyPlus n ^ 2 = 1 := by
  rw [pow_two, nodeHartleyPlus_mul_self]

theorem isUnit_nodeHartleyPlus (n : ℕ) : IsUnit (nodeHartleyPlus n) :=
  ⟨⟨nodeHartleyPlus n, nodeHartleyPlus n, nodeHartleyPlus_mul_self n, nodeHartleyPlus_mul_self n⟩,
    rfl⟩

theorem inv_nodeHartleyPlus (n : ℕ) : (nodeHartleyPlus n)⁻¹ = nodeHartleyPlus n :=
  Matrix.inv_eq_right_inv (nodeHartleyPlus_mul_self n)

/-- Orthogonality and involution of `nodeHartleyMinus n`: `H⁻ * H⁻ = 1`. -/
theorem nodeHartleyMinus_mul_self (n : ℕ) :
    nodeHartleyMinus n * nodeHartleyMinus n = 1 := by
  rw [nodeHartleyMinus_def, sub_mul, mul_sub, mul_sub, nodeCosMatrix_mul_nodeSinMatrix,
    nodeSinMatrix_mul_nodeCosMatrix, sub_zero, zero_sub, sub_neg_eq_add,
    nodeCosMatrix_mul_self_add_nodeSinMatrix_mul_self]

theorem nodeHartleyMinus_sq (n : ℕ) : nodeHartleyMinus n ^ 2 = 1 := by
  rw [pow_two, nodeHartleyMinus_mul_self]

theorem isUnit_nodeHartleyMinus (n : ℕ) : IsUnit (nodeHartleyMinus n) :=
  ⟨⟨nodeHartleyMinus n, nodeHartleyMinus n, nodeHartleyMinus_mul_self n,
    nodeHartleyMinus_mul_self n⟩, rfl⟩

theorem inv_nodeHartleyMinus (n : ℕ) : (nodeHartleyMinus n)⁻¹ = nodeHartleyMinus n :=
  Matrix.inv_eq_right_inv (nodeHartleyMinus_mul_self n)

/-- Mixed Hartley product: `H⁺ * H⁻ = H_c^2 - H_s^2`. -/
theorem nodeHartleyPlus_mul_nodeHartleyMinus (n : ℕ) :
    nodeHartleyPlus n * nodeHartleyMinus n = nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2 := by
  rw [nodeHartleyPlus_def, nodeHartleyMinus_def, add_mul, mul_sub, mul_sub,
    nodeCosMatrix_mul_nodeSinMatrix, nodeSinMatrix_mul_nodeCosMatrix, sub_zero, zero_sub,
    ← pow_two, ← pow_two, ← sub_eq_add_neg]

/-- Mixed Hartley product: `H⁻ * H⁺ = H_c^2 - H_s^2`. -/
theorem nodeHartleyMinus_mul_nodeHartleyPlus (n : ℕ) :
    nodeHartleyMinus n * nodeHartleyPlus n = nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2 := by
  rw [nodeHartleyMinus_def, nodeHartleyPlus_def, sub_mul, mul_add, mul_add,
    nodeCosMatrix_mul_nodeSinMatrix, nodeSinMatrix_mul_nodeCosMatrix, add_zero, zero_add,
    ← pow_two, ← pow_two]

theorem nodeHartleyMinus_mul_nodeHartleyPlus_eq (n : ℕ) :
    nodeHartleyMinus n * nodeHartleyPlus n = nodeHartleyPlus n * nodeHartleyMinus n := by
  rw [nodeHartleyMinus_mul_nodeHartleyPlus, nodeHartleyPlus_mul_nodeHartleyMinus]

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext j k
  simp [Matrix.mul_apply]

private lemma map_ofReal_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    A.map Complex.ofReal + B.map Complex.ofReal = (A + B).map Complex.ofReal := by
  ext j k
  simp

private lemma map_ofReal_zero {n : ℕ} :
    (0 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 0 := by
  ext j k
  simp

private lemma map_ofReal_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    A.map Complex.ofReal - B.map Complex.ofReal = (A - B).map Complex.ofReal := by
  ext j k
  simp

/-- Complex bridge:
`nodeDFTMatrix n ^ 2 = (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2).map ofReal`. -/
theorem nodeDFTMatrix_sq (n : ℕ) :
    nodeDFTMatrix n ^ 2 = (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2).map Complex.ofReal := by
  rw [pow_two, nodeDFTMatrix_def, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
    nodeCosMatrix_mul_nodeSinMatrix, nodeSinMatrix_mul_nodeCosMatrix, map_ofReal_zero,
    smul_zero, add_zero, zero_add, ← pow_two, ← pow_two, ← sub_eq_add_neg, map_ofReal_sub]

theorem nodeDFTMatrix_sq_eq_map_hartleyPlus_mul_hartleyMinus (n : ℕ) :
    nodeDFTMatrix n ^ 2 = (nodeHartleyPlus n * nodeHartleyMinus n).map Complex.ofReal := by
  rw [nodeDFTMatrix_sq, nodeHartleyPlus_mul_nodeHartleyMinus]

/-- Unitarity of `nodeDFTMatrix`: `(nodeDFTMatrix n)ᴴ * nodeDFTMatrix n = 1`. -/
theorem nodeDFTMatrix_conjTranspose_mul_self (n : ℕ) :
    (nodeDFTMatrix n)ᴴ * nodeDFTMatrix n = 1 := by
  rw [conjTranspose_nodeDFTMatrix, nodeDFTMatrix_def, sub_mul, mul_add, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
    map_ofReal_mul, nodeCosMatrix_mul_nodeSinMatrix, nodeSinMatrix_mul_nodeCosMatrix,
    map_ofReal_zero, smul_zero, add_zero, zero_add, sub_neg_eq_add,
    map_ofReal_add, nodeCosMatrix_mul_self_add_nodeSinMatrix_mul_self]
  ext j k
  simp only [map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Unitarity of `nodeDFTMatrix`: `nodeDFTMatrix n * (nodeDFTMatrix n)ᴴ = 1`. -/
theorem nodeDFTMatrix_mul_conjTranspose_self (n : ℕ) :
    nodeDFTMatrix n * (nodeDFTMatrix n)ᴴ = 1 := by
  have hHT : (nodeDFTMatrix n)ᴴᵀ = (nodeDFTMatrix n)ᴴ := by
    ext j k
    rw [transpose_apply, conjTranspose_apply, conjTranspose_apply]
    exact congrArg star (congrFun (congrFun (transpose_nodeDFTMatrix n) j) k).symm
  calc nodeDFTMatrix n * (nodeDFTMatrix n)ᴴ
      = (nodeDFTMatrix n * (nodeDFTMatrix n)ᴴ)ᵀᵀ := (transpose_transpose _).symm
    _ = ((nodeDFTMatrix n)ᴴᵀ * (nodeDFTMatrix n)ᵀ)ᵀ := by rw [transpose_mul]
    _ = ((nodeDFTMatrix n)ᴴ * nodeDFTMatrix n)ᵀ := by rw [hHT, transpose_nodeDFTMatrix]
    _ = 1 := by rw [nodeDFTMatrix_conjTranspose_mul_self, transpose_one]

theorem nodeDFTMatrix_mem_unitaryGroup (n : ℕ) :
    nodeDFTMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (nodeDFTMatrix_conjTranspose_mul_self n)

end NodeOrthogonality

/-! ### Section 3: Cell-centered Hartley matrix and shift decomposition -/

section CellHartley

/-- The `n × n` cell-centered Hartley matrix `H_n` with `(j, k)`-entry
`Real.cos ((2 * j + 1) * k * Real.pi / n) + Real.sin ((2 * j + 1) * k * Real.pi / n)`.
See Briant et al., arXiv:2311.06069v4, Appendix A, Eq. (71). -/
noncomputable def cellHartleyMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k : Fin n ↦
    Real.cos ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) +
      Real.sin ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ))

theorem cellHartleyMatrix_def (n : ℕ) :
    cellHartleyMatrix n = Matrix.of fun j k : Fin n ↦
      Real.cos ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) +
        Real.sin ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem cellHartleyMatrix_apply (n : ℕ) (j k : Fin n) :
    cellHartleyMatrix n j k =
      Real.cos ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) +
        Real.sin ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

/-- Diagonal cosine shift factor `C_n = diag(cos (k * π / n))`. -/
noncomputable def cellHartleyCosDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun k : Fin n ↦ Real.cos ((k : ℝ) * Real.pi / (n : ℝ))

theorem cellHartleyCosDiag_def (n : ℕ) :
    cellHartleyCosDiag n = diagonal fun k : Fin n ↦ Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem cellHartleyCosDiag_apply (n : ℕ) (j k : Fin n) :
    cellHartleyCosDiag n j k = if j = k then Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) else 0 := by
  rw [cellHartleyCosDiag_def, diagonal_apply]

@[simp]
theorem transpose_cellHartleyCosDiag (n : ℕ) :
    (cellHartleyCosDiag n)ᵀ = cellHartleyCosDiag n := by
  rw [cellHartleyCosDiag_def, diagonal_transpose]

theorem isSymm_cellHartleyCosDiag (n : ℕ) : (cellHartleyCosDiag n).IsSymm :=
  transpose_cellHartleyCosDiag n

/-- Diagonal sine shift factor `S_n = diag(sin (k * π / n))`. -/
noncomputable def cellHartleySinDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun k : Fin n ↦ Real.sin ((k : ℝ) * Real.pi / (n : ℝ))

theorem cellHartleySinDiag_def (n : ℕ) :
    cellHartleySinDiag n = diagonal fun k : Fin n ↦ Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem cellHartleySinDiag_apply (n : ℕ) (j k : Fin n) :
    cellHartleySinDiag n j k = if j = k then Real.sin ((j : ℝ) * Real.pi / (n : ℝ)) else 0 := by
  rw [cellHartleySinDiag_def, diagonal_apply]

@[simp]
theorem transpose_cellHartleySinDiag (n : ℕ) :
    (cellHartleySinDiag n)ᵀ = cellHartleySinDiag n := by
  rw [cellHartleySinDiag_def, diagonal_transpose]

theorem isSymm_cellHartleySinDiag (n : ℕ) : (cellHartleySinDiag n).IsSymm :=
  transpose_cellHartleySinDiag n

theorem cellHartleyCosDiag_sq_add_cellHartleySinDiag_sq (n : ℕ) :
    cellHartleyCosDiag n ^ 2 + cellHartleySinDiag n ^ 2 = 1 := by
  rw [cellHartleyCosDiag_def, cellHartleySinDiag_def, pow_two, pow_two, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  ext j k
  simp only [Matrix.add_apply, diagonal_apply, Matrix.one_apply]
  split_ifs with hjk
  · simpa only [← pow_two] using Real.cos_sq_add_sin_sq ((j : ℝ) * Real.pi / (n : ℝ))
  · simp

/-- Row orthogonality of the cell-centered Hartley matrix: `H_n * H_nᵀ = n • 1`. -/
theorem cellHartleyMatrix_mul_transpose (n : ℕ) :
    cellHartleyMatrix n * (cellHartleyMatrix n)ᵀ = (n : ℝ) • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm (k : Fin n) :
        cellHartleyMatrix n i k * (cellHartleyMatrix n)ᵀ k j =
          Real.cos (2 * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) +
            Real.sin (2 * (((i : ℤ) + (j : ℤ) + 1 : ℤ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
      rw [transpose_apply, cellHartleyMatrix_apply, cellHartleyMatrix_apply]
      set α : ℝ := (2 * (i : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)
      set β : ℝ := (2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)
      have hid : (Real.cos α + Real.sin α) * (Real.cos β + Real.sin β) =
          Real.cos (α - β) + Real.sin (α + β) := by
        rw [Real.cos_sub, Real.sin_add]
        ring
      have ha1 : α - β = 2 * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) := by
        simp only [α, β]; push_cast; ring
      have ha2 : α + β = 2 * (((i : ℤ) + (j : ℤ) + 1 : ℤ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) := by
        simp only [α, β]; push_cast; ring
      rw [← ha1, ← ha2]
      exact hid
    simp_rw [hterm, Finset.sum_add_distrib, sum_fin_cos_two_mul_pi_div,
      sum_fin_sin_two_mul_pi_div, dvd_sub_iff_eq, add_zero]
    split_ifs <;> simp

/-- Column orthogonality of the cell-centered Hartley matrix: `H_nᵀ * H_n = n • 1`. -/
theorem cellHartleyMatrix_transpose_mul (n : ℕ) :
    (cellHartleyMatrix n)ᵀ * cellHartleyMatrix n = (n : ℝ) • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm (k : Fin n) :
        (cellHartleyMatrix n)ᵀ i k * cellHartleyMatrix n k j =
          Real.cos ((2 * (k : ℝ) + 1) * ((i : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ)) +
            Real.sin ((2 * (k : ℝ) + 1) * (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ)) := by
      rw [transpose_apply, cellHartleyMatrix_apply, cellHartleyMatrix_apply]
      set α : ℝ := (2 * (k : ℝ) + 1) * (i : ℝ) * Real.pi / (n : ℝ)
      set β : ℝ := (2 * (k : ℝ) + 1) * (j : ℝ) * Real.pi / (n : ℝ)
      have hid : (Real.cos α + Real.sin α) * (Real.cos β + Real.sin β) =
          Real.cos (α - β) + Real.sin (α + β) := by
        rw [Real.cos_sub, Real.sin_add]
        ring
      have ha1 : α - β = (2 * (k : ℝ) + 1) * ((i : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ) := by
        simp only [α, β]; ring
      have ha2 : α + β =
          (2 * (k : ℝ) + 1) * (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi / (n : ℝ) := by
        simp only [α, β]; push_cast; ring
      rw [← ha1, ← ha2]
      exact hid
    simp_rw [hterm, Finset.sum_add_distrib, sum_fin_cos_two_mul_add_one_sub_pi_div,
      sum_fin_sin_two_mul_add_one_pi_div, add_zero]
    split_ifs <;> simp

/-- Shift decomposition linking cell-centered and node-centered Hartley matrices:
`H_n = √n • (H⁺ * C_n + H⁻ * S_n)`. -/
theorem cellHartleyMatrix_eq_sqrt_mul (n : ℕ) :
    cellHartleyMatrix n =
      Real.sqrt n • (nodeHartleyPlus n * cellHartleyCosDiag n +
        nodeHartleyMinus n * cellHartleySinDiag n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    ext j k
    rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, cellHartleyCosDiag_def,
      cellHartleySinDiag_def, mul_diagonal, mul_diagonal, nodeHartleyPlus_apply,
      nodeHartleyMinus_apply, cellHartleyMatrix_apply]
    set θ : ℝ := 2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)
    set φ : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
    have hsum_ang : θ + φ = (2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ) := by
      simp only [θ, φ]; ring
    have hid :
        (Real.cos θ + Real.sin θ) * Real.cos φ + (Real.cos θ - Real.sin θ) * Real.sin φ =
          Real.cos (θ + φ) + Real.sin (θ + φ) := by
      rw [Real.cos_add, Real.sin_add]
      ring
    rw [← hsum_ang, ← hid]
    field_simp [hsqrt_ne]

theorem transpose_cellHartleyMatrix_eq_sqrt_mul (n : ℕ) :
    (cellHartleyMatrix n)ᵀ =
      Real.sqrt n • (cellHartleyCosDiag n * nodeHartleyPlus n +
        cellHartleySinDiag n * nodeHartleyMinus n) := by
  conv_lhs => rw [cellHartleyMatrix_eq_sqrt_mul]
  rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_cellHartleyCosDiag,
    transpose_cellHartleySinDiag, transpose_nodeHartleyPlus, transpose_nodeHartleyMinus]

/-- Cancellation identity for the cross terms in cell-centered Hartley diagonalization:
`C_n * (H_c^2 - H_s^2) * S_n + S_n * (H_c^2 - H_s^2) * C_n = 0`. -/
theorem cellHartleyCosDiag_mul_sq_mul_sinDiag_add (n : ℕ) :
    cellHartleyCosDiag n * (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) * cellHartleySinDiag n +
      cellHartleySinDiag n * (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) * cellHartleyCosDiag n =
        0 := by
  ext j k
  rw [Matrix.add_apply, Matrix.zero_apply, cellHartleyCosDiag_def, cellHartleySinDiag_def,
    Matrix.mul_assoc, diagonal_mul, mul_diagonal, Matrix.mul_assoc, diagonal_mul, mul_diagonal,
    nodeCosMatrix_sq_sub_nodeSinMatrix_sq_apply]
  split_ifs with h
  · rcases h with ⟨hj0, hk0⟩ | hsum
    · simp [hj0, hk0]
    · have hk_eq : (k : ℝ) = (n : ℝ) - (j : ℝ) := by
        have : (j : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hsum
        linarith
      have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt j.isLt)
      have harg : (k : ℝ) * Real.pi / (n : ℝ) = Real.pi - (j : ℝ) * Real.pi / (n : ℝ) := by
        rw [hk_eq]; field_simp [hNne]
      rw [harg, Real.sin_pi_sub, Real.cos_pi_sub]
      ring
  · ring

end CellHartley

/-! ### Section 4: Bini–Favati symmetric circulant diagonalization -/

section BiniFavati

/-- Symmetry characterization of `Matrix.circulant a` by negation invariance `a (-i) = a i`. -/
theorem isSymm_circulant_iff_forall_neg {n : ℕ} (a : Fin n → ℝ) :
    (Matrix.circulant a).IsSymm ↔ ∀ i : Fin n, a (-i) = a i :=
  Matrix.Fin.circulant_isSymm_iff

/-- Symmetry characterization of `Matrix.circulant a` by reflection `a (n - i) = a i`
for `1 ≤ i < n`. -/
theorem isSymm_circulant_iff_sub {n : ℕ} (a : Fin n → ℝ) :
    (Matrix.circulant a).IsSymm ↔
      ∀ i : Fin n, (hi : 1 ≤ (i : ℕ)) → a ⟨n - i, by omega⟩ = a i := by
  rw [isSymm_circulant_iff_forall_neg]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hneg : (-i : Fin n) = ⟨n - i, by omega⟩ :=
      Fin.ext (by rw [Fin.val_neg' i]; exact Nat.mod_eq_of_lt (by omega))
    rw [← hneg]
    exact h i
  · have : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
    by_cases hi0 : (i : ℕ) = 0
    · obtain rfl : i = 0 := Fin.ext hi0
      simp
    · have hneg : (-i : Fin n) = ⟨n - i, by omega⟩ :=
        Fin.ext (by rw [Fin.val_neg' i]; exact Nat.mod_eq_of_lt (by omega))
      rw [hneg]
      exact h i (Nat.pos_of_ne_zero hi0)

/-- For a symmetric circulant generator `a`, `nodeSinMatrix n *ᵥ a = 0`. -/
theorem nodeSinMatrix_mulVec_of_isSymm_circulant {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) : nodeSinMatrix n *ᵥ a = 0 := by
  have ha_neg : ∀ i : Fin n, a (-i) = a i := (isSymm_circulant_iff_forall_neg a).mp ha
  ext k
  rw [mulVec, dotProduct, Pi.zero_apply]
  have hflip :
      ∑ m : Fin n, nodeSinMatrix n k m * a m =
        ∑ m : Fin n, nodeSinMatrix n k (-m) * a (-m) :=
    (Fintype.sum_equiv (Equiv.neg (Fin n)) (fun m ↦ nodeSinMatrix n k (-m) * a (-m))
      (fun m ↦ nodeSinMatrix n k m * a m) fun _ ↦ rfl).symm
  have hneg : ∑ m : Fin n, nodeSinMatrix n k (-m) * a (-m) =
      -(∑ m : Fin n, nodeSinMatrix n k m * a m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [nodeSinMatrix_neg_right, ha_neg m, neg_mul]
  linarith

theorem nodeHartleyPlus_mulVec_of_isSymm_circulant {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyPlus n *ᵥ a = nodeCosMatrix n *ᵥ a := by
  rw [nodeHartleyPlus_def, add_mulVec, nodeSinMatrix_mulVec_of_isSymm_circulant ha, add_zero]

theorem nodeHartleyMinus_mulVec_of_isSymm_circulant {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyMinus n *ᵥ a = nodeCosMatrix n *ᵥ a := by
  rw [nodeHartleyMinus_def, sub_mulVec, nodeSinMatrix_mulVec_of_isSymm_circulant ha, sub_zero]

private lemma two_mul_fin_sub_angle {n : ℕ} [NeZero n] (j m k : Fin n) :
    ∃ q : ℕ, 2 * ((j - m : Fin n) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) =
      (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) -
        2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) + q * (2 * Real.pi) := by
  have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hm : (m : ℕ) ≤ j
  · refine ⟨0, ?_⟩
    have hj := j.isLt
    have hsub : (((j - m : Fin n) : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) := by
      rw [Fin.val_sub, show n - m.val + j.val = (j.val - m.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hm]
    rw [hsub]; simp; ring
  · refine ⟨k.val, ?_⟩
    have hlt : (j : ℕ) < m := Nat.lt_of_not_le hm
    have hm_lt := m.isLt
    have hsub : (((j - m : Fin n) : ℕ) : ℝ) = (n : ℝ) + (j : ℝ) - (m : ℝ) := by
      rw [Fin.val_sub, show n - m.val + j.val = n + j.val - m.val by omega,
        Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_add]
    rw [hsub]; field_simp [hNne]; ring

private lemma cos_two_mul_fin_sub {n : ℕ} [NeZero n] (j m k : Fin n) :
    Real.cos (2 * ((j - m : Fin n) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
      Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) -
        2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  obtain ⟨q, hq⟩ := two_mul_fin_sub_angle j m k
  rw [hq, Real.cos_add_nat_mul_two_pi]

private lemma sin_two_mul_fin_sub {n : ℕ} [NeZero n] (j m k : Fin n) :
    Real.sin (2 * ((j - m : Fin n) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
      Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) -
        2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  obtain ⟨q, hq⟩ := two_mul_fin_sub_angle j m k
  rw [hq, Real.sin_add_nat_mul_two_pi]

private lemma sum_mul_sin_eq_zero_of_isSymm_circulant {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) (k : Fin n) :
    ∑ m : Fin n, a m * Real.sin (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) = 0 := by
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have h0 := congrFun (nodeSinMatrix_mulVec_of_isSymm_circulant ha) k
  rw [mulVec, dotProduct, Pi.zero_apply] at h0
  simp only [nodeSinMatrix_apply, mul_assoc, ← Finset.mul_sum] at h0
  have h0' := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hsqrt_ne)
  exact (Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm (a m)]; congr 2; ring).trans h0'

private lemma sqrt_mul_nodeCosMatrix_mulVec_eq {n : ℕ} [NeZero n] (a : Fin n → ℝ) (k : Fin n) :
    Real.sqrt n * (nodeCosMatrix n *ᵥ a) k =
      ∑ m : Fin n, a m * Real.cos (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [mulVec, dotProduct]
  simp only [nodeCosMatrix_apply, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm (Real.cos _)]; congr 2; ring

/-- Cosine intertwining for symmetric circulant matrices:
`Circ(a) * H_c = H_c * Diag(√n (H_c a))`. -/
theorem circulant_mul_nodeCosMatrix {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    Matrix.circulant a * nodeCosMatrix n =
      nodeCosMatrix n * diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext j k
    rw [Matrix.mul_apply, mul_diagonal, nodeCosMatrix_apply]
    have hshift :
        ∑ s : Fin n, Matrix.circulant a j s * nodeCosMatrix n s k =
          ∑ m : Fin n, a m * nodeCosMatrix n (j - m) k :=
      Fintype.sum_equiv (Equiv.subLeft j) _ _ fun s ↦ by
        simp only [Equiv.subLeft_apply, circulant_apply, sub_sub_cancel]
    rw [hshift]
    have hexpand (m : Fin n) :
        a m * nodeCosMatrix n (j - m) k =
          (Real.sqrt n)⁻¹ *
            (Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) *
                (a m * Real.cos (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) +
              Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) *
                (a m * Real.sin (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)))) := by
      rw [nodeCosMatrix_apply, cos_two_mul_fin_sub, Real.cos_sub]
      ring
    simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mul_sin_eq_zero_of_isSymm_circulant ha k, mul_zero, add_zero,
      ← sqrt_mul_nodeCosMatrix_mulVec_eq a k]
    ring

/-- Sine intertwining for symmetric circulant matrices:
`Circ(a) * H_s = H_s * Diag(√n (H_c a))`. -/
theorem circulant_mul_nodeSinMatrix {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    Matrix.circulant a * nodeSinMatrix n =
      nodeSinMatrix n * diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext j k
    rw [Matrix.mul_apply, mul_diagonal, nodeSinMatrix_apply]
    have hshift :
        ∑ s : Fin n, Matrix.circulant a j s * nodeSinMatrix n s k =
          ∑ m : Fin n, a m * nodeSinMatrix n (j - m) k :=
      Fintype.sum_equiv (Equiv.subLeft j) _ _ fun s ↦ by
        simp only [Equiv.subLeft_apply, circulant_apply, sub_sub_cancel]
    rw [hshift]
    have hexpand (m : Fin n) :
        a m * nodeSinMatrix n (j - m) k =
          (Real.sqrt n)⁻¹ *
            (Real.sin (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) *
                (a m * Real.cos (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) -
              Real.cos (2 * (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) *
                (a m * Real.sin (2 * (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)))) := by
      rw [nodeSinMatrix_apply, sin_two_mul_fin_sub, Real.sin_sub]
      ring
    simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_sin_eq_zero_of_isSymm_circulant ha k, mul_zero, sub_zero,
      ← sqrt_mul_nodeCosMatrix_mulVec_eq a k]
    ring

/-- Bini–Favati vanishing of cosine-sine cross-conjugation for symmetric circulants:
`H_c * Circ(a) * H_s = 0`. -/
theorem nodeCosMatrix_mul_circulant_mul_nodeSinMatrix {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeCosMatrix n * Matrix.circulant a * nodeSinMatrix n = 0 := by
  rw [Matrix.mul_assoc, circulant_mul_nodeSinMatrix ha, ← Matrix.mul_assoc,
    nodeCosMatrix_mul_nodeSinMatrix, Matrix.zero_mul]

/-- Bini–Favati vanishing of sine-cosine cross-conjugation for symmetric circulants:
`H_s * Circ(a) * H_c = 0`. -/
theorem nodeSinMatrix_mul_circulant_mul_nodeCosMatrix {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeSinMatrix n * Matrix.circulant a * nodeCosMatrix n = 0 := by
  rw [Matrix.mul_assoc, circulant_mul_nodeCosMatrix ha, ← Matrix.mul_assoc,
    nodeSinMatrix_mul_nodeCosMatrix, Matrix.zero_mul]

/-- **Bini–Favati node-centered Hartley diagonalization (`H⁺` form)**:
`H⁺ * Circ(a) * H⁺ = Diag(√n (H_c a))`. -/
theorem nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyPlus n * Matrix.circulant a * nodeHartleyPlus n =
      diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  set Λ : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k)
  calc nodeHartleyPlus n * Matrix.circulant a * nodeHartleyPlus n
      = (nodeCosMatrix n + nodeSinMatrix n) *
          (Matrix.circulant a * nodeCosMatrix n + Matrix.circulant a * nodeSinMatrix n) := by
          rw [nodeHartleyPlus_def, Matrix.mul_assoc, Matrix.mul_add]
    _ = (nodeCosMatrix n + nodeSinMatrix n) *
          (nodeCosMatrix n * Λ + nodeSinMatrix n * Λ) := by
          rw [circulant_mul_nodeCosMatrix ha, circulant_mul_nodeSinMatrix ha]
    _ = (nodeCosMatrix n * nodeCosMatrix n + nodeSinMatrix n * nodeSinMatrix n +
          nodeCosMatrix n * nodeSinMatrix n + nodeSinMatrix n * nodeCosMatrix n) * Λ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    _ = Λ := by
          rw [nodeCosMatrix_mul_nodeSinMatrix, nodeSinMatrix_mul_nodeCosMatrix, add_zero, add_zero,
            nodeCosMatrix_mul_self_add_nodeSinMatrix_mul_self, Matrix.one_mul]

/-- **Bini–Favati node-centered Hartley diagonalization (`H⁻` form)**:
`H⁻ * Circ(a) * H⁻ = Diag(√n (H_c a))`. -/
theorem nodeHartleyMinus_mul_circulant_mul_nodeHartleyMinus {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyMinus n * Matrix.circulant a * nodeHartleyMinus n =
      diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  set Λ : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k)
  calc nodeHartleyMinus n * Matrix.circulant a * nodeHartleyMinus n
      = (nodeCosMatrix n - nodeSinMatrix n) *
          (Matrix.circulant a * nodeCosMatrix n - Matrix.circulant a * nodeSinMatrix n) := by
          rw [nodeHartleyMinus_def, Matrix.mul_assoc, Matrix.mul_sub]
    _ = (nodeCosMatrix n - nodeSinMatrix n) *
          (nodeCosMatrix n * Λ - nodeSinMatrix n * Λ) := by
          rw [circulant_mul_nodeCosMatrix ha, circulant_mul_nodeSinMatrix ha]
    _ = ((nodeCosMatrix n * nodeCosMatrix n + nodeSinMatrix n * nodeSinMatrix n) -
          nodeCosMatrix n * nodeSinMatrix n - nodeSinMatrix n * nodeCosMatrix n) * Λ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
    _ = Λ := by
          rw [nodeCosMatrix_mul_nodeSinMatrix, nodeSinMatrix_mul_nodeCosMatrix, sub_zero, sub_zero,
            nodeCosMatrix_mul_self_add_nodeSinMatrix_mul_self, Matrix.one_mul]

theorem nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus_eq_hartleyPlus {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyPlus n * Matrix.circulant a * nodeHartleyPlus n =
      diagonal (fun k ↦ Real.sqrt n * (nodeHartleyPlus n *ᵥ a) k) := by
  rw [nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus ha,
    nodeHartleyPlus_mulVec_of_isSymm_circulant ha]

theorem nodeHartleyMinus_mul_circulant_mul_nodeHartleyMinus_eq_hartleyMinus {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyMinus n * Matrix.circulant a * nodeHartleyMinus n =
      diagonal (fun k ↦ Real.sqrt n * (nodeHartleyMinus n *ᵥ a) k) := by
  rw [nodeHartleyMinus_mul_circulant_mul_nodeHartleyMinus ha,
    nodeHartleyMinus_mulVec_of_isSymm_circulant ha]

theorem nodeCosMatrix_mulVec_neg (n : ℕ) (a : Fin n → ℝ) (k : Fin n) :
    (nodeCosMatrix n *ᵥ a) (-k) = (nodeCosMatrix n *ᵥ a) k := by
  rw [mulVec, dotProduct, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [nodeCosMatrix_neg_left]

theorem diagonal_mul_nodeCosMatrix_sq_sub_nodeSinMatrix_sq (n : ℕ) (a : Fin n → ℝ) :
    diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) *
        (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) =
      (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) *
        diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  ext j k
  rw [diagonal_mul, mul_diagonal, nodeCosMatrix_sq_sub_nodeSinMatrix_sq_apply_neg]
  split_ifs with h
  · subst h
    rw [nodeCosMatrix_mulVec_neg, mul_one, one_mul]
  · ring

/-- Mixed Hartley conjugation of a symmetric circulant matrix:
`H⁺ * Circ(a) * H⁻ = Λ * (H_c^2 - H_s^2)`. -/
theorem nodeHartleyPlus_mul_circulant_mul_nodeHartleyMinus {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyPlus n * Matrix.circulant a * nodeHartleyMinus n =
      diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) *
        (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) := by
  calc nodeHartleyPlus n * Matrix.circulant a * nodeHartleyMinus n
      = (nodeHartleyPlus n * Matrix.circulant a) *
          ((nodeHartleyPlus n * nodeHartleyPlus n) * nodeHartleyMinus n) := by
          rw [nodeHartleyPlus_mul_self, Matrix.one_mul]
    _ = (nodeHartleyPlus n * Matrix.circulant a * nodeHartleyPlus n) *
          (nodeHartleyPlus n * nodeHartleyMinus n) := by
          simp only [Matrix.mul_assoc]
    _ = diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) *
          (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) := by
          rw [nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus ha,
            nodeHartleyPlus_mul_nodeHartleyMinus]

/-- Mixed Hartley conjugation of a symmetric circulant matrix:
`H⁻ * Circ(a) * H⁺ = Λ * (H_c^2 - H_s^2)`. -/
theorem nodeHartleyMinus_mul_circulant_mul_nodeHartleyPlus {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyMinus n * Matrix.circulant a * nodeHartleyPlus n =
      diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) *
        (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) := by
  calc nodeHartleyMinus n * Matrix.circulant a * nodeHartleyPlus n
      = (nodeHartleyMinus n * Matrix.circulant a) *
          ((nodeHartleyMinus n * nodeHartleyMinus n) * nodeHartleyPlus n) := by
          rw [nodeHartleyMinus_mul_self, Matrix.one_mul]
    _ = (nodeHartleyMinus n * Matrix.circulant a * nodeHartleyMinus n) *
          (nodeHartleyMinus n * nodeHartleyPlus n) := by
          simp only [Matrix.mul_assoc]
    _ = diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) *
          (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) := by
          rw [nodeHartleyMinus_mul_circulant_mul_nodeHartleyMinus ha,
            nodeHartleyMinus_mul_nodeHartleyPlus]

theorem nodeHartleyPlus_mul_circulant_mul_nodeHartleyMinus_eq_sq_sub_mul {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    nodeHartleyPlus n * Matrix.circulant a * nodeHartleyMinus n =
      (nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2) *
        diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  rw [nodeHartleyPlus_mul_circulant_mul_nodeHartleyMinus ha,
    diagonal_mul_nodeCosMatrix_sq_sub_nodeSinMatrix_sq]

/-- **Cell-centered extension of Bini–Favati (Briant et al., Theorem 2)**:
`H_nᵀ * Circ(a) * H_n = n • Diag(√n (H_c a))`. The source result is for positive `n`;
the statement also covers the empty matrix. -/
theorem cellHartleyMatrix_transpose_mul_circulant_mul {n : ℕ} {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    (cellHartleyMatrix n)ᵀ * Matrix.circulant a * cellHartleyMatrix n =
      (n : ℝ) • diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) := by
  set Λ : Matrix (Fin n) (Fin n) ℝ := diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k)
  set F2 : Matrix (Fin n) (Fin n) ℝ := nodeCosMatrix n ^ 2 - nodeSinMatrix n ^ 2
  set C : Matrix (Fin n) (Fin n) ℝ := cellHartleyCosDiag n
  set S : Matrix (Fin n) (Fin n) ℝ := cellHartleySinDiag n
  have hCΛ : C * Λ = Λ * C := by
    rw [show C = cellHartleyCosDiag n from rfl, cellHartleyCosDiag_def,
      show Λ = diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) from rfl,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext k; ring
  have hSΛ : S * Λ = Λ * S := by
    rw [show S = cellHartleySinDiag n from rfl, cellHartleySinDiag_def,
      show Λ = diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) from rfl,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext k; ring
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc (cellHartleyMatrix n)ᵀ * Matrix.circulant a * cellHartleyMatrix n
      = (Real.sqrt n • (C * nodeHartleyPlus n + S * nodeHartleyMinus n)) * Matrix.circulant a *
          (Real.sqrt n • (nodeHartleyPlus n * C + nodeHartleyMinus n * S)) := by
          rw [transpose_cellHartleyMatrix_eq_sqrt_mul, cellHartleyMatrix_eq_sqrt_mul]
    _ = (Real.sqrt n * Real.sqrt n) •
          ((C * nodeHartleyPlus n + S * nodeHartleyMinus n) * Matrix.circulant a *
            (nodeHartleyPlus n * C + nodeHartleyMinus n * S)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    _ = (n : ℝ) •
          (C * (nodeHartleyPlus n * Matrix.circulant a * nodeHartleyPlus n) * C +
            C * (nodeHartleyPlus n * Matrix.circulant a * nodeHartleyMinus n) * S +
            S * (nodeHartleyMinus n * Matrix.circulant a * nodeHartleyPlus n) * C +
            S * (nodeHartleyMinus n * Matrix.circulant a * nodeHartleyMinus n) * S) := by
          rw [hsqrt_sq]
          congr 1
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    _ = (n : ℝ) • (C * Λ * C + C * (Λ * F2) * S + S * (Λ * F2) * C + S * Λ * S) := by
          rw [nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus ha,
            nodeHartleyPlus_mul_circulant_mul_nodeHartleyMinus ha,
            nodeHartleyMinus_mul_circulant_mul_nodeHartleyPlus ha,
            nodeHartleyMinus_mul_circulant_mul_nodeHartleyMinus ha]
    _ = (n : ℝ) • (Λ * (C ^ 2 + S ^ 2 + (C * F2 * S + S * F2 * C))) := by
          congr 1
          have h1 : C * Λ * C = Λ * C ^ 2 := by rw [hCΛ, Matrix.mul_assoc, ← pow_two]
          have h2 : S * Λ * S = Λ * S ^ 2 := by rw [hSΛ, Matrix.mul_assoc, ← pow_two]
          have h3 : C * (Λ * F2) * S = Λ * (C * F2 * S) := by
            rw [← Matrix.mul_assoc C Λ F2, hCΛ, Matrix.mul_assoc Λ C F2, Matrix.mul_assoc Λ]
          have h4 : S * (Λ * F2) * C = Λ * (S * F2 * C) := by
            rw [← Matrix.mul_assoc S Λ F2, hSΛ, Matrix.mul_assoc Λ S F2, Matrix.mul_assoc Λ]
          rw [h1, h2, h3, h4]
          simp only [Matrix.mul_add]
          abel
    _ = (n : ℝ) • Λ := by
          rw [cellHartleyCosDiag_sq_add_cellHartleySinDiag_sq,
            cellHartleyCosDiag_mul_sq_mul_sinDiag_add, add_zero, Matrix.mul_one]

/-- **Cell-centered Hartley diagonalization (reconstruction form)**:
for `n ≠ 0`, `Circ(a) = n⁻¹ • (H_n * Diag(√n (H_c a)) * H_nᵀ)`. This follows from the
cell-centered similarity identity of Briant et al. and scaled orthogonality of `H_n`. -/
theorem circulant_eq_cellHartleyMatrix_mul_diagonal_mul_transpose {n : ℕ} [NeZero n]
    {a : Fin n → ℝ} (ha : (Matrix.circulant a).IsSymm) :
    Matrix.circulant a =
      (n : ℝ)⁻¹ • (cellHartleyMatrix n *
        diagonal (fun k ↦ Real.sqrt n * (nodeCosMatrix n *ᵥ a) k) * (cellHartleyMatrix n)ᵀ) := by
  have hNne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := congrArg (fun M ↦ cellHartleyMatrix n * M * (cellHartleyMatrix n)ᵀ)
    (cellHartleyMatrix_transpose_mul_circulant_mul ha)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cellHartleyMatrix_mul_transpose,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, cellHartleyMatrix_mul_transpose,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.mul_smul, Matrix.smul_mul] at h
  have h' := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (n : ℝ)⁻¹ • ((n : ℝ)⁻¹ • M)) h
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul, one_smul] using h'

end BiniFavati

/-! ### Section 5: Concrete non-vacuity and symmetry-sharpness witnesses -/

section Witnesses

/-- Positive `Fin 4` symmetric circulant diagonalization witness on the discrete periodic
Laplacian generator `a = ![2, -1, 0, -1]`, with exact eigenvalues `![0, 2, 4, 2]`. -/
theorem hartley_fin_four_symm_circulant_witness :
    let a : Fin 4 → ℝ := ![2, -1, 0, -1]
    Matrix.circulant a ≠ 0 ∧ (Matrix.circulant a).IsSymm ∧
      (fun k : Fin 4 ↦ Real.sqrt 4 * (nodeCosMatrix 4 *ᵥ a) k) = ![0, 2, 4, 2] ∧
      nodeCosMatrix 4 * Matrix.circulant a * nodeSinMatrix 4 = 0 ∧
      nodeHartleyPlus 4 * Matrix.circulant a * nodeHartleyPlus 4 = diagonal ![0, 2, 4, 2] ∧
      (cellHartleyMatrix 4)ᵀ * Matrix.circulant a * cellHartleyMatrix 4 =
        (4 : ℝ) • diagonal ![0, 2, 4, 2] ∧
      Matrix.circulant a =
        (4 : ℝ)⁻¹ • (cellHartleyMatrix 4 * diagonal ![0, 2, 4, 2] * (cellHartleyMatrix 4)ᵀ) := by
  dsimp only
  set a : Fin 4 → ℝ := ![2, -1, 0, -1]
  have ha_ne : Matrix.circulant a ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [a] at h00
  have ha_symm : (Matrix.circulant a).IsSymm :=
    (isSymm_circulant_iff_forall_neg a).mpr fun i ↦ by fin_cases i <;> rfl
  have hsqrt4R : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam : (fun k : Fin 4 ↦ Real.sqrt 4 * (nodeCosMatrix 4 *ᵥ a) k) = ![0, 2, 4, 2] := by
    ext k
    rw [mulVec, dotProduct, Fin.sum_univ_four]
    simp only [nodeCosMatrix_apply, hsqrt4R, Nat.cast_ofNat, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    fin_cases k
    · norm_num [a]
    · norm_num [a]
      rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring,
        show 6 * Real.pi / 4 = 2 * Real.pi - Real.pi / 2 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_two]
      norm_num
    · norm_num [a]
      rw [show 12 * Real.pi / 4 = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi]
      norm_num
    · norm_num [a]
      rw [show 6 * Real.pi / 4 = 2 * Real.pi - Real.pi / 2 by ring,
        show 18 * Real.pi / 4 = Real.pi / 2 + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_two, Real.cos_add_two_pi, Real.cos_add_two_pi,
        Real.cos_pi_div_two]
      norm_num
  have hcell := cellHartleyMatrix_transpose_mul_circulant_mul ha_symm
  have hrec := circulant_eq_cellHartleyMatrix_mul_diagonal_mul_transpose ha_symm
  have hplus := nodeHartleyPlus_mul_circulant_mul_nodeHartleyPlus ha_symm
  simp only [Nat.cast_ofNat] at hcell hrec hplus
  rw [hlam] at hcell hrec hplus
  exact ⟨ha_ne, ha_symm, hlam, nodeCosMatrix_mul_circulant_mul_nodeSinMatrix ha_symm,
    hplus, hcell, hrec⟩

/-- Negative `Fin 3` sharpness witness on the non-symmetric cyclic shift `a = ![0, 1, 0]`:
`nodeCosMatrix 3 * Circ(a) * nodeSinMatrix 3 ≠ 0` and `(cellHartleyMatrix 3)ᵀ * Circ(a) *
cellHartleyMatrix 3` has a nonzero off-diagonal `(1, 2)` entry. -/
theorem hartley_fin_three_nonSymm_circulant_witness :
    let a : Fin 3 → ℝ := ![0, 1, 0]
    ¬ (Matrix.circulant a).IsSymm ∧
      (nodeCosMatrix 3 * Matrix.circulant a * nodeSinMatrix 3) 1 1 =
        -(3 / 4 : ℝ) * (Real.sqrt 3)⁻¹ ∧
      nodeCosMatrix 3 * Matrix.circulant a * nodeSinMatrix 3 ≠ 0 ∧
      ((cellHartleyMatrix 3)ᵀ * Matrix.circulant a * cellHartleyMatrix 3) 1 2 =
        -(3 / 2 : ℝ) * Real.sqrt 3 ∧
      ((cellHartleyMatrix 3)ᵀ * Matrix.circulant a * cellHartleyMatrix 3) 1 2 ≠ 0 := by
  dsimp only
  set a : Fin 3 → ℝ := ![0, 1, 0]
  have hns : ¬ (Matrix.circulant a).IsSymm := by
    rw [isSymm_circulant_iff_forall_neg]
    intro h
    have h1 := h 1
    norm_num [a] at h1
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcos_4pi3 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsin_4pi3 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hcs11 : (nodeCosMatrix 3 * Matrix.circulant a * nodeSinMatrix 3) 1 1 =
      -(3 / 4 : ℝ) * (Real.sqrt 3)⁻¹ := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three, nodeCosMatrix_apply, circulant_apply,
      nodeSinMatrix_apply]
    norm_num [a]
    rw [hcos_4pi3, hsin_2pi3, hsin_4pi3]
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    ring
  have hcs_ne : nodeCosMatrix 3 * Matrix.circulant a * nodeSinMatrix 3 ≠ 0 := by
    intro h0
    have h11 := congrFun (congrFun h0 1) 1
    rw [hcs11, Matrix.zero_apply] at h11
    have hne : (Real.sqrt 3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact hne (by linarith)
  have hcell12 : ((cellHartleyMatrix 3)ᵀ * Matrix.circulant a * cellHartleyMatrix 3) 1 2 =
      -(3 / 2 : ℝ) * Real.sqrt 3 := by
    have hsin_5pi3 : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
        Real.sin_pi_div_three]
    have hcos_5pi3 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
        Real.cos_pi_div_three]
    have hsin_10pi3 : Real.sin (10 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 10 * Real.pi / 3 = 4 * Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi,
        hsin_4pi3]
    have hcos_10pi3 : Real.cos (10 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 10 * Real.pi / 3 = 4 * Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi,
        hcos_4pi3]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, cellHartleyMatrix_apply,
      circulant_apply]
    norm_num [a]
    rw [show 6 * Real.pi / 3 = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi,
      hcos_2pi3, hsin_2pi3, hcos_5pi3, hsin_5pi3, hcos_10pi3, hsin_10pi3]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(1 / 4 : ℝ) * hsq3
  have hcell_ne : ((cellHartleyMatrix 3)ᵀ * Matrix.circulant a * cellHartleyMatrix 3) 1 2 ≠ 0 := by
    rw [hcell12]
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hns, hcs11, hcs_ne, hcell12, hcell_ne⟩

end Witnesses

end Matrix
